//! Tests for [`DnssecDnsHandle`] against a mock upstream returning canned responses.

use std::{
    collections::HashMap,
    net::Ipv4Addr,
    pin::Pin,
    sync::{Arc, Mutex},
    time::Duration,
};

use futures_util::{
    future,
    stream::{self, Stream},
};
use time::OffsetDateTime;

use super::DnssecDnsHandle;
use crate::{
    error::{DnsError, NetError},
    proto::{
        dnssec::{
            DigestType, DnssecSigner, Nsec3HashAlgorithm, Proof, PublicKeyBuf, SigningKey,
            TrustAnchors,
            crypto::Ed25519SigningKey,
            rdata::{DNSKEY, DNSSECRData, DS, NSEC, NSEC3, RRSIG},
        },
        op::{DnsRequest, DnsRequestOptions, DnsResponse, Message, Query, ResponseCode},
        rr::{
            DNSClass, LowerName, Name, RData, Record, RecordSet, RecordType,
            rdata::{A, CNAME, NS, SOA},
        },
    },
    runtime::TokioRuntimeProvider,
    xfer::{DnsHandle, FirstAnswer},
};
use test_support::subscribe;

/// A server answering a DS query for an insecure zone with the child zone's own SOA record
/// (instead of the parent's) must not cause a validation loop, and the zone must be recognized
/// as insecure if its parent zone is insecure.
///
/// Regression test for <https://github.com/hickory-dns/hickory-dns/issues/3974>.
#[tokio::test]
async fn insecure_delegation_with_child_soa_in_ds_response() {
    subscribe();

    let mut fixture = MockHandleBuilder::new(Parent::Insecure);
    let child = Name::from_ascii("child.example.com.").unwrap();
    fixture.respond(&child, RecordType::DS, [], [unsigned_soa(&child)]);
    let (handle, queries) = fixture.build();

    let response = lookup_child_a(&handle).await.unwrap();
    assert_eq!(response.answers[0].proof, Proof::Insecure);
    assert_eq!(
        queries.count(&child, RecordType::DS),
        1,
        "the DS query for the child zone should only be sent once"
    );
}

/// A server answering a DS query for an insecure zone with an empty authority section must
/// still allow the zone to be recognized as insecure if its parent zone is insecure.
///
/// Regression test for <https://github.com/hickory-dns/hickory-dns/issues/3974>.
#[tokio::test]
async fn insecure_delegation_with_empty_ds_response() {
    subscribe();

    let mut fixture = MockHandleBuilder::new(Parent::Insecure);
    let child = Name::from_ascii("child.example.com.").unwrap();
    fixture.respond(&child, RecordType::DS, [], []);
    let (handle, _) = fixture.build();

    let response = lookup_child_a(&handle).await.unwrap();
    assert_eq!(response.answers[0].proof, Proof::Insecure);
}

/// The expected case: a DS query for an insecure zone is answered with the parent zone's SOA
/// record.
#[tokio::test]
async fn insecure_delegation_with_parent_soa_in_ds_response() {
    subscribe();

    let mut fixture = MockHandleBuilder::new(Parent::Insecure);
    let child = Name::from_ascii("child.example.com.").unwrap();
    let parent = Name::from_ascii("example.com.").unwrap();
    fixture.respond(&child, RecordType::DS, [], [unsigned_soa(&parent)]);
    let (handle, _) = fixture.build();

    let response = lookup_child_a(&handle).await.unwrap();
    assert_eq!(response.answers[0].proof, Proof::Insecure);
}

/// If the parent zone is secure, an unauthenticated DS response for the child zone must not be
/// accepted as proof of an insecure delegation, regardless of the SOA record it carries.
#[tokio::test]
async fn bogus_delegation_with_child_soa_in_ds_response() {
    subscribe();

    let mut fixture = MockHandleBuilder::new(Parent::Secure);
    let child = Name::from_ascii("child.example.com.").unwrap();
    fixture.respond(&child, RecordType::DS, [], [unsigned_soa(&child)]);
    let (handle, _) = fixture.build();

    let response = lookup_child_a(&handle).await.unwrap();
    assert_eq!(response.answers[0].proof, Proof::Bogus);
}

/// If the parent zone is secure, an empty DS response for the child zone must not be accepted
/// as proof of an insecure delegation.
#[tokio::test]
async fn bogus_delegation_with_empty_ds_response() {
    subscribe();

    let mut fixture = MockHandleBuilder::new(Parent::Secure);
    let child = Name::from_ascii("child.example.com.").unwrap();
    fixture.respond(&child, RecordType::DS, [], []);
    let (handle, _) = fixture.build();

    let response = lookup_child_a(&handle).await.unwrap();
    assert_eq!(response.answers[0].proof, Proof::Bogus);
}

/// Validation must keep the order of the answer section. The recursor orders a CNAME chain so
/// that it unrolls from the query name (#4013), and clients such as glibc fail the lookup if the
/// address record comes first.
///
/// Regression test for <https://github.com/hickory-dns/hickory-dns/issues/4040>.
#[tokio::test]
async fn cname_chain_order_survives_validation() {
    subscribe();

    let mut fixture = MockHandleBuilder::new(Parent::Insecure);
    let parent = Name::from_ascii("example.com.").unwrap();
    let child = Name::from_ascii("child.example.com.").unwrap();
    let alias = Name::from_ascii("alias.child.example.com.").unwrap();
    let intermediate = Name::from_ascii("intermediate.child.example.com.").unwrap();
    let www = Name::from_ascii("www.child.example.com.").unwrap();
    fixture.respond(&child, RecordType::DS, [], [unsigned_soa(&parent)]);
    fixture.respond(&alias, RecordType::NS, [], []);
    fixture.respond(&intermediate, RecordType::NS, [], []);
    fixture.respond(
        &alias,
        RecordType::A,
        [
            cname(&alias, &intermediate),
            cname(&intermediate, &www),
            a(&www),
        ],
        [],
    );
    let (handle, _) = fixture.build();

    // Three RRsets, so a hash order keeps the chain by chance one time in six: ask repeatedly.
    for _ in 0..20 {
        let response = handle
            .lookup(
                Query::query(alias.clone(), RecordType::A),
                DnsRequestOptions::default(),
            )
            .first_answer()
            .await
            .unwrap();

        let chain = response
            .answers
            .iter()
            .map(|record| (record.name.clone(), record.record_type()))
            .collect::<Vec<_>>();
        assert_eq!(
            chain,
            vec![
                (alias.clone(), RecordType::CNAME),
                (intermediate.clone(), RecordType::CNAME),
                (www.clone(), RecordType::A),
            ]
        );
    }
}

/// RFC 4035 section 5.3.1: the signer of an RRset must be the zone that contains it. The key of
/// `com.` must not be able to sign data of the zone `example.com.` below it.
#[tokio::test]
async fn parent_zone_cannot_sign_data_of_secure_child_zone() {
    subscribe();

    let example = Name::from_ascii("example.com.").unwrap();
    let www = Name::from_ascii("www.example.com.").unwrap();
    for name in [&www, &example] {
        let mut fixture = MockHandleBuilder::new(Parent::Secure);
        fixture.respond_signed_by_com(name);
        fixture.respond(&www, RecordType::NS, [], [unsigned_soa(&example)]);
        let (handle, _) = fixture.build();
        assert_eq!(lookup_a_proof(&handle, name).await, Proof::Bogus);
    }
}

/// The data of a zone without a DS record is insecure, also if it has a signature of the zone
/// above it.
#[tokio::test]
async fn parent_zone_signature_does_not_secure_insecure_child_zone() {
    subscribe();

    let example = Name::from_ascii("example.com.").unwrap();
    let www = Name::from_ascii("www.example.com.").unwrap();
    let mut fixture = MockHandleBuilder::new(Parent::Insecure);
    fixture.respond_signed_by_com(&www);
    fixture.respond(&www, RecordType::NS, [], [unsigned_soa(&example)]);
    let (handle, _) = fixture.build();
    assert_eq!(lookup_a_proof(&handle, &www).await, Proof::Insecure);
}

/// A name in the zone of the signer needs one more query, however many labels it has.
#[tokio::test]
async fn zone_signs_name_with_many_labels() {
    subscribe();

    let com = Name::from_ascii("com.").unwrap();
    let name = Name::from_ascii("a.b.c.d.com.").unwrap();
    let mut fixture = MockHandleBuilder::new(Parent::Secure);
    fixture.respond_signed_by_com(&name);
    fixture.respond(&name, RecordType::NS, [], [unsigned_soa(&com)]);
    let (handle, queries) = fixture.build();
    assert_eq!(lookup_a_proof(&handle, &name).await, Proof::Secure);
    let ns_queries = queries.0.lock().unwrap();
    let ns_queries = ns_queries.iter().filter(|q| q.query_type == RecordType::NS);
    assert_eq!(ns_queries.count(), 1);
}

/// The search for the zone is not authenticated, so only a proven delegation can make an answer
/// bogus. A server that fails for NS queries, or sends the wrong SOA record, does no harm.
#[tokio::test]
async fn zone_search_without_proven_delegation_is_ignored() {
    subscribe();

    let com = Name::from_ascii("com.").unwrap();
    let other = Name::from_ascii("other.com.").unwrap();
    let www = Name::from_ascii("www.other.com.").unwrap();
    for wrong_soa in [false, true] {
        let mut fixture = MockHandleBuilder::new(Parent::Secure);
        fixture.respond_signed_by_com(&www);
        if wrong_soa {
            fixture.respond(&www, RecordType::NS, [], [unsigned_soa(&other)]);
            let nsec = NSEC::new(
                Name::from_ascii("other0.com.").unwrap(),
                [RecordType::A, RecordType::RRSIG, RecordType::NSEC],
            );
            let nsec = RData::DNSSEC(DNSSECRData::NSEC(nsec));
            let mut authorities = sign([unsigned_soa(&com)], &fixture.com);
            authorities.extend(sign(
                [Record::from_rdata(other.clone(), TTL, nsec)],
                &fixture.com,
            ));
            fixture.respond(&other, RecordType::DS, [], authorities);
        }
        let (handle, _) = fixture.build();
        assert_eq!(lookup_a_proof(&handle, &www).await, Proof::Secure);
    }
}

/// RFC 4035 section 5.3.4: a wildcard answer is valid if an NSEC record covers the next closer name.
/// The record does not have to cover the wildcard, because that name exists. This is also so for the
/// target of a CNAME record.
#[tokio::test]
async fn nsec_wildcard_answer_is_secure() {
    subscribe();

    let com = Name::from_ascii("com.").unwrap();
    let www = Name::from_ascii("www.wild.com.").unwrap();
    let alias = Name::from_ascii("alias.com.").unwrap();
    let zzz = Name::from_ascii("zzz.wild.com.").unwrap();
    // From `*.wild.com.` to the apex: `www.wild.com.` does not exist.
    let good = ("*.wild.com.", &com);
    // Between two names that exist, without the record of the wildcard itself.
    let between = ("abc.wild.com.", &zzz);
    // `zzz.wild.com.` is after the name.
    let wrong = ("zzz.wild.com.", &com);
    for (name, query_type, (owner, next), secure) in [
        (&www, RecordType::A, good, true),
        (&www, RecordType::ANY, good, true),
        (&www, RecordType::ANY, between, true),
        (&alias, RecordType::A, good, true),
        (&www, RecordType::A, wrong, false),
        (&www, RecordType::ANY, wrong, false),
        (&alias, RecordType::A, wrong, false),
    ] {
        let mut fixture = MockHandleBuilder::new(Parent::Secure);
        let mut answers = expand("*.wild.com.", &www, &fixture.com);
        if name == &alias {
            answers.extend(sign([cname(&alias, &www)], &fixture.com));
        }
        let nsec = nsec(owner, next, [RecordType::A]);
        let authorities = sign([nsec], &fixture.com);
        fixture.respond(name, query_type, answers, authorities);
        fixture.respond(&www, RecordType::NS, [], [unsigned_soa(&com)]);
        let (handle, _) = fixture.build();
        let query = Query::query(name.clone(), query_type);
        let result = handle
            .lookup(query, DnsRequestOptions::default())
            .first_answer()
            .await;
        match result {
            Ok(response) => {
                assert!(secure, "{name} {owner}");
                let mut records = response
                    .answers
                    .iter()
                    .filter(|r| r.record_type() != RecordType::RRSIG);
                assert!(records.all(|r| r.proof == Proof::Secure));
            }
            Err(NetError::Dns(DnsError::Nsec { proof, .. })) => {
                assert!(!secure, "{name} {owner}");
                assert_eq!(proof, Proof::Bogus);
            }
            Err(error) => panic!("{name} {owner}: {error}"),
        }
    }
}

/// An RRSIG in the answer section does not make a wrong NODATA proof good.
#[tokio::test]
async fn unrelated_signature_does_not_prove_nsec3_no_data() {
    subscribe();

    let com = Name::from_ascii("com.").unwrap();
    let www = Name::from_ascii("www.com.").unwrap();
    let other = Name::from_ascii("other.com.").unwrap();
    let mut fixture = MockHandleBuilder::new(Parent::Secure);
    // One NSEC3 record of the apex covers all other names, but there is no proof for the wildcard.
    let hash = Nsec3HashAlgorithm::SHA1.hash(&[], &com, 0).unwrap();
    let owner = com
        .prepend_label(data_encoding::BASE32_DNSSEC.encode(hash.as_ref()))
        .unwrap();
    let nsec3 = NSEC3::try_new(
        Nsec3HashAlgorithm::SHA1,
        false,
        0,
        Vec::new(),
        hash.as_ref().to_vec(),
        [RecordType::SOA, RecordType::NS],
    )
    .unwrap();
    let nsec3 = Record::from_rdata(owner, TTL, RData::DNSSEC(DNSSECRData::NSEC3(nsec3)));
    let mut authorities = sign([unsigned_soa(&com)], &fixture.com);
    authorities.extend(sign([nsec3], &fixture.com));
    let mut signature = sign([a(&other)], &fixture.com).remove(1);
    if let RData::DNSSEC(DNSSECRData::RRSIG(rrsig)) = &signature.data {
        let mut input = rrsig.input().clone();
        input.num_labels = 1;
        let rrsig = RRSIG::from_sig(input, rrsig.sig().to_vec());
        signature.data = RData::DNSSEC(DNSSECRData::RRSIG(rrsig));
    }
    fixture.respond(&www, RecordType::A, [signature], authorities);
    let (handle, _) = fixture.build();
    let result = handle
        .lookup(
            Query::query(www, RecordType::A),
            DnsRequestOptions::default(),
        )
        .first_answer()
        .await;
    assert!(matches!(
        result,
        Err(NetError::Dns(DnsError::Nsec {
            proof: Proof::Bogus,
            ..
        }))
    ));
}

async fn lookup_a_proof(handle: &DnssecDnsHandle<MockHandle>, name: &Name) -> Proof {
    let response = handle
        .lookup(
            Query::query(name.clone(), RecordType::A),
            DnsRequestOptions::default(),
        )
        .first_answer()
        .await
        .unwrap();
    response.answers[0].proof
}

async fn lookup_child_a(handle: &DnssecDnsHandle<MockHandle>) -> Result<DnsResponse, NetError> {
    let name = Name::from_ascii("www.child.example.com.").unwrap();
    handle
        .lookup(
            Query::query(name, RecordType::A),
            DnsRequestOptions::default(),
        )
        .first_answer()
        .await
}

/// A signed root zone and a signed `com.` zone, delegating to `example.com.`, which in turn
/// delegates to `child.example.com.`. Both `example.com.` and `child.example.com.` are unsigned
/// zones, and `www.child.example.com.` has an A record.
///
/// If the `parent` configuration value is [`Parent::Secure`], `com.` zone will include a DS
/// record for the `example.com.` zone, establishing a secure delegation, even though the
/// `example.com.` zone's records are unsigned.
struct MockHandleBuilder {
    root: DnssecSigner,
    com: Arc<DnssecSigner>,
    responses: HashMap<(LowerName, RecordType), Message>,
}

impl MockHandleBuilder {
    fn new(parent: Parent) -> Self {
        let key =
            Ed25519SigningKey::from_pkcs8(&Ed25519SigningKey::generate_pkcs8().unwrap()).unwrap();
        let public_key = key.to_public_key().unwrap();
        let root = DnssecSigner::new(
            DNSKEY::from_key(&public_key),
            Box::new(key),
            Name::root(),
            Duration::from_secs(86400),
        );

        let key =
            Ed25519SigningKey::from_pkcs8(&Ed25519SigningKey::generate_pkcs8().unwrap()).unwrap();
        let com_public_key = key.to_public_key().unwrap();
        let com = Arc::new(DnssecSigner::new(
            DNSKEY::from_key(&com_public_key),
            Box::new(key),
            Name::from_ascii("com.").unwrap(),
            Duration::from_secs(86400),
        ));

        let mut new = Self {
            root,
            com: com.clone(),
            responses: HashMap::default(),
        };

        let key =
            Ed25519SigningKey::from_pkcs8(&Ed25519SigningKey::generate_pkcs8().unwrap()).unwrap();
        let example_public_key = key.to_public_key().unwrap();
        let example = DnssecSigner::new(
            DNSKEY::from_key(&example_public_key),
            Box::new(key),
            Name::from_ascii("example.com.").unwrap(),
            Duration::from_secs(86400),
        );

        let child = Name::from_ascii("child.example.com.").unwrap();
        let www = Name::from_ascii("www.child.example.com.").unwrap();

        new.respond(
            &new.root.signer_name().clone(),
            RecordType::DNSKEY,
            sign([dnskey(&new.root)], &new.root),
            [],
        );
        new.respond(
            com.signer_name(),
            RecordType::DS,
            sign([ds(&com, &com_public_key)], &new.root),
            [],
        );
        new.respond(
            com.signer_name(),
            RecordType::DNSKEY,
            sign([dnskey(&com)], &com),
            [],
        );
        new.respond(
            example.signer_name(),
            RecordType::NS,
            [ns(example.signer_name())],
            [],
        );

        match parent {
            Parent::Insecure => {
                let mut authorities = sign([unsigned_soa(com.signer_name())], &com);
                authorities.extend(sign(
                    [Record::from_rdata(
                        example.signer_name().clone(),
                        TTL,
                        RData::DNSSEC(DNSSECRData::NSEC(NSEC::new(
                            Name::from_ascii("example0.com.").unwrap(),
                            [RecordType::NS, RecordType::RRSIG, RecordType::NSEC],
                        ))),
                    )],
                    &com,
                ));
                new.respond(example.signer_name(), RecordType::DS, [], authorities);
            }
            Parent::Secure => {
                new.respond(
                    example.signer_name(),
                    RecordType::DS,
                    sign([ds(&example, &example_public_key)], &com),
                    [],
                );
            }
        }

        new.respond(&child, RecordType::NS, [ns(&child)], []);
        new.respond(&www, RecordType::NS, [], []);
        new.respond(&www, RecordType::A, [a(&www)], []);
        new
    }

    /// Answer the A query for a name with a record that has a signature of `com.`.
    fn respond_signed_by_com(&mut self, name: &Name) {
        let answers = sign([a(name)], &self.com);
        self.respond(name, RecordType::A, answers, []);
    }

    fn respond(
        &mut self,
        name: &Name,
        record_type: RecordType,
        answers: impl IntoIterator<Item = Record>,
        authorities: impl IntoIterator<Item = Record>,
    ) {
        let mut message = Message::query();
        message.metadata.response_code = ResponseCode::NoError;
        message.add_answers(answers);
        message.add_authorities(authorities);
        self.responses
            .insert((LowerName::from(name), record_type), message);
    }

    fn build(self) -> (DnssecDnsHandle<MockHandle>, QueryLog) {
        let Self {
            root, responses, ..
        } = self;
        let queries = QueryLog::default();
        let handle = MockHandle {
            responses: Arc::new(responses),
            queries: queries.clone(),
        };

        let mut anchors = TrustAnchors::empty();
        anchors.insert(&root.key().to_public_key().unwrap());

        (
            DnssecDnsHandle::with_trust_anchor(handle, Arc::new(anchors)),
            queries,
        )
    }
}

#[derive(Clone, Copy)]
enum Parent {
    Insecure,
    Secure,
}

/// Sign the given RRset with this zone's key, returning the records and their RRSIG.
fn sign(records: impl IntoIterator<Item = Record>, signer: &DnssecSigner) -> Vec<Record> {
    let mut records = records.into_iter().collect::<Vec<_>>();
    let first = records.first().expect("RRset must not be empty");
    let mut rrset = RecordSet::with_ttl(first.name.clone(), first.record_type(), TTL);
    for record in &records {
        rrset.insert(record.clone(), 0);
    }

    let inception = OffsetDateTime::now_utc() - Duration::from_secs(3600);
    let rrsig = RRSIG::from_rrset(&rrset, DNSClass::IN, inception, signer).unwrap();
    records.push(Record::from_rdata(
        first.name.clone(),
        TTL,
        RData::DNSSEC(DNSSECRData::RRSIG(rrsig)),
    ));
    records
}

/// A signed A RRset for `name` that was expanded from `wildcard`.
fn expand(wildcard: &str, name: &Name, signer: &DnssecSigner) -> Vec<Record> {
    let mut records = sign([a(&Name::from_ascii(wildcard).unwrap())], signer);
    for record in &mut records {
        record.name = name.clone();
    }
    records
}

fn nsec(owner: &str, next: &Name, types: impl IntoIterator<Item = RecordType>) -> Record {
    let types = types
        .into_iter()
        .chain([RecordType::RRSIG, RecordType::NSEC]);
    let nsec = NSEC::new(next.clone(), types);
    let data = RData::DNSSEC(DNSSECRData::NSEC(nsec));
    Record::from_rdata(Name::from_ascii(owner).unwrap(), TTL, data)
}

fn ds(signer: &DnssecSigner, pub_key: &PublicKeyBuf) -> Record {
    let ds = DS::from_key(pub_key, signer.signer_name(), DigestType::SHA256).unwrap();
    Record::from_rdata(
        signer.signer_name().clone(),
        TTL,
        RData::DNSSEC(DNSSECRData::DS(ds)),
    )
}

fn dnskey(signer: &DnssecSigner) -> Record {
    Record::from_rdata(
        signer.signer_name().clone(),
        TTL,
        RData::DNSSEC(DNSSECRData::DNSKEY(signer.to_dnskey())),
    )
}

fn unsigned_soa(name: &Name) -> Record {
    Record::from_rdata(
        name.clone(),
        TTL,
        RData::SOA(SOA::new(
            Name::from_ascii("ns.")
                .unwrap()
                .append_domain(name)
                .unwrap(),
            Name::from_ascii("admin.")
                .unwrap()
                .append_domain(name)
                .unwrap(),
            1,
            3600,
            3600,
            3600,
            3600,
        )),
    )
}

fn ns(name: &Name) -> Record {
    Record::from_rdata(
        name.clone(),
        TTL,
        RData::NS(NS(Name::from_ascii("ns.")
            .unwrap()
            .append_domain(name)
            .unwrap())),
    )
}

fn cname(name: &Name, target: &Name) -> Record {
    Record::from_rdata(name.clone(), TTL, RData::CNAME(CNAME(target.clone())))
}

fn a(name: &Name) -> Record {
    Record::from_rdata(name.clone(), TTL, RData::A(A(Ipv4Addr::new(192, 0, 2, 1))))
}

#[derive(Clone, Default)]
struct QueryLog(Arc<Mutex<Vec<Query>>>);

impl QueryLog {
    fn count(&self, name: &Name, record_type: RecordType) -> usize {
        self.0
            .lock()
            .unwrap()
            .iter()
            .filter(|query| &query.name == name && query.query_type == record_type)
            .count()
    }
}

#[derive(Clone)]
struct MockHandle {
    responses: Arc<HashMap<(LowerName, RecordType), Message>>,
    queries: QueryLog,
}

impl DnsHandle for MockHandle {
    type Response = Pin<Box<dyn Stream<Item = Result<DnsResponse, NetError>> + Send>>;
    type Runtime = TokioRuntimeProvider;

    fn send(&self, request: DnsRequest) -> Self::Response {
        let query = request.queries[0].clone();
        self.queries.0.lock().unwrap().push(query.clone());

        let key = (LowerName::from(&query.name), query.query_type);
        let Some(message) = self.responses.get(&key) else {
            return Box::pin(stream::once(future::err(NetError::from(format!(
                "no canned response for {query}"
            )))));
        };

        let mut message = message.clone();
        message.metadata.id = request.metadata.id;
        message.add_query(query);
        let response = DnsResponse::from_message(message.into_response()).unwrap();
        Box::pin(stream::once(future::ok(response)))
    }
}

const TTL: u32 = 3600;

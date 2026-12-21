//! DSL entries vs hand-written equivalents, row by row on LiteSVM.
//!
//! ELFs (build first, see scripts/check-dsl-entries.sh):
//!   build/dsl_deposit.so   LeanSVM.Verify.VerifiedHandlerTest.demoEntry          (--certify)
//!   build/dsl_transfer.so  LeanSVM.Verify.VerifiedHandlerTest.demoTransferEntry  (--certify)
//!   build/dsl_close.so     LeanSVM.Verify.VerifiedCpiHandlerTest.demoCloseEntry  (--certify)
//!   build/hand_{deposit,transfer,close}.so  Examples.DslHandBaseline.*Entry       (--certify)
//!
//! Every row runs on both ELFs in a fresh LiteSVM with the same keys; the result, every
//! account's lamports/owner/data, and the program logs must be equal. CU of both is printed
//! (the DSL may differ only where its guard order differs: `parsePrefixStrict` rejects a
//! duplicate account before walking the next one, so aliased rows cost it fewer CU).
use {
    litesvm::LiteSVM,
    solana_account::Account,
    solana_address::Address,
    solana_instruction::{account_meta::AccountMeta, Instruction},
    solana_keypair::Keypair,
    solana_message::Message,
    solana_signer::Signer,
    solana_transaction::Transaction,
    std::path::PathBuf,
};

const DEMO_MAGIC: u64 = 0x5641554C54303031;
const RECEIPT_MAGIC: u64 = 0x5245435430303031;
const LAMPORTS: u64 = 1_000_000_000;

fn load(name: &str) -> Vec<u8> {
    let p = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../build").join(name);
    std::fs::read(&p).unwrap_or_else(|e| panic!("{}: {e} (run scripts/check-dsl-entries.sh)", p.display()))
}

fn pid() -> Address {
    Address::new_from_array([7u8; 32])
}

fn addr(b: u8) -> Address {
    Address::new_from_array([b; 32])
}

fn vault(bal: u64, magic: u64, len: usize) -> Vec<u8> {
    let mut d = vec![0u8; len];
    let m = magic.to_le_bytes();
    let n = len.min(8);
    d[..n].copy_from_slice(&m[..n]);
    if len >= 16 {
        d[8..16].copy_from_slice(&bal.to_le_bytes());
    }
    d
}

/// One row: accounts to preload (key, owner, lamports, data), instruction metas, data, extra signers.
struct Row {
    name: &'static str,
    accts: Vec<(Address, Address, u64, Vec<u8>)>,
    metas: Vec<AccountMeta>,
    data: Vec<u8>,
    signers: Vec<usize>, // indices into the row's keypairs
    expect_ok: bool,
}

#[derive(Debug, PartialEq)]
struct Outcome {
    ok: Result<(), String>,
    accts: Vec<Option<(u64, Address, Vec<u8>)>>,
    logs: Vec<String>,
}

fn run(so: &[u8], row: &Row, kps: &[Keypair], payer: &Keypair) -> (Outcome, u64) {
    let mut svm = LiteSVM::new();
    svm.add_program(pid(), so).unwrap();
    svm.airdrop(&payer.pubkey(), 10 * LAMPORTS).unwrap();
    for (k, owner, lam, data) in &row.accts {
        svm.set_account(*k, Account { lamports: *lam, data: data.clone(), owner: *owner, ..Default::default() })
            .unwrap();
    }
    let ix = Instruction { program_id: pid(), accounts: row.metas.clone(), data: row.data.clone() };
    let msg = Message::new(&[ix], Some(&payer.pubkey()));
    let mut signers: Vec<&Keypair> = vec![payer];
    for &i in &row.signers {
        signers.push(&kps[i]);
    }
    let tx = Transaction::new(&signers, msg, svm.latest_blockhash());
    let (ok, logs, cu) = match svm.send_transaction(tx) {
        Ok(m) => (Ok(()), m.logs, m.compute_units_consumed),
        Err(f) => (Err(format!("{:?}", f.err)), f.meta.logs, f.meta.compute_units_consumed),
    };
    let accts = row
        .accts
        .iter()
        .map(|(k, ..)| svm.get_account(k).filter(|a| a.lamports > 0).map(|a| (a.lamports, a.owner, a.data)))
        .collect();
    // CU is compared separately; drop the runtime's "consumed N of M compute units" line.
    let logs = logs.into_iter().filter(|l| !l.contains(" compute units")).collect();
    (Outcome { ok, accts, logs }, cu)
}

fn compare(label: &str, dsl: &str, hand: &str, rows: Vec<Row>, kps: &[Keypair]) {
    let (d, h) = (load(dsl), load(hand));
    let payer = Keypair::new();
    println!("{label}: ELF {dsl} = {} B, {hand} = {} B", d.len(), h.len());
    println!("  {:<28} {:>8} {:>8} {:>6}  result", "row", "dsl CU", "hand CU", "diff");
    for row in &rows {
        let (od, cd) = run(&d, row, kps, &payer);
        let (oh, ch) = run(&h, row, kps, &payer);
        assert_eq!(od, oh, "{label}/{}: DSL and hand-written ELFs differ", row.name);
        assert_eq!(od.ok.is_ok(), row.expect_ok, "{label}/{}: unexpected result {:?}", row.name, od.ok);
        let res = match &od.ok {
            Ok(()) => "ok".to_string(),
            Err(e) => e.clone(),
        };
        println!("  {:<28} {:>8} {:>8} {:>+6}  {res}", row.name, cd, ch, cd as i64 - ch as i64);
    }
}

#[test]
fn deposit_rows() {
    let kps: Vec<Keypair> = (0..1).map(|_| Keypair::new()).collect();
    let (v, a) = (addr(2), kps[0].pubkey());
    let amt = |x: u64| x.to_le_bytes().to_vec();
    let base = |data: Vec<u8>, owner: Address| {
        vec![(v, owner, LAMPORTS, data), (a, Address::default(), LAMPORTS, vec![])]
    };
    let m = |w: bool, s: bool| vec![AccountMeta { pubkey: v, is_signer: false, is_writable: w }, AccountMeta { pubkey: a, is_signer: s, is_writable: false }];
    let row = |name, accts, metas, data, signers: Vec<usize>, expect_ok| Row { name, accts, metas, data, signers, expect_ok };
    let rows = vec![
        row("ok 100+42", base(vault(100, DEMO_MAGIC, 16), pid()), m(true, true), amt(42), vec![0], true),
        row("ok trailing account", { let mut x = base(vault(100, DEMO_MAGIC, 24), pid()); x.push((addr(9), Address::default(), LAMPORTS, vec![])); x },
            { let mut x = m(true, true); x.push(AccountMeta::new_readonly(addr(9), false)); x }, amt(1), vec![0], true),
        row("missing signer", base(vault(100, DEMO_MAGIC, 16), pid()), m(true, false), amt(42), vec![], false),
        row("vault read-only", base(vault(100, DEMO_MAGIC, 16), pid()), m(false, true), amt(42), vec![0], false),
        row("wrong owner", base(vault(100, DEMO_MAGIC, 16), addr(5)), m(true, true), amt(42), vec![0], false),
        row("short data (8 B)", base(vault(100, DEMO_MAGIC, 8), pid()), m(true, true), amt(42), vec![0], false),
        row("bad magic", base(vault(100, 0, 16), pid()), m(true, true), amt(42), vec![0], false),
        row("overflow", base(vault(u64::MAX - 1, DEMO_MAGIC, 16), pid()), m(true, true), amt(42), vec![0], false),
        row("short ix (4 B)", base(vault(100, DEMO_MAGIC, 16), pid()), m(true, true), vec![1, 2, 3, 4], vec![0], false),
        row("one account", base(vault(100, DEMO_MAGIC, 16), pid()), vec![AccountMeta::new(v, false)], amt(42), vec![], false),
        row("aliased [vault, vault]", base(vault(100, DEMO_MAGIC, 16), pid()), vec![AccountMeta::new(v, false), AccountMeta::new(v, false)], amt(42), vec![], false),
    ];
    compare("deposit", "dsl_deposit.so", "hand_deposit.so", rows, &kps);
}

#[test]
fn transfer_rows() {
    let kps: Vec<Keypair> = (0..1).map(|_| Keypair::new()).collect();
    let (v0, v1, a) = (addr(2), addr(4), kps[0].pubkey());
    let amt = |x: u64| x.to_le_bytes().to_vec();
    let acc = |b0: u64, m0: u64, b1: u64, m1: u64| {
        vec![(v0, pid(), LAMPORTS, vault(b0, m0, 16)), (v1, pid(), LAMPORTS, vault(b1, m1, 16)), (a, Address::default(), LAMPORTS, vec![])]
    };
    let m = |s: bool| vec![AccountMeta::new(v0, false), AccountMeta::new(v1, false), AccountMeta { pubkey: a, is_signer: s, is_writable: false }];
    let row = |name, accts, metas, data, signers: Vec<usize>, expect_ok| Row { name, accts, metas, data, signers, expect_ok };
    let rows = vec![
        row("ok 100-42 / 25+42", acc(100, DEMO_MAGIC, 25, DEMO_MAGIC), m(true), amt(42), vec![0], true),
        row("underflow", acc(10, DEMO_MAGIC, 25, DEMO_MAGIC), m(true), amt(42), vec![0], false),
        row("overflow on to", acc(100, DEMO_MAGIC, u64::MAX, DEMO_MAGIC), m(true), amt(42), vec![0], false),
        row("bad magic on to", acc(100, DEMO_MAGIC, 25, 0), m(true), amt(42), vec![0], false),
        row("missing signer", acc(100, DEMO_MAGIC, 25, DEMO_MAGIC), m(false), amt(42), vec![], false),
        row("short ix", acc(100, DEMO_MAGIC, 25, DEMO_MAGIC), m(true), vec![0; 7], vec![0], false),
        row("aliased [v0, v0, auth]", acc(100, DEMO_MAGIC, 25, DEMO_MAGIC),
            vec![AccountMeta::new(v0, false), AccountMeta::new(v0, false), AccountMeta::new_readonly(a, true)], amt(42), vec![0], false),
        row("two accounts", acc(100, DEMO_MAGIC, 25, DEMO_MAGIC), vec![AccountMeta::new(v0, false), AccountMeta::new(v1, false)], amt(42), vec![], false),
    ];
    compare("transfer", "dsl_transfer.so", "hand_transfer.so", rows, &kps);
}

#[test]
fn close_rows() {
    let kps: Vec<Keypair> = (0..1).map(|_| Keypair::new()).collect();
    let (r, d) = (addr(41), kps[0].pubkey());
    let acc = |owner: Address, data: Vec<u8>| {
        vec![(r, owner, 2_000_000, data), (d, Address::default(), LAMPORTS, vec![])]
    };
    let m = |dw: bool, ds: bool| vec![AccountMeta::new(r, false), AccountMeta { pubkey: d, is_signer: ds, is_writable: dw }];
    let rec = |magic: u64, len: usize| vault(0, magic, len);
    let row = |name, accts, metas, signers: Vec<usize>, expect_ok| Row { name, accts, metas, data: vec![], signers, expect_ok };
    let rows = vec![
        row("ok close", acc(pid(), rec(RECEIPT_MAGIC, 8)), m(true, true), vec![0], true),
        row("ok close (24 B receipt)", acc(pid(), rec(RECEIPT_MAGIC, 24)), m(true, true), vec![0], true),
        row("dest not signer", acc(pid(), rec(RECEIPT_MAGIC, 8)), m(true, false), vec![], false),
        row("wrong owner", acc(addr(5), rec(RECEIPT_MAGIC, 8)), m(true, true), vec![0], false),
        row("bad magic", acc(pid(), rec(1, 8)), m(true, true), vec![0], false),
        row("short data (4 B)", acc(pid(), rec(RECEIPT_MAGIC, 4)), m(true, true), vec![0], false),
        row("aliased [r, r]", acc(pid(), rec(RECEIPT_MAGIC, 8)), vec![AccountMeta::new(r, false), AccountMeta::new(r, false)], vec![], false),
    ];
    compare("close", "dsl_close.so", "hand_close.so", rows, &kps);
}

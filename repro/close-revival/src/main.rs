//! LiteSVM repro: Toly's `demoClose` (VerifiedCloseHandler) inside a multi-instruction transaction.
//! Usage: dsl-close-revival <democlose.so>   (FEATURES=<file> selects the live mainnet feature set)
use litesvm::LiteSVM;
use solana_account::Account;
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_message::Message;
use solana_signer::Signer;
use solana_transaction::Transaction;
use std::str::FromStr;

const MAGIC: u64 = 0x5245435430303031;
const PAYLOAD: u64 = 0x0807060504030201;

fn features(path: &str) -> agave_feature_set::FeatureSet {
    let mut fs = agave_feature_set::FeatureSet::default();
    for line in std::fs::read_to_string(path).expect("features file").lines() {
        let mut it = line.split_whitespace();
        let (Some(k), Some(slot)) = (it.next(), it.next()) else { continue };
        fs.activate(&Address::from_str(k).unwrap(), slot.parse::<u64>().unwrap());
    }
    fs
}

fn new_svm() -> LiteSVM {
    match std::env::var("FEATURES") {
        Ok(p) if !p.is_empty() => LiteSVM::default()
            .with_feature_set(features(&p))
            .with_builtins()
            .with_lamports(1_000_000u64 * 1_000_000_000)
            .with_sysvars()
            .with_feature_accounts()
            .with_default_programs()
            .with_sigverify(true)
            .with_blockhash_check(true),
        _ => LiteSVM::new(),
    }
}

fn system_transfer(from: &Address, to: &Address, lamports: u64) -> Instruction {
    let mut data = 2u32.to_le_bytes().to_vec();
    data.extend_from_slice(&lamports.to_le_bytes());
    Instruction {
        program_id: Address::default(), // system program = 111..1 = all-zero address
        accounts: vec![AccountMeta::new(*from, true), AccountMeta::new(*to, false)],
        data,
    }
}

fn close_ix(pid: &Address, receipt: &Address, dest: &Address) -> Instruction {
    Instruction {
        program_id: *pid,
        accounts: vec![AccountMeta::new(*receipt, false), AccountMeta::new(*dest, true)],
        data: vec![],
    }
}

fn show(svm: &LiteSVM, label: &str, k: &Address, pid: &Address) {
    match svm.get_account(k) {
        None => println!("  {label}: <absent>"),
        Some(a) if a.lamports == 0 && a.data.is_empty() => println!("  {label}: <absent> (0 lamports, empty)"),
        Some(a) => {
            let owner = if a.owner == *pid { "PROGRAM".to_string() } else if a.owner == Address::default() { "SYSTEM".to_string() } else { a.owner.to_string() };
            let w0 = if a.data.len() >= 8 { format!("{:#018x}", u64::from_le_bytes(a.data[0..8].try_into().unwrap())) } else { "-".into() };
            let w1 = if a.data.len() >= 16 { format!("{:#018x}", u64::from_le_bytes(a.data[8..16].try_into().unwrap())) } else { "-".into() };
            println!("  {label}: owner={owner} lamports={} data_len={} word0={w0} word1={w1}", a.lamports, a.data.len());
        }
    }
}

fn run(name: &str, elf: &[u8], extra: &dyn Fn(&Address, &Address, &Address, u64) -> Vec<Instruction>) {
    let mut svm = new_svm();
    let pid = Address::new_unique();
    svm.add_program(pid, elf).expect("add_program");
    let payer = Keypair::new();
    svm.airdrop(&payer.pubkey(), 10_000_000_000).unwrap();
    let receipt = Address::new_unique();
    let mut data = MAGIC.to_le_bytes().to_vec();
    data.extend_from_slice(&PAYLOAD.to_le_bytes());
    let rent16 = svm.minimum_balance_for_rent_exemption(16);
    svm.set_account(receipt, Account { lamports: rent16, data, owner: pid, executable: false, rent_epoch: 0 }).unwrap();
    println!("== {name}");
    show(&svm, "receipt before", &receipt, &pid);
    let ixs = extra(&pid, &receipt, &payer.pubkey(), rent16);
    let msg = Message::new(&ixs, Some(&payer.pubkey()));
    let tx = Transaction::new(&[&payer], msg, svm.latest_blockhash());
    match svm.send_transaction(tx) {
        Ok(m) => println!("  tx OK, logs: {:?}", m.logs.iter().filter(|l| !l.contains("consumed")).collect::<Vec<_>>()),
        Err(e) => println!("  tx ERR {:?}, logs: {:?}", e.err, e.meta.logs),
    }
    show(&svm, "receipt after ", &receipt, &pid);
}

fn main() {
    let path = std::env::args().nth(1).expect("usage: dsl-close-revival <democlose.so>");
    let elf = std::fs::read(&path).unwrap();
    println!("features: {}", std::env::var("FEATURES").unwrap_or_else(|_| "litesvm default".into()));
    run("S0 [close]", &elf, &|pid, r, d, _| vec![close_ix(pid, r, d)]);
    run("S1 [close, system transfer payer->receipt rent16]", &elf, &|pid, r, d, rent| {
        vec![close_ix(pid, r, d), system_transfer(d, r, rent)]
    });
    run("S2 [close, close]", &elf, &|pid, r, d, _| vec![close_ix(pid, r, d), close_ix(pid, r, d)]);
}

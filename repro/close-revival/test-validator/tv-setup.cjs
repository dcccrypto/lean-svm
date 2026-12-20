// Generates ids + preloaded receipt accounts for the solana-test-validator cross-check.
// usage: node tv-setup.cjs OUTDIR   (NODE_PATH must contain @solana/web3.js)
const { Keypair } = require("@solana/web3.js");
const fs = require("fs");
const out = process.argv[2];
fs.mkdirSync(out, { recursive: true });
const prog = Keypair.generate();
const MAGIC = Buffer.from("3130303054434552", "hex"); // u64 LE 0x5245435430303031
const PAYLOAD = Buffer.from("0102030405060708", "hex"); // u64 LE 0x0807060504030201
const cfg = { program: prog.publicKey.toBase58(), receipts: {} };
for (const s of ["S0", "S1", "S2"]) {
  const kp = Keypair.generate();
  cfg.receipts[s] = kp.publicKey.toBase58();
  const data = Buffer.concat([MAGIC, PAYLOAD]);
  fs.writeFileSync(`${out}/receipt-${s}.json`, JSON.stringify({
    pubkey: kp.publicKey.toBase58(),
    account: { lamports: 1002240, data: [data.toString("base64"), "base64"], owner: prog.publicKey.toBase58(), executable: false, rentEpoch: 0, space: 16 },
  }));
}
fs.writeFileSync(`${out}/cfg.json`, JSON.stringify(cfg, null, 1));
fs.writeFileSync(`${out}/program-keypair.json`, JSON.stringify(Array.from(prog.secretKey)));
console.log(JSON.stringify(cfg));

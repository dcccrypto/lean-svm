// Runs the close-revival scenarios against a local solana-test-validator.
// usage: node tv-run.cjs RPC_URL CFG_JSON
const W = require("@solana/web3.js");
const fs = require("fs");
const [url, cfgPath] = process.argv.slice(2);
const cfg = JSON.parse(fs.readFileSync(cfgPath));
const conn = new W.Connection(url, "confirmed");
const pid = new W.PublicKey(cfg.program);
const show = async (label, k) => {
  const a = await conn.getAccountInfo(new W.PublicKey(k), "confirmed");
  if (!a) return console.log(`  ${label}: <absent>`);
  const d = Buffer.from(a.data);
  const owner = a.owner.equals(pid) ? "PROGRAM" : a.owner.equals(W.SystemProgram.programId) ? "SYSTEM" : a.owner.toBase58();
  const w = (o) => (d.length >= o + 8 ? "0x" + d.readBigUInt64LE(o).toString(16).padStart(16, "0") : "-");
  console.log(`  ${label}: owner=${owner} lamports=${a.lamports} data_len=${d.length} word0=${w(0)} word1=${w(8)}`);
};
const close = (r, d) => new W.TransactionInstruction({ programId: pid, keys: [{ pubkey: r, isSigner: false, isWritable: true }, { pubkey: d, isSigner: true, isWritable: true }], data: Buffer.alloc(0) });
(async () => {
  const payer = W.Keypair.generate();
  const sig = await conn.requestAirdrop(payer.publicKey, 10e9);
  await conn.confirmTransaction(sig, "confirmed");
  console.log("runtime:", JSON.stringify(await conn.getVersion()));
  const scen = {
    S0: (r) => [close(r, payer.publicKey)],
    S1: (r) => [close(r, payer.publicKey), W.SystemProgram.transfer({ fromPubkey: payer.publicKey, toPubkey: r, lamports: 1002240 })],
    S2: (r) => [close(r, payer.publicKey), close(r, payer.publicKey)],
  };
  const names = { S0: "[close]", S1: "[close, system transfer payer->receipt rent16]", S2: "[close, close]" };
  for (const s of ["S0", "S1", "S2"]) {
    const r = new W.PublicKey(cfg.receipts[s]);
    console.log(`== ${s} ${names[s]}`);
    await show("receipt before", r);
    const tx = new W.Transaction().add(...scen[s](r));
    try {
      const sg = await W.sendAndConfirmTransaction(conn, tx, [payer], { commitment: "confirmed", skipPreflight: true });
      const t = await conn.getTransaction(sg, { commitment: "confirmed", maxSupportedTransactionVersion: 0 });
      console.log("  tx OK, logs:", JSON.stringify((t.meta.logMessages || []).filter((l) => !l.includes("consumed"))));
    } catch (e) {
      console.log("  tx ERR:", String(e.message).split("\n")[0], JSON.stringify((e.logs || []).filter((l) => !l.includes("consumed"))));
    }
    await show("receipt after ", r);
  }
})().catch((e) => { console.error(e); process.exit(1); });

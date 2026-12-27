"""diag.py PROGDIR ENTRY: measures every module of the newest certificate, then what the kernel unfolds in the dearest theorems."""
import glob, os, re, subprocess, sys, concurrent.futures as cf
prog, tops = sys.argv[1], int(sys.argv[2])
d = max(glob.glob(".lake/build/cert-cache/*/*"), key=os.path.getmtime)
final = min((os.path.basename(f)[:-5] for f in glob.glob(d + "/LsvmKernelCert_*.lean")), key=len)
env = dict(os.environ, LEAN_PATH=f"{d}:{prog}", MEASURE_NO_RECHECK="1")
def meas(f):
    r = subprocess.run(["lake", "env", "lean", "--run", "scripts/cert-scale/measure.lean", f], env=env, capture_output=True, text=True)
    out = []
    for l in (r.stdout + r.stderr).splitlines():
        m = re.match(r"cmd \[(.*?)\] (\d+) ms cpu (\d+) ms rss (\d+)", l)
        if m: out.append((int(m[3]) / 1000, int(m[4]), m[1].replace(final + ".", "").split(",")[0].strip()))
    return f, out
files = sorted(glob.glob(d + "/LsvmKernelCert_*.lean"))
with cf.ThreadPoolExecutor(3) as ex: res = list(ex.map(meas, files))
allc = []
for f, out in sorted(res, key=lambda x: -sum(c[0] for c in x[1])):
    n = os.path.basename(f)[len(final):-5] or "final"
    print(f"== {n}: {sum(c[0] for c in out):.0f} s, rss {max([c[1] for c in out] or [0])} MB, {len(out)} commands;", ", ".join(f"{c[2]} {c[0]:.1f}" for c in sorted(out, reverse=True)[:6]))
    allc += [(c[0], c[2], f) for c in out]
print("sum of commands", sum(c[0] for c in allc))
fam = {}
for c in allc:
    k = re.sub(r"\d+", "#", c[1]); fam.setdefault(k, [0, 0]); fam[k][0] += c[0]; fam[k][1] += 1
for k, v in sorted(fam.items(), key=lambda x: -x[1][0])[:40]: print(f"   {v[0]:8.1f} s {v[1]:5d} x {k}")
seen = {}
for t, name, f in sorted(allc, reverse=True):
    k = re.sub(r"\d+", "#", name)
    if k in seen or len(seen) >= tops: continue
    seen[k] = 1
    blocks = re.split(r"\n(?=theorem |def |end )", open(f).read())
    hit = [b for b in blocks if re.match(rf"theorem {re.escape(name)}\b", b)]
    if not hit: continue
    keep = ["set_option Elab.async false\nset_option diagnostics true\nset_option diagnostics.threshold 1000\n" + b if b is hit[0] else b
            for b in blocks if not b.startswith("theorem ") or b is hit[0]]
    open(d + "/diag.lean", "w").write("\n".join(keep))
    r = subprocess.run(["lake", "env", "lean", d + "/diag.lean"], env=env, capture_output=True, text=True)
    k = r.stdout.find("[kernel]"); print(f"-- {name} {t:.1f} s\n" + (r.stdout[k:k + 2600] if k >= 0 else r.stdout[:800]), flush=True)

#!/usr/bin/env python3
"""Aggregate per-pair times.tsv files into a table (median, min, max, per-pair ratios)."""
import csv, glob, json, statistics as st, sys, os

root = sys.argv[1]
rows = []
for f in sorted(glob.glob(os.path.join(root, "*", "times.tsv"))):
    with open(f) as fh:
        rows += list(csv.DictReader(fh, delimiter="\t"))
pairs = {}
for r in rows:
    if r["rc"] != "0":
        continue
    p = pairs.setdefault(int(r["rep"]), {"base": {}, "patched": {}})
    p[r["side"]][r["phase"]] = (float(r["wall_s"]), float(r["user_s"]) + float(r["sys_s"]))

def phase_total(side, rep, kind):
    d = pairs[rep][side]
    ph = [k for k in d if k.startswith("certify_")]
    if kind == "build":
        return d.get("lake_build")
    if not ph:
        return None
    return (sum(d[k][0] for k in ph), sum(d[k][1] for k in ph))

out = {}
lines = []
for kind in ("build", "certify"):
    for i, name in ((0, "wall"), (1, "cpu")):
        b, p, ratios = [], [], []
        for rep in sorted(pairs):
            x, y = phase_total("base", rep, kind), phase_total("patched", rep, kind)
            if x is None or y is None:
                continue
            b.append(x[i]); p.append(y[i]); ratios.append(y[i] / x[i] - 1.0)
        if not b:
            continue
        key = f"{kind}_{name}"
        out[key] = dict(n=len(b), base=b, patched=p, ratio_pct=[round(100 * r, 2) for r in ratios],
                        base_median=st.median(b), patched_median=st.median(p),
                        median_pair_delta_pct=round(100 * st.median(ratios), 2),
                        delta_of_medians_pct=round(100 * (st.median(p) / st.median(b) - 1), 2))
        lines.append(
            f"| {kind} {name} | {len(b)} | {st.median(b):.1f} ({min(b):.1f}-{max(b):.1f}) | "
            f"{st.median(p):.1f} ({min(p):.1f}-{max(p):.1f}) | "
            f"{100 * st.median(ratios):+.1f}% (pairs {min(ratios)*100:+.1f}..{max(ratios)*100:+.1f}%) |")
hdr = ["| metric (s) | pairs | base median (min-max) | patched median (min-max) | per-pair change, median (range) |",
       "|---|---|---|---|---|"]
txt = "\n".join(hdr + lines)
print(txt)
json.dump(out, open(os.path.join(root, "summary.json"), "w"), indent=1)
open(os.path.join(root, "summary.md"), "w").write(txt + "\n")

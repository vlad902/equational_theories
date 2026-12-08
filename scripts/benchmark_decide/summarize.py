#!/usr/bin/env python3
"""Summarize a results CSV written by run.py.

Prints, per backend (and per family of generated files), the number of files that succeeded,
failed or timed out, and the total time. Times are given both raw and net of the fixed import
cost, estimated as the median time of the `import-only` stub runs. Totals are only comparable
between backends over the same set of files, so they are computed over the files on which every
listed backend succeeded; the files dropped are counted separately.

  --per-file   also print one row per file with the net CPU time of each backend
  --latex      print the per-backend summary as a LaTeX tabular
"""

import argparse
import csv
import statistics
from collections import defaultdict
from pathlib import Path

BACKENDS = ["decide-fin", "decide", "decide-split", "native-decide", "native-decide-split"]


def cpu(r):
    return float(r["user_s"]) + float(r["sys_s"])


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("csv", nargs="?", default=str(Path(__file__).resolve().parent / "results" / "results.csv"))
    ap.add_argument("--per-file", action="store_true")
    ap.add_argument("--latex", action="store_true")
    args = ap.parse_args()

    rows = list(csv.DictReader(open(args.csv)))
    stub = [r for r in rows if r["backend"] == "import-only"]
    base_wall = statistics.median(float(r["wall_s"]) for r in stub) if stub else 0.0
    base_cpu = statistics.median(cpu(r) for r in stub) if stub else 0.0
    print(f"import-only baseline (median of {len(stub)}): wall {base_wall:.2f}s, cpu {base_cpu:.2f}s\n")

    by_file = defaultdict(dict)
    for r in rows:
        if r["backend"] != "import-only":
            by_file[r["file"]][r["backend"]] = r
    backends = [b for b in BACKENDS if any(b in d for d in by_file.values())]

    # Status counts per backend over all files.
    print(f"{'backend':19} {'ok':>6} {'fail':>6} {'timeout':>8}")
    for b in backends:
        st = [d[b]["status"] for d in by_file.values() if b in d]
        print(f"{b:19} {st.count('ok'):6} {st.count('fail'):6} {st.count('timeout'):8}")
    common = {f: d for f, d in by_file.items()
              if all(b in d and d[b]["status"] == "ok" for b in backends)}
    print(f"\nfiles on which every backend succeeded: {len(common)} of {len(by_file)}\n")

    def table(files, label):
        print(f"== {label} ({len(files)} files) ==")
        print(f"{'backend':19} {'wall (min)':>11} {'cpu (min)':>10} {'net cpu (min)':>14} "
              f"{'median net (s)':>15} {'max net (s)':>12} {'kernel (min)':>13} {'compile (min)':>14}")
        out = {}
        for b in backends:
            rs = [files[f][b] for f in files]
            net = [cpu(r) - base_cpu for r in rs]
            wall = sum(float(r["wall_s"]) for r in rs)
            kern = sum(float(r.get("prof_type_checking_s") or 0) for r in rs)
            comp = sum(float(r.get("prof_compilation_s") or 0) for r in rs)
            out[b] = (wall, sum(cpu(r) for r in rs), sum(net))
            print(f"{b:19} {wall/60:11.2f} {sum(cpu(r) for r in rs)/60:10.2f} {sum(net)/60:14.2f} "
                  f"{statistics.median(net) if net else 0:15.2f} {max(net) if net else 0:12.2f} "
                  f"{kern/60:13.2f} {comp/60:14.2f}")
        print()
        return out

    totals = table(common, "all families")
    for fam in sorted({d[backends[0]]["family"] for d in common.values()}):
        table({f: d for f, d in common.items() if d[backends[0]]["family"] == fam}, fam)

    if args.per_file:
        print(f"{'file':60} {'n':>3} " + " ".join(f"{b:>14}" for b in backends))
        for f, d in sorted(by_file.items()):
            n = next(iter(d.values()))["magma_size"]
            cells = []
            for b in backends:
                r = d.get(b)
                cells.append("-" if r is None else
                             f"{cpu(r) - base_cpu:.2f}" if r["status"] == "ok" else r["status"])
            print(f"{f[len('equational_theories/Generated/'):]:60} {n:>3} " +
                  " ".join(f"{c:>14}" for c in cells))
        print()

    if args.latex:
        ref = totals.get("decide-fin", (0, 0, 0))[2] or 1
        print("\\begin{tabular}{lrrr}")
        print("Tactic & CPU-minutes & net of imports & relative \\\\ \\hline")
        for b in backends:
            _, c, n = totals[b]
            print(f"\\texttt{{{b}}} & {c/60:.1f} & {n/60:.1f} & {n/ref:.2f}$\\times$ \\\\")
        print("\\end{tabular}")


if __name__ == "__main__":
    main()

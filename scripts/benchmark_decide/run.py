#!/usr/bin/env python3
"""Benchmark the `decideFin!` call sites under different decision procedures.

Every generated counterexample file (`equational_theories/Generated/**/*.lean` containing
`decideFin!`) is elaborated with a standalone `lean` invocation, once per backend, with the
backend chosen by the `decideFin.backend` option (see `equational_theories/DecideBang.lean`):

  decide-fin           the project's tactic: hand-built decidability instances, kernel evaluation
  decide               `decide` on the whole goal
  decide-split         `decide` on each conjunct of the goal
  native-decide        `native_decide` on the whole goal
  native-decide-split  `native_decide` on each conjunct of the goal

Files are processed one at a time (single-threaded `lean --threads=1`, nothing in parallel) and
no `.olean` is written, so the project's build artifacts are never modified and no other module
is rebuilt: the imports are built once up front and only loaded afterwards. To measure that
fixed import cost, a stub file with the same imports and no content is also timed
(backend `import-only`).

Results are appended to a CSV, one row per (file, backend); rows already present are skipped, so
an interrupted run can be resumed by re-running the same command.

See README.md in this directory.
"""

import argparse
import csv
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
GENERATED = ROOT / "equational_theories" / "Generated"

BACKENDS = ["decide-fin", "decide", "decide-split", "native-decide", "native-decide-split"]
STUB_IMPORTS = [
    "Mathlib.Data.Finite.Prod",
    "equational_theories.Equations.All",
    "equational_theories.FactsSyntax",
    "equational_theories.MemoFinOp",
    "equational_theories.DecideBang",
]
# Lean's resource limits are lifted so that only the per-file timeout stops a run: with the
# defaults, `decide` and `native_decide` on a whole `Facts` goal (up to ~650 conjuncts) fail on
# `synthInstance.maxSize` (typeclass synthesis of the `Decidable` instance), and `decide` on
# `maxRecDepth`.
LEAN_ARGS = ["--threads=1", "--tstack=262144", "-DmaxHeartbeats=0", "-DmaxRecDepth=100000",
             "-DsynthInstance.maxSize=100000", "-DsynthInstance.maxHeartbeats=0", "-Dprofiler=true"]

FIELDS = ["file", "family", "magma_size", "backend", "rep", "status", "exit_code",
          "wall_s", "user_s", "sys_s", "max_rss_kb", "error"]
# Profiler categories recorded as columns, in seconds (all others are summed into prof_other_s).
# "blocked (unaccounted)" is time spent waiting on asynchronous tasks; it overlaps the others.
PROF_COLS = ["import", "elaboration", "tactic execution", "typeclass inference",
             "type checking", "interpretation", "compilation", "blocked"]
FIELDS += ["prof_" + c.replace(" ", "_") + "_s" for c in PROF_COLS] + ["prof_other_s"]

ERROR_RE = re.compile(r"^\S+:\d+:\d+: error: (.*)$")
NATIVE_AXIOM_RE = re.compile(r"declaration uses a prohibited axiom: .*\._native\.native_decide\.ax")
PROF_RE = re.compile(r"^\t(.+?) ([0-9.e+-]+)(ns|us|ms|s)$")
UNIT = {"ns": 1e-9, "us": 1e-6, "ms": 1e-3, "s": 1.0}


def target_files():
    files = sorted(p for p in GENERATED.rglob("*.lean") if "decideFin!" in p.read_text())
    return [p.relative_to(ROOT).as_posix() for p in files]


def family(f):
    parts = Path(f).relative_to("equational_theories/Generated").parts
    return parts[0]


def magma_size(f):
    m = re.search(r"Magma \(Fin (\d+)\)", (ROOT / f).read_text())
    return m.group(1) if m else ""


def parse_profile(text):
    prof, in_block = {}, False
    for line in text.splitlines():
        if line.startswith("cumulative profiling times:"):
            in_block = True
            continue
        if in_block:
            m = PROF_RE.match(line)
            if not m:
                in_block = False
                continue
            prof[m.group(1)] = float(m.group(2)) * UNIT[m.group(3)]
    out, other = {}, 0.0
    for name, secs in prof.items():
        key = next((c for c in PROF_COLS if name == c or name.startswith(c + " (")), None)
        if key is None:
            other += secs
        else:
            k = "prof_" + key.replace(" ", "_") + "_s"
            out[k] = out.get(k, 0.0) + secs
    out["prof_other_s"] = other
    return {k: f"{v:.4f}" for k, v in out.items()}


def run_one(lean_env, f, backend, timeout, cpu, logpath):
    with tempfile.NamedTemporaryFile("r", suffix=".time") as tf:
        cmd = ["/usr/bin/time", "-f", "%e %U %S %M", "-o", tf.name,
               "timeout", "-s", "KILL", str(timeout), "lean", *LEAN_ARGS]
        if backend != "import-only":
            cmd.append(f"-Dweak.decideFin.backend={backend}")
        cmd.append(f)
        if cpu is not None:
            cmd = ["taskset", "-c", str(cpu)] + cmd
        p = subprocess.run(cmd, cwd=ROOT, env=lean_env, capture_output=True, text=True)
        timing = tf.read().strip().splitlines()
    out = p.stdout + p.stderr
    logpath.parent.mkdir(parents=True, exist_ok=True)
    logpath.write_text(" ".join(cmd) + "\n\n" + out)

    # `/usr/bin/time` reports "Command exited with non-zero status N" before the numbers.
    wall, user, sys_, rss = timing[-1].split()
    rc = p.returncode
    errors = [m.group(1) for line in out.splitlines() if (m := ERROR_RE.match(line))]
    if rc in (124, 137) or (rc != 0 and not errors and float(wall) >= timeout):
        status = "timeout"
    elif rc == 0:
        status = "ok"
    elif backend.startswith("native-decide") and errors and all(NATIVE_AXIOM_RE.search(e) for e in errors):
        # native evaluation succeeded; the project's @[equational_result] attribute then (correctly)
        # rejects the auxiliary axiom it introduced. That check runs after the proof is checked.
        status = "ok"
    else:
        status = "fail"
    row = {"exit_code": rc, "status": status, "wall_s": wall, "user_s": user, "sys_s": sys_,
           "max_rss_kb": rss, "error": (errors[0][:200] if errors and status == "fail" else "")}
    row.update(parse_profile(out))
    return row


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--backends", default=",".join(BACKENDS),
                    help="comma-separated subset of: " + ", ".join(BACKENDS))
    ap.add_argument("--files", nargs="*", help="files to benchmark (default: all generated files)")
    ap.add_argument("--out", default=str(HERE / "results" / "results.csv"))
    ap.add_argument("--timeout", type=int, default=300, help="per-file timeout in seconds")
    ap.add_argument("--cpu", type=int, help="pin lean to this CPU core with taskset")
    ap.add_argument("--stub-reps", type=int, default=5, help="runs of the import-only stub")
    ap.add_argument("--no-build", action="store_true", help="skip building the imports")
    args = ap.parse_args()

    backends = args.backends.split(",")
    for b in backends:
        if b not in BACKENDS:
            sys.exit(f"unknown backend {b}")
    files = args.files or target_files()
    out = Path(args.out).resolve()
    logdir = out.parent / "logs"
    out.parent.mkdir(parents=True, exist_ok=True)

    if not args.no_build:
        print("building imports ...", flush=True)
        subprocess.run(["lake", "build", *STUB_IMPORTS], cwd=ROOT, check=True)
    lean_path = subprocess.run(["lake", "env", "printenv", "LEAN_PATH"], cwd=ROOT, check=True,
                               capture_output=True, text=True).stdout.strip()
    lean_env = dict(os.environ, LEAN_PATH=lean_path)

    stub = out.parent / "ImportOnly.lean"
    stub.write_text("".join(f"import {m}\n" for m in STUB_IMPORTS))
    stub_rel = os.path.relpath(stub, ROOT)

    done = set()
    if out.exists():
        with out.open() as fh:
            done = {(r["file"], r["backend"], r["rep"]) for r in csv.DictReader(fh)}
    new = not out.exists()
    fh = out.open("a", newline="")
    w = csv.DictWriter(fh, fieldnames=FIELDS)
    if new:
        w.writeheader()

    def record(f, backend, rep):
        if (f, backend, str(rep)) in done:
            return
        logpath = logdir / backend / (Path(f).with_suffix("").as_posix().replace("/", "__") + f".{rep}.log")
        row = run_one(lean_env, f, backend, args.timeout, args.cpu, logpath)
        row.update(file=f, backend=backend, rep=rep,
                   family=family(f) if f != stub_rel else "stub",
                   magma_size=magma_size(f) if f != stub_rel else "")
        w.writerow(row)
        fh.flush()
        print(f"{backend:14} {row['status']:8} {float(row['wall_s']):8.2f}s  {f}", flush=True)

    # Warm the page cache (the first load of Mathlib is much slower); not recorded.
    run_one(lean_env, stub_rel, "import-only", args.timeout, args.cpu, logdir / "warmup.log")
    for rep in range(args.stub_reps):
        record(stub_rel, "import-only", rep)
    # File-major order, so that slow drift of the machine affects all backends equally.
    for f in files:
        for b in backends:
            record(f, b, 0)
    fh.close()


if __name__ == "__main__":
    main()

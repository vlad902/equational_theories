# Benchmark: `decideFin!` vs `decide` and `native_decide`

This measures how long the finite counterexamples in `equational_theories/Generated/` (every
`*.lean` file there that contains `decideFin!`: the `All4x4Tables`, `FinitePoly` and `FinSearch`
families) take to check with each of these procedures:

| backend               | procedure                                                       |
|-----------------------|-----------------------------------------------------------------|
| `decide-fin`          | the project's `decideFin!`: hand-built decidability instances, evaluated by the kernel |
| `decide`              | `decide` on the whole goal                                      |
| `decide-split`        | `decide` on each conjunct of the goal separately                |
| `native-decide`       | `native_decide` on the whole goal                               |
| `native-decide-split` | `native_decide` on each conjunct of the goal separately         |

Each goal is a `Facts G [...] [...]` statement, a conjunction of up to ~650 laws and negated laws.
`decideFin!` builds one proof per conjunct, so the stock tactics are measured both on the whole
goal and split into conjuncts.

The files themselves are not edited. `decideFin!` reads the option `decideFin.backend`
(`equational_theories/DecideBang.lean`; default `decide-fin`, so normal builds are unaffected),
and the benchmark sets it on the command line with `lean -Dweak.decideFin.backend=<backend>`.

## Method

* The imports of the generated files are built once (`lake build`). Each file is then elaborated
  with a standalone `lean` process and no `-o`: nothing is written to `.lake`, no other module
  is rebuilt, and the generated files are leaves (only aggregate modules import them), so a
  file's time is its own.
* Everything runs sequentially, with `lean --threads=1`. Use `--cpu N` to pin to one core.
* Each run has a 5-minute timeout (`--timeout`), and Lean's resource limits are lifted so that
  the timeout is the only cutoff: `maxHeartbeats=0`, `maxRecDepth=100000`,
  `synthInstance.maxSize=100000`, `synthInstance.maxHeartbeats=0`. With the defaults, `decide` and
  `native_decide` on the whole goal fail for the larger goals: typeclass synthesis of the
  `Decidable` instance exceeds `synthInstance.maxSize`, and `decide` exceeds `maxRecDepth`.
  `decideFin!` needs none of this.
* The headline metric is CPU time (user + sys) rather than wall time, which is sensitive to I/O
  stalls when loading imports.
* Every file loads the same five imports, which takes about a second and dominates for small
  magmas. A stub with just those imports (`results/ImportOnly.lean`) is timed `--stub-reps`
  times, and `summarize.py` reports totals net of its median. Lean's profiler
  (`-Dprofiler=true`) is also on, and its cumulative times (import, elaboration, tactic
  execution, typeclass inference, type checking, compilation, ...) are recorded per run.
* The page cache is warmed with one untimed run first. Files are processed in file-major order
  (all backends for one file, then the next file), so drift in the machine's speed affects all
  backends equally.
* `native_decide` introduces an auxiliary axiom, which the project's `@[equational_result]`
  attribute rejects (it permits only `propext`, `Classical.choice` and `Quot.sound`). That check
  runs after the proof has been evaluated and kernel-checked, so a `native-decide` or
  `native-decide-split` run whose only errors are that rejection is counted as a success.

## Running

```sh
python3 scripts/benchmark_decide/run.py --cpu 2           # all files, all backends
python3 scripts/benchmark_decide/summarize.py             # totals per backend and family
python3 scripts/benchmark_decide/summarize.py --per-file --latex
```

Results go to `scripts/benchmark_decide/results/results.csv`; raw `lean` output for every run is
in `results/logs/`. Re-running the same command resumes an interrupted run. To try a few files
first: `run.py --out /some/dir/results.csv --files <file> ...`.

Record the commit, `lean-toolchain`, CPU model and the exact command alongside any reported
numbers.

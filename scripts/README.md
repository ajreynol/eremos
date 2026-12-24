# Auditing Eremos

Both commands work from any directory. They leave the solver and its soundness
proofs unchanged. The [Lean audit](../verification/EremosAudit.lean) remains
part of `bash scripts/run-ci.sh proofs`.

## Lean source inventory

```sh
scripts/loc-summary.sh
scripts/loc-summary.sh --files
scripts/loc-summary.sh --json --files
```

The report needs Python 3.8 or later and runs without a build. It shows lines of
code, theorem and lemma commands, `partial def` commands and `#guard` tests.
The counts describe the source. Lean can generate further declarations.

* The trusted group follows [What is trusted](../README.md#what-is-trusted).
  The CLI and model printer appear separately under solver code.
* Each nonblank, noncomment Lean line counts once toward the repository total.
  Standalone theorems and lemmas in solver files count as proofs. Proofs inside
  definitions stay with those definitions. The production total excludes tests
  and audit tools.
* The script skips `.git`, `.lake` and `scratch`. It reports unclassified files
  as errors. Assign new solver modules a role in [loc-summary.py](loc-summary.py).
* If the verification project has fetched Logos, the report separately counts
  the Logos modules imported transitively by `Cpc.SmtModel`, including that
  module. Use `--logos DIR` to measure a particular Logos checkout.

## Cover search and certificates

```sh
scripts/audit-cover.sh <<'EOF'
(declare-fun f (Int) Int)
(assert (forall ((x Int)) (>= (f x) 0)))
(check-sat)
(check-sat-assuming ((< (f 7) 0)))
EOF

scripts/audit-cover.sh --trace --steps 1000000 problem.smt2
```

The first query has a model in which `f` is always zero. The report separates
the search for that model from the certificate proving the quantified assertion.
The second query contradicts the instance at `7`. With `--trace`, look up the
term indices of `Axiom.instance` in the node list for that trace.

The script builds `Eremos.Script` with Lake and runs one Cover search per query
with term generation enabled. It skips Repair and the preliminary search without
added terms. The default work limit is Cover's first round budget. Results and
step counts can therefore differ from a normal solver run.

* `work` counts search effort. `steps` counts the recorded deductions, learned
  covers and axioms. Instances are a subset of axioms, and witnesses a subset of
  instances.
* For `unsat`, the script replays the refutation with `Cover.check`. For `sat`,
  it evaluates the model with `Problem.holds` or checks the model certificate
  with `Certificate.check`. The model search trace itself is diagnostic.
* `--trace` prints the nodes, steps and any candidate model for inspection.
  The output is a debugging aid and has no stable proof interchange format.
* Exit status 0 means all queries were checked. Status 3 means at least one
  query returned `unknown`. Bad arguments, invalid input, no queries and
  rejected evidence are errors.

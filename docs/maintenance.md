# Maintaining Eremos

Start with the [README](../README.md) for what Eremos is, then the
[plan](plan.md) for the current milestone. Ideas that nobody has committed to
are in the [brainstorm](brainstorm.md).

## Rules

These keep an answer meaning what the README says it means. **Everything they do
not mention is free to change**, including the architecture.

1. **Do not redefine or weaken the semantics.** Logos is a pinned dependency.
   State soundness on its `smt_satisfiability`.
2. **Do not weaken the audit** to make a build pass. If one of its checks is
   wrong, change that check on its own, and say why.
3. **Ask a person before changing what the answers mean.** That covers the Logos
   revision, the statements of the theorems about `sat` and `unsat`, and the code
   that turns input into Logos terms.
4. **Use Logos's semantics and the lemmas about it that do not import CPC.** An
   engine may use part of CPC if it has a reason to. That is a design decision,
   so record it in the [plan](plan.md) and change the audit with it.
5. **Report failures.** An idea that did not work is a result. Record it with its
   measurements, so that nobody repeats it blindly.

## Adding an engine

1. Write the algorithm under `Eremos/`. It may use mutable state, `partial`
   functions and any search strategy. Only what decides the answer needs a proof,
   and that part must be a total function.
2. Add tests under `test/EremosTests/`, and import them in
   `test/EremosTests.lean`. Include inputs the engine must *not* answer.
3. Prove it sound under `verification/EremosProofs/`, and import the proof in
   `verification/EremosProofs.lean`. The audit covers only what is imported
   there.
   A proof that unfolds Logos's evaluator should import `Cpc.Proofs.ModelEval`,
   which prepares the evaluator's equations once. Otherwise each file that
   unfolds it takes about 15 seconds longer to build.

[`Eremos/TruthTable.lean`](../Eremos/TruthTable.lean) and
[its proof](../verification/EremosProofs/TruthTable.lean) are the smallest
example.

## Checks

`bash scripts/run-ci.sh` runs what CI runs, and accepts the names of the groups
to run. `lake -d verification build EremosProofs.TruthTable` checks one proof.

Both Lake projects pin Logos, and the pins must agree. To move them, change `rev`
in `lakefile.toml` and `verification/lakefile.toml`, then run `lake update Cpc`
and `lake -d verification update LogosVerification`.

## Writing

Follow the shared
[repository conventions](https://github.com/ajreynol/kanon/blob/main/docs/policy.md#main-repository-conventions):
index every document in the README, write in the present tense, name no machine
and no AI product, and keep working files in `scratch/` or `*.local.md`. The
documents stay current rather than recording their own history, which is in Git.

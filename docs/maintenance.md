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

1. Write the algorithm under `Eremos/` as an `Engine`. It may use mutable state,
   `partial` functions and any search strategy. Only what decides an `unsat`
   answer needs a proof, and that part must be a total function.
2. Add it to `engines` in [`Eremos/Solve.lean`](../Eremos/Solve.lean).
3. Prove `Engine.Sound` for it under `verification/EremosProofs/`, and use the
   proof in `engines_sound` in
   [`Correct.lean`](../verification/EremosProofs/Correct.lean).
   [`Problem.lean`](../verification/EremosProofs/Problem.lean) there has the facts
   to start from, such as the value of a node in terms of its children's. No proof
   about an engine needs Logos.
4. Add tests under `test/EremosTests/`, and import them in
   `test/EremosTests.lean`. Include inputs the engine must *not* answer.

[`Eremos/Cells.lean`](../Eremos/Cells.lean) and
[its proof](../verification/EremosProofs/Cells.lean) are the example. Its
heuristics, such as `chooseSplit`, are arguments of the proven search, so they can
change without touching the proof.

## Adding an operator or a sort

Prefer to express an operator through existing ones in
[`Reader.applyOperator`](../Eremos/Reader.lean), because every engine must handle
each constructor of `Node`. A new constructor needs a case in `Node.children`,
`sort` and `value`, in `Node.toSmt`, in `Reader.problem`, and in the proof of
`eval_term` in [`Bridge.lean`](../verification/EremosProofs/Bridge.lean).

A proof that unfolds Logos's evaluator should import `Cpc.Proofs.ModelEval`,
which prepares the evaluator's equations once. Otherwise each file that unfolds it
takes about 15 seconds longer to build.

## Checks

`bash scripts/run-ci.sh` runs what CI runs, and accepts the names of the groups
to run. `lake -d verification build EremosProofs.Cells` checks one proof.

The audit covers every module that `Eremos.lean` and
`verification/EremosProofs.lean` import, so list new files there.

To move the Logos pin, change `rev` in `verification/lakefile.toml` and run
`lake -d verification update LogosVerification`.

### Testing the reader

No theorem covers the reader or the command loop. After changing them, compare
Eremos with another solver on random scripts:

```sh
scripts/compare.py --reference cvc5 --reference-option=--tlimit-per=2000 --count 2000
```

CI does not run this, because it needs the other solver. **When the reader accepts
something new, add it to the generator in that script**, and check that the
comparison fails when the new code is wrong.

## Writing

Follow the shared
[repository conventions](https://github.com/ajreynol/kanon/blob/main/docs/policy.md#main-repository-conventions):
index every document in the README, write in the present tense, name no machine
and no AI product, and keep working files in `scratch/` or `*.local.md`. The
documents stay current rather than recording their own history, which is in Git.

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
   `partial` functions and any search strategy. Only what decides an answer
   `unsat` or `sat` needs a proof, and that part must be a total function. A model that is only
   a `candidate` needs none, because the solver evaluates the problem in it.
   Its steps must count all of its work, because engines share time by steps. Choose
   `first`, its steps in the first round, so that they take well under a second, unless it is
   the most likely one to solve the problem.
   If it can do nothing for some problems, say so in `handles`.
   After each part of its work, `tell` what came out (`Traced`), with numbers under the names that other engines
   use. Work out what the event says before, so that the time counts for that part. An event for each conflict
   is too many: a few hundred in a second are enough. Describe new ones in [output.md](output.md).
2. Add it to `engines` in [`Eremos/Solve.lean`](../Eremos/Solve.lean). The option
   `--engine NAME` runs it alone.
3. Prove `Engine.Sound` for it under `verification/EremosProofs/`, and use the
   proof in `engines_sound` in
   [`Correct.lean`](../verification/EremosProofs/Correct.lean).
   Start from the facts about values in
   [`Semantics.lean`](../verification/EremosProofs/Semantics.lean) there.
4. Add tests under `test/EremosTests/`, and import them in
   `test/EremosTests.lean`. Include inputs the engine must *not* answer.

[`Eremos/Cover`](../Eremos/Cover) and
[its proof](../verification/EremosProofs/Cover/Check.lean) are the example. The search
is not proven, so it can change freely. Only the checker has a proof.
[`Eremos/Repair.lean`](../Eremos/Repair.lean) is an engine that only looks for models. An
operator that it does not know still works there, but gets no useful moves until
`Graph.moves` has a case for it.
[`Eremos/Circuit`](../Eremos/Circuit) builds something from the problem and refutes that. What
[`Wires.lean`](../Eremos/Circuit/Wires.lean), [`Steps.lean`](../Eremos/Circuit/Steps.lean) and
[`Clauses.lean`](../Eremos/Circuit/Clauses.lean) say is proven, and the rest of it is search.

An engine that cannot do a problem with any number of steps claims `hopeless`, and gets no more turns.

## Adding an operator or a sort

Do not assume a fixed list of sorts, operators or arities anywhere else. Prefer to
express an operator through existing ones in
[`Reader.applyOperator`](../Eremos/Reader.lean) if that loses nothing. Otherwise:

1. **[`Problem.lean`](../Eremos/Problem.lean) or [`Sort.lean`](../Eremos/Sort.lean):** add a
   constructor to `Op` or `Srt`, with its case in `Op.sort` and `Op.eval`. `Op.eval` returns `none`
   where the value depends on more than a `Model` says. A value that Logos leaves to its model is
   that of a `Symbol`. A sort whose values can be computed also gets a constructor of
   [`Val`](../Eremos/Model.lean).
2. **[`Meaning.lean`](../verification/EremosProofs/Meaning.lean):** say what it means
   in Logos. This is trusted.
3. **[`Semantics.lean`](../verification/EremosProofs/Semantics.lean) and
   [`Bridge.lean`](../verification/EremosProofs/Bridge.lean):** add a case to `Op.Spec`
   and to the proofs that Logos and `Op.eval` agree with it. For a sort, say what its values are in
   [`Model.lean`](../verification/EremosProofs/Model.lean).
4. **[`Reader.lean`](../Eremos/Reader.lean):** read it, and add it to
   `scripts/compare.py`. [`Printer.lean`](../Eremos/Printer.lean) prints sorts and values.

That is enough for a correct solver, which answers `unknown` when the new operator
matters. If terms of the sort need values when the search ends in a cell, add them to
[`Cover/Model.lean`](../Eremos/Cover/Model.lean). To reason about the operator, add a rule
to [`Rules.lean`](../Eremos/Rules.lean) and its case to [`implied_sound`](../verification/EremosProofs/Rules.lean). A sort that
intervals do not describe also needs a constructor of [`Dom`](../Eremos/Dom.lean).
If the operator relates numbers linearly, add it to `Node.linear` or `inequality` in
[`Linear.lean`](../Eremos/Linear.lean), or to `Node.sum` if it does so modulo `2 ^ w`. For real
numbers, add it to `Node.quotient` in [`LinearReal.lean`](../Eremos/LinearReal.lean), or to
`Node.fraction` in [`Products.lean`](../Eremos/Products.lean) if it is a polynomial.
An inequality that depends on bounds must name them in its `Source`, as `bound` and `corner` do,
so that it also holds in every smaller cell.
Congruence holds for every operator without a binder, by `Op.eval_congr` in
[`Equality.lean`](../verification/EremosProofs/Equality.lean), which has a case for each.
The search uses it for the operators in `Op.isFunction`. If an operator makes other terms
equal, as a constructor does with its arguments, add a kind of `Link` in
[`Equality.lean`](../Eremos/Equality.lean). If it says that they are not, as `distinct` does, add
a kind of `Goal` there.
If reasoning about it needs terms that the
problem may not have, add them in `Graph.addTerms` in
[`Cover/Graph.lean`](../Eremos/Cover/Graph.lean), and a cover that relates them in
[`Cover/Axioms.lean`](../Eremos/Cover/Axioms.lean).

A sort whose values are not all canonical in Logos needs `Op.canonical` in
[`Quantifier.lean`](../verification/EremosProofs/Quantifier.lean) to cover the operators
with a result of that sort, because a variable ranges over canonical values only.

An operator that binds a variable needs a case in `Op.binds` and in `eval_binder_congr` in
[`Quantifier.lean`](../verification/EremosProofs/Quantifier.lean). A node with a free
variable has no value of its own, so the search must leave it alone (`Graph.isOpen`).

A rule for bit-vectors goes in [`WordRules.lean`](../Eremos/WordRules.lean). The domain
of a term of width `w` marks bit `w` as zero, which is how the search knows the width. So
a rule must not report a zero bit above the width: use `Dom.narrow`. A rule must also be
monotone: smaller domains for the arguments must not give a larger result, because
explanations repeat the rule with larger ones.

If an operator on words is a sum with literal factors, give it a case in `Node.sum` in
[`Linear.lean`](../Eremos/Linear.lean), which every engine uses, and one in `Flat.addNode` in
[`Rows.lean`](../Eremos/Circuit/Rows.lean), so that circuits need fewer gates for it. If products of words
distribute over it, add it to `Context.multiplyOut` in [`Steps.lean`](../Eremos/Circuit/Steps.lean) and to
`polynomialsOf` in `Rows.lean` too, always to both, or the planner's reasons are rejected.

The engine for circuits needs a case of `circuit` in [`Wires.lean`](../Eremos/Circuit/Wires.lean) for
an operator on words, its proof in `circuit_reads` in
[its counterpart](../verification/EremosProofs/Circuit/Wires.lean), and the operator in `handles` in
[`Engine.lean`](../Eremos/Circuit/Engine.lean). Without them it leaves these problems to the others.
What holds for equal arguments, or needs a reason, is not a circuit. It is a `Step` or a `Fact`, which
says why it holds, so that the checker can see it. For an operator on numbers, the fact `cell` can use any
reason that covers have, and `law` any axiom. What is left is to tell
[`Numbers.lean`](../Eremos/Circuit/Numbers.lean) which bounds it gives, and `Planner.visitNumber` which
terms its axioms need. If the axioms would say too much at once, as for a product, let the search ask for
facts when a solution violates them, as [`Products.lean`](../Eremos/Circuit/Products.lean) does.

If an operator does something simple to each bit, also say what its bit at a position is, for
positions that are terms: a case of `bitOf` in [`Cover/Graph.lean`](../Eremos/Cover/Graph.lean)
adds the nodes, and one of `bitCovers` in [`Cover/Axioms.lean`](../Eremos/Cover/Axioms.lean) has the
cover, which [`Cover/Position.lean`](../verification/EremosProofs/Cover/Position.lean) proves. Proofs need
the same case in `$position_bit` in [`Positions.eo`](../proofs/eo/programs/Positions.eo), or a rule of its own.

For an operator on strings, add a case to `Meaning` in
[`Cover/TextAxioms.lean`](../Eremos/Cover/TextAxioms.lean) that says what the result is in terms of
lengths, parts and first occurrences, and prove it in
[its counterpart](../verification/EremosProofs/Cover/TextAxioms.lean). `define` in
[`Cover/Graph.lean`](../Eremos/Cover/Graph.lean) adds the terms that it needs. If that takes more
terms without an end, `expand` adds them one step at a time, when the search asks for it. Proofs need a rule in
[`Strings.eo`](../proofs/eo/rules/Strings.eo) for each clause, and a case of `explainMeaning` in
[`ExplainText`](../Eremos/Cover/ExplainText.lean) that uses it.

Quantifiers hold in a model if a search for a counterexample is refuted, so that search needs to know
all that the model says. If a value of a new sort or operator can be in a model, then add an axiom
to `Known.covers` in [`Cover/Axioms.lean`](../Eremos/Cover/Axioms.lean), with its proof in
[`Cover/Given.lean`](../verification/EremosProofs/Cover/Given.lean). Without one, the
answer is `unknown` where it matters. Such an axiom is only for models that agree with the one that
is given, so its proof uses `Agree`.

A proof that unfolds Logos's evaluator should import `Cpc.Proofs.ModelEval`,
which prepares the evaluator's equations once. Otherwise each file that unfolds it
takes about 15 seconds longer to build.

## Checks

`bash scripts/run-ci.sh` runs what CI runs, and accepts the names of the groups
to run. `lake -d verification build EremosProofs.Rules` checks one proof.

The audit covers every module that `Eremos.lean` and
`verification/EremosProofs.lean` import, so list new files there.

To move the Logos pin, change `rev` in `verification/lakefile.toml` and run
`lake -d verification update LogosVerification`.

### Changing the calculus

A new rule in [`proofs/eo/rules/`](../proofs/eo/README.md#the-rules) needs four things:

1. **A note that says why it is sound** in Logos's semantics, in the comment above it (`sound:`). If this needs a
   condition, the rule has to check it. The checker of the engine having a proof is no reason, since the rule can
   say more than what the checker does.
2. Steps in [`test/proofs/rules.txt`](../test/proofs/rules.txt) that it accepts, and ones that it rejects. Take one
   for each condition of the rule.
3. The code in [`Explain`](../Eremos/Cover/Explain.lean) that prints it, or in the one for
   [strings](../Eremos/Cover/ExplainText.lean) or [circuits](../Eremos/Circuit/Explain.lean). This must not
   guess. If it cannot tell whether the rule accepts a step, it fails, and the step becomes `todo`.
4. A check of the proofs of many random scripts, where no step may be wrong:

```sh
bash scripts/get-ethos.sh
scripts/check-proofs.py
scripts/check-proofs.py --random 200 --seed 1000
```

**A change of a circuit** in [`Wires`](../Eremos/Circuit/Wires.lean), or of Lean's library, needs the same one in
[`Circuits.eo`](../proofs/eo/programs/Circuits.eo). Until then, Ethos rejects the proofs that use it.

A new operator of the reader needs a case in `$read` in [`Reading.eo`](../proofs/eo/programs/Reading.eo) and in
[`ProofPrinter`](../Eremos/ProofPrinter.lean).

### Testing the reader

No theorem covers the reader or the command loop. After changing them, compare
Eremos with another solver on random scripts:

```sh
scripts/compare.py --reference cvc5 --reference-option=--tlimit-per=2000 \
  --reference-option=--safe-mode=safe --count 2000
```

Add `--engine NAME` to test one engine, since the others can hide what it does. It needs more steps
than the default if it is the one for circuits, such as `--steps 3000000`.

CI does not run this, because it needs the other solver. **When the reader accepts
something new, add it to the generator in that script**, and check that the
comparison fails when the new code is wrong.

### Testing the search

`unknown` with "the refutation was rejected", "a refutation was rejected" or "the certificate was rejected"
is a bug in the search or in a rule that is not monotone, and "the model it found is wrong" from the engine
for circuits means that its clauses say less than the problem. These are not wrong answers, but
`scripts/compare.py` counts them.

When the search asks for instances, no deduction may be left in its cell, and the facts of the
cell without quantifiers should have a model. A mistake there costs no wrong answer, only
strength, so no test fails. The [plan](plan.md#milestone-4-verification-conditions) says which
ones there were.

To measure a change, compare two builds on SMT-LIB files:

```sh
scripts/benchmark.py DIR --solver OLD --solver NEW
```

To run all of SMT-LIB that is in scope, or a sample of it, use patterns for the logics. Logos has
no floating point:

```sh
scripts/benchmark.py DIR --logic '*' --without '*FP*' \
  --count 40 --timeout 5 --reasons 20 --output scratch/results.jsonl
```

Start the same command again to continue a run that was stopped, or with `--report` to see the results so
far. `--all --count 0` runs every file, which are about 370,000. An answer that contradicts the status in a
file is listed at the end.

Compare with cvc5 in its safe mode, with `--safe-mode=safe` as the last option. It rejects some
options, also ones that its portfolio uses, so a script for the portfolio has to try again without
them.

With `--solver FILE` twice, both run on each file under the same load, and the end of the report
says what each solves alone and where they disagree. A solver gets only the name of the file, so
write a script for one that needs options, and start the solver in it with `exec`. When a solver
is stopped, so is everything that it started.

A machine that does something else at the same time makes the results worthless, and nothing in
them shows it. Look at the load now and then, which should be close to the number of `--jobs`.

Compare with a build that runs at the same time, and not with results from another day. The same
build can take half as long again, and then loses files that are close to the time limit.

For small differences, run both builds on each file in turn and compare CPU time. If one runs after
the other, a busy or hot machine can differ by more than the change does.

Lean updates an array in place only if nothing else refers to it, and otherwise copies all of it.
That includes a structure that still has the array, and a choice such as `if b then a else a.push x`
inside an update of that structure. Choose first, and then update. In a loop that adds nodes, a
`let g ← get` that is used later copies the whole graph each time. Read the part that is needed.

A copy can also stay. If a function has read the state and then calls something that goes on for a
long time, the compiled code can keep the old state until that returns, and time alone does not show
it. So measure memory too (`/usr/bin/time -f %M`), on problems that run into the time limit. Shared
arrays are copied by `lean_copy_expand_array_nonlinear`, and a debugger that stops there shows who
does it. `Cover.choose` returns what to do next, instead of doing it, for this reason.

Lean's `Nat.gcd` is slow for small numbers, and each operation on `Rat` uses it. The functions of
[`Rational`](../Eremos/Rational.lean) are equal to Lean's and up to 10 times faster.

Use `--held-out` before recording a result in the [plan](plan.md), and do not tune on
those files.

## Writing

Follow the shared
[repository conventions](https://github.com/ajreynol/kanon/blob/main/docs/policy.md#main-repository-conventions):
index every document in the README, write in the present tense, name no machine
and no AI product, and keep working files in `scratch/` or `*.local.md`. The
documents stay current rather than recording their own history, which is in Git.

# Eremos

Eremos is a new SMT solver, written in Lean, that is meant to prove its own
answers. When it says `sat` or `unsat`, a theorem checked by Lean should say
that the answer is correct under the semantics of SMT-LIB defined by
[Logos](https://github.com/cvc5/logos).

That semantics is the only thing fixed. Eremos is not a port of an existing
solver, and its proofs need not follow an existing proof calculus. AI agents are
encouraged to devise their own algorithms, preferably ones that other solvers do
not use.

**Status: the foundation is in place, and there is no solver yet.** Nothing here
reads SMT-LIB files. The one procedure decides small Boolean formulas by truth
table, and exists to show that an algorithm can be proven sound directly against
Logos's semantics:

```lean
theorem Eremos.TruthTable.refute_sound (h : refute t = true) : smt_satisfiability t false
```

In words, a formula that `refute` accepts is false in every model. The
[plan](docs/plan.md) describes what comes next.

## Scope

Eremos aims first at Booleans, uninterpreted functions, integers, reals,
bit-vectors, arrays, datatypes and quantifiers. **Strings, sequences and regular
expressions are out of scope to start.** On input outside its scope, Eremos will
answer `unknown`.

## Build

You need [elan](https://github.com/leanprover/elan), which installs the Lean
version that [`lean-toolchain`](lean-toolchain) names.

```sh
lake build                       # the solver and its tests
bash scripts/cache-mathlib.sh    # once: download Mathlib for the proofs
lake -d verification build       # the soundness proofs and their audit
```

`bash scripts/run-ci.sh` runs the checks that CI runs.

## What is trusted

A theorem here is as good as:

- **Lean's kernel**, which checks the proofs. They use only Lean's three standard
  axioms.
- **Logos's semantics**, which says what the theorems mean. It differs from the
  SMT-LIB standard in a few
  [documented places](https://github.com/cvc5/logos/blob/main/docs/smt-lib-conformance.md).
- **Lean's compiler**, when the compiled program runs instead of the kernel.

[An audit](verification/EremosAudit.lean) fails the build if a proof uses
another axiom, imports CPC (the proof calculus that Logos checks), or is about
code that the compiler would replace.

## Where things are

| Path | What it holds |
| --- | --- |
| [`Eremos/`](Eremos) | the solver, which builds without Mathlib |
| [`verification/`](verification) | the soundness proofs and their audit, a separate Lake project that uses Mathlib |
| [`test/`](test) | tests that run while they compile |
| [`scripts/`](scripts) | the Mathlib download and the CI checks |

| Document | What it is for |
| --- | --- |
| [`docs/plan.md`](docs/plan.md) | the design, the milestones and the decisions behind them |
| [`docs/brainstorm.md`](docs/brainstorm.md) | ideas for engines that nobody has committed to |
| [`docs/maintenance.md`](docs/maintenance.md) | the rules for changing this repository, and how to add an engine |
| [`logos-cpc-free-lemmas.md`](logos-cpc-free-lemmas.md) | a change to Logos that Eremos is waiting for, with the patch |

## The name

*Eremos* (ἔρημος) is Greek for solitary, and for the desert: the place someone
goes to work things out alone. The solver starts away from the established ones,
and its answers are meant to stand without a second tool to vouch for them.

## How this repository is maintained

**AI agents write the code, the proofs and the documentation, and a person
directs the work.** That direction covers goals, scope and design decisions. It
does not include checking each algorithm or proof by hand. Lean checks the
proofs. Nothing checks the claims in the documentation about other projects, or
that an algorithm is a good one.

Eremos is not a member of the **Eunoia ecosystem**, though it may join later. It
follows that ecosystem's
[repository conventions](https://github.com/ajreynol/kanon/blob/main/docs/policy.md#main-repository-conventions)
and sets its own goals.

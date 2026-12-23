# Eremos: plan

Eremos is a new SMT solver whose `sat` and `unsat` answers are meant to be
theorems in the semantics of [Logos](https://github.com/cvc5/logos). That
semantics is the only fixed point. Algorithms, architecture and proof methods are
open, and work that differs from existing solvers is preferred.

**Current milestone: [2, the covering experiment](#milestones).** The solver works
end to end for Booleans and integers.

- [Decisions](#decisions)
- [The contract](#the-contract)
- [Architecture](#architecture-independent-engines)
- [Milestones](#milestones)
- [Measuring success](#measuring-success)
- [Known hazards](#known-hazards)
- [Open decisions](#open-decisions)

## Decisions

### Write everything in Lean 4

The solver, the checkers and the proofs are in Lean, on the toolchain Logos uses.

- **The specification is already Lean.** `smt_satisfiability` in Logos's
  `Cpc/SmtModel.lean` and the Logos files it imports come to about 3,000 lines,
  plus Mathlib's reals and finite sets. In any other language, the specification
  must be restated or bridged, and that bridge must be trusted or proven.
- **It leaves algorithms free.** Agents can invent a method, state why it is
  sound, and prove it against the semantics. There is no fixed proof calculus to
  fit into.
- **It is fast enough to start.** [Telos](https://github.com/ajreynol/telos), a
  verified solver in Lean, solved 188,926 of 239,821 SMT-LIB inputs, against
  194,233 for the closest cvc5 configuration (97%). Within one second the gap is
  wider: 155,217 against 176,406 (88%). These figures are from Telos's report of
  2026-12-22 and were not rerun here.
- **Search code need not be proven.** Only what turns its result into an answer
  needs a proof.

| Alternative | Why not |
| --- | --- |
| Rust with Verus | The semantics would have to be restated, and the proofs would rest on another SMT solver. |
| Rust with Aeneas | Proofs do land in Lean, but the code must stay in a translatable subset, which constrains the algorithms. |
| Isabelle, Rocq, Dafny, F* | The semantics would have to be ported and kept in sync. |
| C++ or Rust search with a Lean checker | Viable later for a hot loop. Starting there means two languages before any profile shows a need. |

**What would change this.** If profiling shows that a search kernel is limited by
Lean itself, that kernel may move to another language as an untrusted producer of
evidence. The checkers and theorems stay in Lean.

### Leave out strings to start

Strings, sequences and regular expressions are one theory in Logos, where a
string is a sequence of characters. Eremos implements none of it to start, and
answers `unknown` on input that uses it.

### Use Logos's semantics and its CPC-free lemmas

Eremos may use Logos's lemmas about its semantics when they do not import CPC,
the proof calculus that Logos checks. It may also use parts of CPC, but is
expected to diverge from it, and uses none today.
[The audit](../verification/EremosAudit.lean) enforces this.

**What is available.** At the pinned revision, 18 Logos modules are CPC-free:
the semantics, and lemmas about evaluation, typing, default values and real
arithmetic. That is enough for the current solver.

**What would help later.** Two results do not mention CPC but import it: that
evaluating any well-typed term gives a value of its type, and that a well-formed
model exists. Eremos proves the cases it needs itself: values have the right sort
because `Problem` has its own sorts, and
[a model exists](../verification/EremosProofs/Model.lean) for any values of the
Boolean and integer constants. A [small change to Logos](../logos-cpc-free-lemmas.md)
would make both available in general, which matters more as sorts are added.

### Follow the Eunoia ecosystem's conventions, not its goals

Eremos follows the
[repository conventions](https://github.com/ajreynol/kanon/blob/main/docs/policy.md#main-repository-conventions)
so that joining later stays easy. It is not a member, and sets its own goals.

## The contract

```lean
theorem solve_unsat (h : solve p limits = .unsat) : smt_satisfiability p.toSmt false
theorem solve_sat   (h : solve p limits = .sat m) : smt_satisfiability p.toSmt true
```

Both are [proven](../verification/EremosProofs/Correct.lean). `unknown` is always
allowed. `p` is a `Problem`, an array of nodes that refer to earlier ones, and
`toSmt` is its trusted meaning, so `toSmt` must stay small and readable. The
reader is outside the theorems, so it is tested against another solver.

**One bridge serves every engine.** `Problem` has a semantics of its own, a
Boolean function `holds` of the values of the constants. The
[bridge](../verification/EremosProofs/Bridge.lean) proves once that a problem is
satisfiable in Logos exactly when `holds` is true for some values. Proofs about
engines use `holds` and need nothing from Logos.

The [maintenance guide](maintenance.md#rules) has the rules that protect this
contract.

## Architecture: independent engines

The solver is a [list of engines](../Eremos/Solve.lean), with no privileged core.
Each takes a problem and answers it or gives up:

```lean
structure Engine where
  name : String
  run : Problem → Limits → Result

def Engine.Sound (e : Engine) : Prop :=
  ∀ p limits, p.wellFormed → e.run p limits = .unsat → ∀ ρ, p.holds ρ = false
```

- **An engine owes a proof of its `unsat` answers only.** The solver evaluates the
  problem under any model an engine returns, and does not believe one that fails.
- **How an engine meets `Sound` is up to it.** It can prove its algorithm, or
  search without proof and check the evidence that the search returns.
- **Adding an engine needs no change to a shared calculus**, which is the main
  structural difference from Telos.

`Sound` is stated and proven in `verification/`, so the solver compiles without
Mathlib.

### First hypothesis: refutation by covering

Split the space of models into finitely many cells, and show by abstract
evaluation that the formula is false on each cell. The
[first engine](../Eremos/Cells.lean) does this with an interval for each term.
Congruence classes, bit patterns, automata and algebraic cells could fit the same
theorem.

This could give one soundness argument for many theories, and combine theories by
intersecting cells rather than exchanging equalities. **The main risk** is that
covers become too large without learned relational facts. The first engine already
shows it: it cannot refute `x < y ∧ y < x` for unbounded `x` and `y`. Milestone 2
tests how far this goes before anything else depends on it.

The [brainstorm](brainstorm.md) has ideas for other engines.

## Milestones

Each has a result that would change the plan.

| | Build | Done when | Reconsider if |
| --- | --- | --- | --- |
| **0. Foundation** (done) | two Lake projects, the Logos pin, the audit, one proven procedure | the proofs build from a clean checkout | the build is too slow for agents to iterate |
| **1. Thin end-to-end solver** (done) | reader, shared terms with `toSmt`, both theorems, Boolean and `Int` constants | the binary answers `sat`, `unsat` and `unknown` on SMT-LIB files, with both theorems proven | relating shared terms to Logos's tree terms dominates the work |
| **2. Covering experiment** | covers for Booleans, linear integers and bit-vectors | results on a fixed benchmark sample, including failures | covers blow up on problems that are easy for clause learning |
| **3. Competing engines** | at least two unrelated engines, developed independently | each solves something the others do not | engines only rediscover clause learning with theories |
| **4. Combination and breadth** | sharing facts between engines, then arrays, datatypes and quantifiers | mixed-theory benchmarks solved with both theorems intact | sharing needs a fixed calculus after all |

**The baseline for milestone 2** is the first engine as it stands. On 90 random
files from each logic of the 2026 SMT-LIB release, with 2.5 seconds for each file,
it decides 35 in QF_LIA, 10 in QF_NIA and 13 in QF_IDL. No answer contradicts the
status recorded in the file. The sample was not used for tuning.

## Measuring success

- **Correctness:** the theorems, plus differential testing for the reader.
- **Orthogonality:** problems solved that cvc5, Z3 and Telos do not solve within
  the same limits. This matters more early on than total solved.
- **Coverage:** total solved, and the reason for each `unknown`.

Fix the benchmark sample before tuning, and keep a held-out set that agents do
not see.

## Known hazards

- **`unsat` means exactly `false` in every model.** An ill-typed term can be
  neither satisfiable nor unsatisfiable, so the solver checks sorts
  (`Problem.wellFormed`) before it answers.
- **Division by zero varies by model.** Do not assume a fixed value.
- **Arrays are constant except at finitely many indices,** which is visible with
  quantifiers. Logos lists this and other differences in its
  [SMT-LIB conformance page](https://github.com/cvc5/logos/blob/main/docs/smt-lib-conformance.md).
- **`SmtTerm` is a tree.** Expanding `let` can grow it exponentially, so neither
  the solver nor its checkers should build it at run time.
- **Compiled code can differ from the definition a theorem is about.**
  `@[implemented_by]` and `@[extern]` cause this, so the audit rejects them.

## Open decisions

- **The licence.** None is set. Logos and Telos use BSD 3-clause.

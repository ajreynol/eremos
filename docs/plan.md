# Eremos: plan

Eremos is a new SMT solver whose `sat` and `unsat` answers are meant to be
theorems in the semantics of [Logos](https://github.com/cvc5/logos). That
semantics is the only fixed point. Algorithms, architecture and proof methods are
open, and work that differs from existing solvers is preferred.

**Current milestone: [1, a thin end-to-end solver](#milestones).** The
foundation is built.

- [Decisions](#decisions)
- [The contract](#the-contract)
- [Architecture](#architecture-engines-that-return-evidence)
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
arithmetic.

**What is missing is two results that milestone 1 needs:** that evaluating a
well-typed term gives a value of its type, and that a well-formed model exists.
Neither proof mentions CPC. They import it through one line in Logos's
`Cpc/Proofs/TypePreservation/Common.lean`. Moving one lemma and changing that
import would make 25 more modules available, 43 in all, or about 32,500 lines.
In a test at the pinned revision, all 25 built that way in about a minute. The
rest of Logos was not rebuilt.

### Follow the Eunoia ecosystem's conventions, not its goals

Eremos follows the
[repository conventions](https://github.com/ajreynol/kanon/blob/main/docs/policy.md#main-repository-conventions)
so that joining later stays easy. It is not a member, and sets its own goals.

## The contract

```lean
theorem solve_unsat : solve p = .unsat → smt_satisfiability p.toSmt false
theorem solve_sat   : solve p = .sat   → smt_satisfiability p.toSmt true
```

`unknown` is always allowed. `p` is Eremos's own shared-term representation, and
`toSmt` is its trusted meaning, so `toSmt` must stay small and readable. The
reader is outside the theorems, so it is tested against an independent one.

The [maintenance guide](maintenance.md#rules) has the rules that protect this
contract.

## Architecture: engines that return evidence

The solver is a set of engines, with no privileged core. An engine is any search
paired with a form of evidence. For refutations:

```lean
structure Refuter where
  Evidence : Type
  search   : Problem → Budget → Option Evidence   -- untrusted
  check    : Problem → Evidence → Bool            -- total

def Refuter.Sound (r : Refuter) : Prop :=
  ∀ p e, r.check p e = true → smt_satisfiability p.toSmt false
```

`Sound` is stated and proven in `verification/`, so that the solver compiles
without Mathlib. A second interface covers models, and a third covers
transformations that preserve satisfiability. An engine whose algorithm is proven
outright can use trivial evidence. **Adding an engine needs no change to a shared
calculus**, which is the main structural difference from Telos.

### First hypothesis: refutation by covering

Split the space of models into finitely many cells, and show by abstract
evaluation that the formula is false on each cell. The
[truth-table procedure](../Eremos/TruthTable.lean) is the simplest case, with
Boolean assignments as cells. Intervals, congruence classes, bit patterns,
automata and algebraic cells could fit the same theorem.

This could give one soundness argument for many theories, and combine theories by
intersecting cells rather than exchanging equalities. **The main risk** is that
covers become too large without learned relational facts. Milestone 2 tests that
before anything else depends on it.

The [brainstorm](brainstorm.md) has ideas for other engines.

## Milestones

Each has a result that would change the plan.

| | Build | Done when | Reconsider if |
| --- | --- | --- | --- |
| **0. Foundation** (done) | two Lake projects, the Logos pin, the audit, one proven procedure | the proofs build from a clean checkout | the build is too slow for agents to iterate |
| **1. Thin end-to-end solver** | reader, shared terms with `toSmt`, both theorems, Boolean and `Int` constants | the binary answers `sat`, `unsat` and `unknown` on SMT-LIB files, with both theorems proven | relating shared terms to Logos's tree terms dominates the work |
| **2. Covering experiment** | covers for Booleans, linear integers and bit-vectors | results on a fixed benchmark sample, including failures | covers blow up on problems that are easy for clause learning |
| **3. Competing engines** | at least two unrelated engines, developed independently | each solves something the others do not | engines only rediscover clause learning with theories |
| **4. Combination and breadth** | sharing facts between engines, then arrays, datatypes and quantifiers | mixed-theory benchmarks solved with both theorems intact | sharing needs a fixed calculus after all |

## Measuring success

- **Correctness:** the theorems, plus differential testing for the reader.
- **Orthogonality:** problems solved that cvc5, Z3 and Telos do not solve within
  the same limits. This matters more early on than total solved.
- **Coverage:** total solved, and the reason for each `unknown`.

Fix the benchmark sample before tuning, and keep a held-out set that agents do
not see.

## Known hazards

- **`unsat` means exactly `false` in every model.** An ill-typed term can be
  neither satisfiable nor unsatisfiable, so the solver must establish typing.
- **Division by zero varies by model.** Do not assume a fixed value.
- **Arrays are constant except at finitely many indices,** which is visible with
  quantifiers. Logos lists this and other differences in its
  [SMT-LIB conformance page](https://github.com/cvc5/logos/blob/main/docs/smt-lib-conformance.md).
- **`SmtTerm` is a tree.** Expanding `let` can grow it exponentially, so neither
  the solver nor its checkers should build it at run time.
- **Compiled code can differ from the definition a theorem is about.**
  `@[implemented_by]` and `@[extern]` cause this, so the audit rejects them.

## Open decisions

1. **The Logos import change** [described above](#use-logoss-semantics-and-its-cpc-free-lemmas).
   Without it, milestone 1 proves those two results again for the types it covers.
2. **The licence.** None is set. Logos and Telos use BSD 3-clause.

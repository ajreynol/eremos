# Eremos: plan

Eremos is a new SMT solver whose `sat` and `unsat` answers are meant to be
theorems in the semantics of [Logos](https://github.com/cvc5/logos). That
semantics is the only fixed point. Algorithms, architecture and proof methods are
open, and work that differs from existing solvers is preferred.

**Current milestone: [5, combination and breadth](#milestones).** The solver works end to
end for Booleans, integers, real numbers, bit-vectors, arrays, finite sets, strings, functions, quantifiers
and datatypes, with three unrelated engines.

- [Decisions](#decisions)
- [The contract](#the-contract)
- [Architecture](#architecture-independent-engines)
- [Milestones](#milestones)
- [Measuring success](#measuring-success)
- [Known hazards](#known-hazards)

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

### A regular expression is a part of an operator

Strings and regular expressions are sorts in Logos. In Eremos a string is a value like all others,
but [an expression](../Eremos/Regex.lean) belongs to the [operator](../Eremos/TextOp.lean) that uses
it, such as "is matched by `r`". So no term stands for one, no model has to choose one, and the
search can work with the languages of expressions directly. This excludes a script in which an
expression is unknown, or made from a string that is. A constant that an assertion says is equal to
an expression is no exception, since it is that expression from the start.

Sequences of other sorts would be a new sort, and strings could stay as they are.

### Use Logos's semantics and its CPC-free lemmas

Eremos may use Logos's lemmas about its semantics when they do not import CPC,
the proof calculus that Logos checks. It may also use parts of CPC, but is
expected to diverge from it, and uses none today.
[The audit](../verification/EremosAudit.lean) enforces this.

**What is available.** At the pinned revision, 43 Logos modules are CPC-free: the semantics, and
lemmas about evaluation, typing, default values and real arithmetic. Two general results are among them:
`Smtm.type_preservation`, that evaluating any well-typed term gives a value of its type, and
`Smtm.model_wf_nonvacuous`, that a well-formed model exists.

**Eremos uses neither of the two so far.** Values have the right sort because `Problem` has its own sorts,
and [a model exists](../verification/EremosProofs/Interpretation.lean) in which each symbol is any function
that has values of the right sort, which says more than that some model exists. The general results may save
work when sorts are added.

### A member of the Eunoia ecosystem

Members follow a [shared policy](https://github.com/ajreynol/kanon/blob/main/docs/policy.md) about how a
repository is laid out and documented, and the job `anoieu / policy` checks it. Each member sets its own goals.
What joins Eremos to the others is Logos's semantics, and [Skepe](#milestone-7-proof-output), its proof calculus
in Eunoia.

## The contract

```lean
theorem solve_unsat (h : solve p limits = .unsat) : smt_satisfiability p.toSmt false
theorem solve_sat   (h : solve p limits = .sat m) : smt_satisfiability p.toSmt true
```

Both are [proven](../verification/EremosProofs/Correct.lean). `unknown` is always
allowed. `p` is a `Problem`, an array of nodes that refer to earlier ones, and
`toSmt` is its trusted meaning, so `toSmt` must stay small and readable. The
reader is outside the theorems, so it is tested against another solver.

**Engines reason about Logos's own values.** A model of Logos gives each node a
value, and [`Op.Spec`](../verification/EremosProofs/Semantics.lean) says once what
each operator does to values. A proof about an engine starts from there, and does not
unfold Logos's evaluator.

**A model that Eremos finds is a different thing.** It assigns values that a program
can compute with, and some sorts have others: most real numbers have no finite
description. So "no computable value works" does not mean `unsat`, and
[the bridge](../verification/EremosProofs/Bridge.lean) uses such models for `sat`
only. A [model](../Eremos/Model.lean) has a table for each symbol: finitely many arguments with
their values, and one value for all others. Division by `0` and selectors of another
constructor have tables too, under the names that Logos has for them. A declared sort has as many
values as the model says, or one for each real number.

The [maintenance guide](maintenance.md#rules) has the rules that protect this
contract.

## Architecture: independent engines

The solver is a [list of engines](../Eremos/Solve.lean), with no privileged core.
Each takes a problem and answers it or gives up:

```lean
structure Engine where
  name : String
  first : Problem → Nat     -- its steps in the first round
  most : Nat                -- after how many steps it is not worth going on
  handles : Problem → Bool  -- whether there is any use in running it
  run : Problem → Limits → Traced Claim

structure Engine.Sound (e : Engine) : Prop where
  unsat : ∀ p limits, p.wellFormed → (e.run p limits).result = .unsat → ∀ M, model_wf M → ¬ p.True M
  sat : ∀ p limits m, p.wellFormed → (e.run p limits).result = .sat m → ∃ M, model_wf M ∧ p.True M
```

- **An engine can suggest a model without a proof.** The solver evaluates the problem in
  it, and does not believe one that fails. Only quantifiers cannot be evaluated, so an
  engine that says that they hold owes a proof.
- **How an engine meets `Sound` is up to it.** It can prove its algorithm, or
  search without proof and check the evidence that the search returns.
- **Adding an engine needs no change to a shared calculus**, which is the main
  structural difference from Telos.
- **An engine tells what it does.** A [`Traced`](../Eremos/Traced.lean) claim stops now and then to tell an event,
  from which the program makes [a trace and statistics](output.md). Printing with `dbg_trace` was the
  alternative, but that has no times, and no sums if the program is stopped. Engines in `IO` would have
  made the theorems harder to state.

`Sound` is stated and proven in `verification/`, so the solver compiles without
Mathlib.

Engines run in rounds. In the first, each gets a share of steps that takes it well under a second on most
files. Only circuits get several seconds if there are numbers, because they are the most likely to solve
such a problem. In each later round an engine starts again with eight times as many. Steps count work and
not time, so an answer does not depend on the machine. They have to be about equally long for that, so a cover's
visit to an operator on bit-vectors counts as 16 of them. If only one engine [handles](../Eremos/Engine.lean) a
problem, it gets all steps at once: starting again took about half of the time on large files with
quantifiers. An engine also says after how many steps it is not worth going on, and the last one that is
left gets the rest.

Before the engines start, a problem is [prepared](../Eremos/Rewrite.lean): sums that say what number a
bit-vector stands for become that operator, and nodes that no assertion needs become `true`. A theorem says
that the assertions still mean the same, so this helps every engine and is not trusted.

### Theories are added, not built in

The theories in [scope](../README.md#scope) have to fit without changing what is there.
Datatypes did. These choices keep room for the next ones:

- **A node is an operator with a list of arguments**, of any length. Its sort, value
  and meaning are functions of the operator alone, so nothing else lists operators.
- **A sort describes itself completely**, as in Logos. [The sort of a datatype](../Eremos/Sort.lean)
  contains its declaration and a proof that Logos accepts it, and no table has to be passed
  around.
- **Evaluation can decline.** Nothing computes the value of a quantifier, so a model that is only
  suggested does not count if an assertion needs one.
- **Engines treat what they do not know as opaque.** A term of a new sort has the
  domain `any`, and an operator without a rule implies nothing. Both are sound, so an
  engine keeps working while support for a theory grows.

The [maintenance guide](maintenance.md#adding-an-operator-or-a-sort) has the steps.

### First hypothesis: refutation by covering

Split the space of models into finitely many cells, and show that the formula is
false on each. The [covering engine](../Eremos/Cover) does this:

- **A cell gives each term a domain**, which describes the values it may have. For
  Booleans and integers that is an interval. For a bit-vector it is an interval and the
  [bits that are known](../Eremos/Bits.lean). For a datatype it is a set of constructors, and
  for a real number an [interval](../Eremos/Span.lean) with rational ends that may be excluded.
- **Rules shrink cells.** A [rule](../Eremos/Rules.lean) says what an operator implies
  about the domains of its arguments and its result.
- **A refuted cell teaches a cover**: a list of facts of which one must hold in every
  model. It rules out many other cells too.
- **Explanations need no code from the theory.** To find out which facts a deduction
  needed, the search repeats the rule with fewer and weaker facts. So a rule and its
  proof are all that a new operator costs.
- **Bit-vectors are not translated to Booleans.** A [rule](../Eremos/WordRules.lean)
  for an addition works on the whole word at once, and a cover can still speak of a
  single bit.
- **Sums of inequalities relate terms.** A domain is about one term, so domains alone
  cannot refute `x < y ∧ y < x`. A cell also implies
  [linear inequalities](../Eremos/Linear.lean), and a weighted sum of them can be a
  contradiction. A simplex finds the weights. If all these sums are differences of two variables,
  [potentials](../Eremos/Cover/Differences.lean) find them faster: a contradiction is then a cycle.
- **Booleans have a [core](../Eremos/Cover/Core.lean) of their own.** Their domains are bytes, their
  operators and covers are numbers, and it goes on until nothing follows for Booleans. Only then do the
  rules look at other terms. What the checker sees is the same.
- **Products of terms give inequalities that depend on the cell.** If a cell has `x ≥ k`
  and `y ≥ m`, then `(x - k) * (y - m) ≥ 0`, which is linear in `x`, `y` and `x * y`. The
  search adds those that the solution of the simplex violates. If there are none, it
  splits the argument with the fewest values.
- **Any two inequalities can be multiplied,** if the problem has the products of terms that
  this needs. So `a ≤ b` and `0 ≤ c` give `a * c ≤ b * c`, and a quotient is unique.
- **Integer terms are compared as [polynomials](../Eremos/Polynomial.lean).** An axiom says
  that terms with the same polynomial are equal, so `(x + 1) * y` and `y * x + y` are.
- **Bit-vectors are numbers, so they use the same inequalities.** A sum of words is a sum
  of integers modulo `2 ^ w`, and an axiom says so.
- **New terms can be added.** The search may need a term that the problem does not
  have, such as `a ≤ b` for `a = b`. It adds the node, and an
  [axiom](../Eremos/Cover/Axioms.lean) that says how it relates to the others.
- **A quantifier is refuted by covers too.** An [instance](../Eremos/Quantifier.lean) is a
  cover: the quantifier is false, or its body is true for a term. The search finds the
  terms, and the checker follows the substitution node by node.
- **The search is not proven.** It returns its covers with hints, and a small
  [checker](../Eremos/Cover/Check.lean) replays them. Only the checker has a proof, and
  the simplex needs none.

This could give one soundness argument for many theories, and combine theories by
intersecting cells rather than exchanging equalities. **The main risk** is that
covers become too large, because each theory needs its own way to relate terms.

### Second engine: repairing an assignment

The [repair engine](../Eremos/Repair.lean) looks only for models. It gives every constant
a value, and changes one at a time until all assertions hold. Local search is not new.
What differs here is that it works on the graph of terms and not on clauses:

- **Every Boolean term has a distance** to having the other value, computed from those of
  its arguments. So a formula needs no normal form, and nested cases are no obstacle.
- **Moves come from wishes.** A false assertion wishes to be true, and each operator turns
  a wish for its result into wishes for its arguments, until they reach constants.
- **Comparisons in the way get more weight** when no move helps, and the search starts
  again from other values when it makes no progress.

It never answers `unsat`, so its proof takes a few lines. It declines problems without
integers, because covers find all models of bit-vectors that it finds.

### Third engine: circuits and clauses

The [circuit engine](../Eremos/Circuit/Engine.lean) handles problems with Booleans, bit-vectors, terms
of declared sorts, arrays and functions of these, and linear arithmetic, also with functions of numbers.
It turns them into a circuit of `and` gates, that into clauses, and searches for a model of these by clause
learning. This is what most solvers do, and here it is the exception to the preference for new ideas:
covers reason about words as numbers and say little about problems that mix their bits, and they learn too
slowly if a problem has more cases than arithmetic.

- **The circuits are not trusted, and neither is the order in which they are built.** Lean's library
  has circuits for the operators with proofs, for its tactic `bv_decide`.
  [`Wires`](../verification/EremosProofs/Circuit/Wires.lean) proves that these read the values that
  Logos gives the terms, and [`Steps`](../verification/EremosProofs/Circuit/Steps.lean) that this is so
  for any list of steps that a search may choose.
- **Sums and products of words are made small first.** An adder needs about nine gates for each bit, so a
  word is [flattened](../Eremos/Circuit/Rows.lean) into a sum of terms with factors, and built again with as
  few adders as possible: `65599 * x` is `x * 2 ^ 16 + x * 2 ^ 6 - x`, and terms that cancel are gone. The
  checker expands both sums and compares them. A product of two words that repeat their sign in most
  bits has few bits too, so it is the product of their absolute values, and gets its sign afterwards.
- **Words that are the same polynomial share their wires.** Sums, products and shifts are multiplied out
  modulo `2 ^ w`, where a shift by `b` is a product with `2 ^ b`, so `(s * t) << t` is `s * (t << t)`. Clause
  learning is hopeless at such equations. The checker multiplies out too.
- **The search writes down each clause that it learns,** with the clauses that it follows from. The
  checker is the one of `bv_decide`, which is also proven. Only the steps that the refutation needs
  are given to it.
- **A term that the circuit does not know is an input.** So the circuit says less than the problem,
  and nothing wrong. A model of the clauses is only suggested, like one of the repair engine.
- **Writes become choices, and the rest of an array waits.** A read of a written array is one of two
  terms, or only one if the indices are always equal or never. Reads of other arrays and applications of
  functions are inputs. That equal arguments give equal values, and that different arrays have different
  elements, are [facts](../Eremos/Circuit/Clauses.lean) that the search adds when its model
  [violates them](../Eremos/Circuit/Refine.lean). A refutation says which facts it uses, and the checker
  makes their clauses itself.
- **A term of a declared sort has no wires, only the equations about it are inputs.** What the true ones
  imply is [closed under congruence](../Eremos/Circuit/Classes.lean), and where a false equation should be
  true, facts say why. If assertions restrict terms to [a few constants](../Eremos/Circuit/Ranges.lean),
  the search gets facts before it starts, which say what each application is for all values of its
  arguments.
- **Where explanations meet, there is a new equation.** The search remembers which terms are next to each
  other in explanations. A term with three neighbors is where different ones meet, and the part of an
  explanation between two such terms gets an equation of its own, which others can use.
- **A comparison of numbers is an input too, and covers check what the true ones imply.** The search keeps
  the [simplex and the differences](../Eremos/Circuit/Numbers.lean) of the covers in step with its choices.
  Comparisons that contradict each other become a clause, whose fact gives the reasons that a cover would
  have for an empty cell. So the checker for covers accepts it, and the only new proof about arithmetic is
  that of a rule for sums that are too long to be expanded. An integer whose value is a fraction gets a
  comparison that splits there.
- **An integer that is chosen from literals has wires too.** It is a word in two's complement, wide enough for
  all its values, and so are its multiples and what differs from it by a literal. Then comparisons of such
  integers are circuits, and no facts about numbers are needed. If other terms are among the choices, a
  comparison is pushed into them as long as few comparisons without a literal come out: `ite(c, 3, x) ≤ 5`
  is `ite(c, true, x ≤ 5)`.
- **A product of integers has any value at first,** and [facts](../Eremos/Circuit/Products.lean) say
  where that is wrong. If a factor has the value `v` in the solution, then the product is at least, or at
  most, `v` times the other one on this side of `v`. That is enough if the factor has few values. If it has
  not, an inequality that holds is multiplied by a factor with a known sign as well. The search looks for
  small values first. If the comparisons in a solution contradict each other for all values, a
  [sum of products](#sums-of-products-in-circuits) of them says so.

The [brainstorm](brainstorm.md) has ideas for other engines.

## Milestones

Each has a result that would change the plan.

| | Build | Done when | Reconsider if |
| --- | --- | --- | --- |
| **0. Foundation** (done) | two Lake projects, the Logos pin, the audit, one proven procedure | the proofs build from a clean checkout | the build is too slow for agents to iterate |
| **1. Thin end-to-end solver** (done) | reader, shared terms with `toSmt`, both theorems, Boolean and `Int` constants | the binary answers `sat`, `unsat` and `unknown` on SMT-LIB files, with both theorems proven | relating shared terms to Logos's tree terms dominates the work |
| **2. Covering experiment** (done) | covers for Booleans, linear integers and bit-vectors | results on a fixed benchmark sample, including failures | covers blow up on problems that are easy for clause learning |
| **3. Competing engines** (done) | at least two unrelated engines, developed independently | each solves something the others do not | engines only rediscover clause learning with theories |
| **4. Verification conditions** | functions, quantifiers, datatypes and division (done), then speed | problems that a program verifier writes are refuted, with the theorem intact | finding instances needs more than triggers |
| **5. Combination and breadth** (current) | real numbers, arrays and finite sets (done), and sharing facts between engines | mixed-theory benchmarks solved with both theorems intact | sharing needs a fixed calculus after all |

### Milestone 2: what covers can do

These are files solved from the 2026 SMT-LIB release by
[`scripts/benchmark.py`](../scripts/benchmark.py), with 2.5 seconds for each. No answer
contradicts the status recorded in a file. A repeated run can differ by a few files.

| Engine | QF_LIA | QF_NIA | QF_IDL | Held out: LIA, NIA, IDL |
| --- | --- | --- | --- | --- |
| Splits cells and learns nothing | 25 of 70 | 6 of 70 | 14 of 70 | 18, 7, 6 of 50 |
| Learns covers | 28 | 8 | 14 | 19, 9, 6 |
| Learns covers and adds inequalities | 45 | 8 | 18 | 28, 9, 10 |
| Adds terms only if a short search without them fails | 43 | 8 | 22 | 29, 9, 11 |
| Adds inequalities about products | | 30 | | |

For bit-vectors, the first 200 files of the sample of QF_BV show what each part gives:

| Engine | QF_BV |
| --- | --- |
| Rules for intervals and known bits | 148 of 200 |
| Adds sums modulo `2 ^ w` and inequalities | 172 |

That is 63 of the first 70 files, and 46 of 50 that were held out.

What was learned on the way:

- **Splitting on added terms too early loses models.** Splitting on `a ≤ b` for every
  `a ≠ b` lost half of the nonlinear files. The search now does so only when a
  candidate model makes `a` and `b` equal.
- **Splitting at the simplex's values is bad for products.** They lie at the corners
  of the solution space. Splitting towards `0` finds more models.
- **The checker finds bugs in the search.** Three mistakes in the search and the
  simplex showed up as rejected refutations, and none as a wrong answer.

- **Added terms can cost more than the search.** In files of several megabytes that need
  no arithmetic, they made the solver seven times slower. A short search without them
  comes first.
- **How the search splits a bit-vector matters less than expected.** Splitting on the bit
  that makes a candidate model fail solves as many files as splitting on values.

- **An unbounded argument of a product must not be split for ever.** The search first split
  `x` at 275, then at 276, and so on. It now takes the argument with the fewest values,
  or else the one closer to `0`, and doubles the distance each time. With this, covers
  refute 11 of the 70 files of QF_NIA, and 4 without it.

The time spent in explanations and cover visits is still worth reducing.

### Milestone 3: engines that differ

Files solved by each engine alone and by both in rounds, with 2.5 seconds for each:

| | Covers | Repair | Only covers | Only repair | Rounds | Held out |
| --- | --- | --- | --- | --- | --- | --- |
| QF_LIA | 42 of 70 | 34 | 13 | 5 | 47 | 32 of 50 |
| QF_NIA | 30 | 24 | 13 | 7 | 35 | 26 |
| QF_IDL | 18 | 7 | 14 | 3 | 19 | 12 |
| QF_BV | 61 | declines | | | 61 | 46 |

So each engine solves files that the other does not, which is what this milestone asks
for. What was learned on the way:

- **Constants matter little, and restarts matter more.** Seven settings of the search each
  solved 18 to 23 of 92 hard files, but 31 together. Starting again after 1,000 moves
  without progress solved 29 with one setting.
- **Work that is not counted breaks the rounds.** Looking for moves can follow too many
  paths through shared terms, which made a share of 0.4 seconds take 10.

**Compared with cvc5** on the same 70 files, by those that only one of them solves. Both
have 2.5 seconds, and cvc5 has its default options:

| | Both | Only Eremos | Only cvc5 | Neither |
| --- | --- | --- | --- | --- |
| QF_LIA | 44 | 3 | 2 | 21 |
| QF_NIA | 24 | 11 | 5 | 30 |
| QF_IDL | 18 | 1 | 6 | 45 |
| QF_BV | 55 | 6 | 2 | 7 |

The sample is small and the limit is short, so this shows where Eremos is worth pursuing,
and not that it is the better solver. The six files of QF_BV are all from
one family, Sage2.

Comparing polynomials does not solve more files of the sample, whose products are mostly of
single terms. It helps on small random problems with nested products: of 900, covers fail to
refute 20 that cvc5 refutes, and 32 without it.

Of the 35 files of QF_NIA that the rounds solve, 9 are `unsat`. An engine that proves more than covers do is
the one for circuits.

**Circuits prove more about bit-vectors.** These are the 390 files of QF_BV in a sample of
development files, with 8 seconds for each:

| | Solved |
| --- | --- |
| Covers | 322 |
| Circuits | 333 |
| Rounds | 344 |

Of the 233 held-out files with 20 seconds for each, the rounds solve 213, covers 202 and cvc5 205,
measured one after the other on a machine with other work. On another day covers solved 206 and cvc5
211, so the lead over cvc5 is small. No answers contradict each other.

What was learned on the way:

- **The order in which a conflict changes the choice of variables decides everything on some families.**
  With scores that decay, none of the settings of decay, phases and first order that were tried refutes
  `ext_con_036_001_0064` in 100,000 conflicts. With a queue in which the variables of a conflict move to
  the end, also those that nearly made it into the learned clause, it takes 1,200. The search changes
  between both, because each is better on some problems.
- **One pass of eliminating variables is better than three.** More passes with more clauses allowed take
  three times as long, and the search does not get faster. Clauses that define a gate must be
  recognized, since only their resolvents with others are needed.
- **How much is eliminated matters little.** On 190 development files that are not solved within 1.5 seconds,
  a quarter, a 16th and a 64th of the steps for this solve 89, 91 and 93 in 15 seconds, and 95 if a
  variable with more than 30 pairs of clauses always stays, as it does now. That is close to noise. But
  removing a clause from a long list took 70 % of the time in one family, so lists may be out of date now.
- **Copies hide in functional code.** A step that builds a gate had the old circuit in its hands, so the
  time was quadratic: 4.9 seconds instead of 0.2 for 360,000 gates.
- **A shift by a constant must only move wires.** The library's circuit for shifts makes and drops a
  thousand gates for each, which took 10 of 13 seconds on files with 25,000 such shifts.
- **A wrong model is a sign of a lost constraint.** Twice the clauses said less than the problem: a term
  that has a known value was built as a constant and never again, and constants that replace each other
  in a cycle left a term without its arguments. A third time, a term was asserted together with its
  opposite, and one of the two was forgotten.

**A smaller problem is worth more than a faster search.** Of 715 development files, the rounds left 116
unsolved in 20 seconds. Bitwuzla solves 53 of these in 5 seconds. The search of this engine needs about as long
for a conflict as CaDiCaL, which Bitwuzla uses. But of 19 of the files, Bitwuzla only solves 8 without its
simplification. These are 213 files that are hard for circuits, with 5 seconds for each and no other engine.
Each block was measured at one time:

| | Solved |
| --- | ---: |
| Before | 66 |
| Decide the inputs before the gates, among variables that no conflict has used | 74 |
| Also start in the mode that restarts rarely | 82 |
| | |
| The same as the last one, on a busier machine | 76 |
| Also sums with few adders, and products of words with few bits | 102 |

The rounds now solve 626 of the 715 files instead of 599, and 220 of the 233 held-out ones instead of 212.

- **The order of variables that no conflict has used matters for models.** Gates near the assertions came
  first, so the search assumed what they are, and found out late that no inputs give that. Another
  solver found models for the same clauses in up to 1,200 conflicts that this one missed in 100,000, only because
  it prefers small numbers of variables, which are the inputs.
- **What helps with words can hurt with numbers.** Ten numbers, each one or two more than the last, cannot be
  21 apart. If the search starts in the mode that restarts rarely, it needs 1.2 million steps for that instead of
  4,000. So it only starts there if a problem has no numbers. Of 346 files with numbers, this solves 158 in 6
  seconds and the other way 153.
- **The square of a difference of two bytes** had 6,300 gates in 32 bits, and has 930 now. Programs that compare
  bytes have many of these.
- **Products as polynomials decide small identities, and little else.** One family asks for each of many small
  identities at 32 bits whether it holds. Of 400 development files of it, 394 are solved in 5 seconds instead of
  356. Outside of that family there is no gain: 122 of the 213 hard files with it and 124 without, where the
  differences are at the time limit, and 218 and 219 of the 233 held-out ones.
- **Each product needs two forms.** Multiplied out, a product of long sums is too large, so its factors must
  also be terms of their own. With only one form for each word, `s * (t * t)` and `t * (t * s)` had
  different forms if `s` and `t` are sums of twelve terms.
- **Larger circuits do not help.** With 12 million gates instead of 3.2 million, four files that are too large
  take 3 to 5 GB of memory, and none is solved in 30 seconds.

**The same engine does well with arrays and functions of words.** These are the 131 files of QF_ABV,
QF_UFBV and QF_AUFBV in the development sample, with 20 seconds for each:

| | QF_ABV | QF_UFBV | QF_AUFBV |
| --- | --- | --- | --- |
| Files | 105 | 23 | 3 |
| Covers | 93 | 9 | 1 |
| Rounds with circuits | 104 | 10 | 1 |
| cvc5 | 93 | 7 | 0 |

Of the 84 held-out files of QF_ABV, the rounds now solve 81, before 79 and cvc5 82. Of the 11 of QF_UFBV,
each of them solves 5. So the lead in the table comes in part from looking at these files, and on others
the two are about equal. No answers contradict each other.

- **Few facts are needed.** 72 of the files need none. One has two million pairs of reads whose indices
  may be equal, and 2,000 facts about them are enough.
- **A table that is read at an unknown index needs many.** With one fact for each wrong model, the search
  tried each row of a table, 2,000 times. Now a read that keeps violating facts gets twice as many each
  time, so it takes 88 models, and 2.4 seconds instead of 6 to 8.
- **Ten files have circuits that are too large,** with more than 3.2 million gates. Nine come from the
  verifier Certora and multiply and divide words of 256 bits. cvc5 solves none of these, and covers
  three. The engine says that more steps would not help, so that the others get the time.

**It also does well with functions of terms that are only equal or not.** These are held-out files of
QF_UF, up to 30 of each family, with 10 seconds for each:

| | Files | Covers | Rounds with circuits | cvc5 |
| --- | --- | --- | --- | --- |
| Quasigroups (`QG-classification`) | 30 | 26 | 30 | 30 |
| Rows of disjunctions (`eq_diamond`) | 27 | 8 | 27 | 27 |
| Finite models (`NEQ`, `PEQ`, `SEQ`) | 34 | 19 | 21 | 25 |
| Others | 51 | 51 | 51 | 51 |

85 % of the files of this logic are about quasigroups. No answers contradict each other. The families are
the ones that the work was guided by, so held-out files only show that it is not about single files. On
the 328 development files, the rounds solve 303 instead of 267, and more of the finite models (51 instead
of 41 of 75) than the held-out files suggest.

- **Facts about all values belong at the start.** With these, none of the 150 files about quasigroups
  needs another one, so the first search is the only one.
- **More clauses can mean less work.** If the arguments are equal, then `f(a) = c` exactly if
  `f(b) = c`. One direction is enough, because each value is only equal to one constant. With both,
  `gensys_icl006` takes 18,000 conflicts instead of 78,000.
- **An equation and its mirror image must be one input.** With two, the search learned everything twice,
  and models had terms that were equal to two constants. One file went from 8 models to none.
- **A rule for the shape of a formula only solves the family that it was made for.** In a row of `n`
  disjunctions that each make two terms equal in two ways, there are `2 ^ n` explanations, and 26,000 of
  them did not refute a row of 20. A first rule looked for such disjunctions and added an equation for each.
  It solved all 27 files of the family that were held out. But of 24 generated variants, with a guard, with
  `ite`, with clauses or with congruence, it solved 15. With new equations where explanations meet, it is 23
  without looking at the formula. Of 21 problems of other shapes that were made afterwards, that solves all,
  and 18 are solved with the first rule. cvc5 solves 18 of the 24 and 11 of the 21.
- **The limits for finite ranges hardly matter.** With limits that are 2 to 4 times lower, or 3 to 4 times
  higher, the rounds solve 126 and 129 of the held-out files, and 127 with those in use.
- **A size can keep an array alive.** The compiler moved the computation of an array's size behind the
  call that extends the array, which then had to copy it: 15.7 seconds instead of 0.7 for 20,000 terms.
  `dbgTraceIfShared` shows which value has two owners, and the generated code shows why.

**It also does well with linear arithmetic,** alone and with functions. These are held-out files, up to 10
of each family (8 for QF_LIA), with 10 seconds for each. cvc5 runs in its safe mode:

| | Files | Covers | Rounds with circuits | cvc5 |
| --- | --- | --- | --- | --- |
| QF_LIA | 207 | 142 | 150 | 137 |
| QF_IDL | 163 | 91 | 101 | 101 |
| QF_LRA, QF_LIRA | 137 | 84 | 94 | 96 |
| QF_RDL | 38 | 18 | 25 | 23 |
| QF_UFIDL | 61 | 40 | 39 | 49 |
| QF_UFLIA | 36 | 30 | 27 | 29 |
| QF_UFLRA | 28 | 26 | 26 | 26 |
| **All** | 670 | 431 | 462 | 461 |

A family with thousands of files counts as much here as one with ten. No answers contradict each other.
Where cvc5 is ahead, equations between integers matter more than sums.

- **Search and arithmetic can disagree about what is undecided.** If clauses are simplified until none
  mentions a comparison, the search leaves it open, and the solution decides it. A Boolean that was
  eliminated can depend on it, so it has to be computed after that. And a comparison that arithmetic
  implies must not enter the queue of variables if no clause mentions it: the search then took the queue
  for empty and stopped with half of the problem open. The solver rejected these models, so no answer was
  wrong. The random comparison counts rejected models now, which is how the first of the two was found.
- **An engine that is likely to win needs a long first turn,** because each turn starts again. From the
  time that each engine needs alone for 407 development files, one can compute what an order of turns
  solves in 5 seconds: 298 with the turns that bit-vectors get, 318 if this engine gets 8 times as much
  first, and 324 with the best order for each file. A first turn that is only 4 times as long is worse than
  either with 20 seconds.
- **Not so with functions.** There, the search over covers solves more alone, so circuits get the turn that
  problems without numbers get. Of 99 held-out files that take long, 30 are solved within a minute instead of 22.
  All but one of the 9 gained are from QF_UFIDL, and one is lost. Within 30 seconds there is no difference.
- **Other turns gain little.** The same was computed for 542 development files of 18 logics that take longer than
  0.4 seconds. The turns above solve 300 in 29 seconds, and no other ones more than 302. One of the engines alone
  could solve 323. If they went on in each turn where they stopped, it would be up to 306.
- **Implied comparisons gain little.** If the bounds in a row of the simplex decide a comparison, the
  search learns that. Of 240 development files it solves 173 in 5 seconds, instead of 172.
- **Four more ideas gain nothing,** and are not in the solver. They were compared side by side on 407
  development files, with 5 seconds for each:
  - To split a false equation into `<` and `>` only when a solution violates it solves 140 instead of 145
    of the 167 files with functions.
  - Values for new numbers that differ from each other, so that fewer are equal by chance, solve 313 files
    instead of 312.
  - To decide equations as they are in the current solution solves 312, and both together 311.
  - Chronological backtracking needs a third of the decisions in a problem about a pipeline, where each
    conflict otherwise gives up thousands of levels. But it solves 317 files instead of 320, in 98 % of the
    time. In three such problems, most decisions that are still lost are so because the literal that joins
    the trail late contradicts something far below.

**Choices between literals are values, not arithmetic.** In QF_LIA, programs whose loops are unrolled give
terms with thousands of `ite` between literals, all of them compared with literals. As numbers for the
simplex, none of 21 development files of this kind is solved in 10 seconds. Two steps change that:

| | Solved | Gates of one file |
| --- | --- | --- |
| Before | 0 | |
| A comparison is a choice between comparisons of the leaves | 4 | 3,900,000 choices |
| Such integers have wires in two's complement | 14 | 837,000 |

Of the held-out files of QF_LIA, 64 of 75 are solved in 10 seconds instead of 49. All 15 new ones are of this
family, which has 19 there. In the 1,138 held-out files of other logics with integers, 974 are solved instead
of 973. Three thousand generated questions about choices, sums and multiples of them have the same answers
as cvc5 gives, except for two that need cuts, and all seven planted mistakes were found.

**Products of integers are the next step up,** and most files about them come from one family, in which
templates for invariants have small coefficients. These are held-out files, with 10 seconds for each:

| | Files | Before | With products in circuits | cvc5 |
| --- | --- | --- | --- | --- |
| QF_NIA, up to 12 of each family | 125 | 77 | 82 | 72 |
| Its largest family (VeryMax) | 200 | 110 | 127 | 93 |
| QF_UFNIA, QF_ANIA, QF_AUFNIA, QF_UFDTNIA | 105 | 70 | 70 | 73 |

No answers contradict each other. Generated problems of twelve shapes, such as factoring, areas of
rectangles, and what `0 ≤ a ≤ b` and `0 ≤ c ≤ d` imply, show what the files do not. With 5 seconds, circuits
alone solve 179 of 180, and cvc5 173.

- **Values must be tried in some order.** Without one, the search went from one value to the next: in one
  file it added facts 3,500 times and had 9 conflicts. So it first assumes that the chosen factors are at most
  `1` away from `0`, or from the end of their domain that is closest to it, then `3`, `7` and so on. An
  integer that gets fraction after fraction is treated in the same way.
- **Facts in both directions are better than one.** With only the one that the solution violates, 190 of
  324 development files are solved in 5 seconds, and 195 with both. Facts about all values of a factor with
  up to five make no difference (194).
- **Inequalities should only be multiplied if no factor has few values.** They solve problems that no number
  of values can: 45 of 45 generated ones of three shapes, instead of 24 (this includes that products of
  sums are expanded). But if they are always added, 184 development files are solved, instead of 191. With
  the condition it is 199 instead of 201, which is no more than noise.
- **Small samples of families are misleading.** With an equal share for each family, a short first turn for
  circuits was best. In the largest family, a long one was. The turn is in between.
- **A loop without steps blocks all engines.** For words with one bit, `1` and `-1` are the same
  coefficient. The covers made an axiom that mentioned its own goal because of this, which says nothing,
  and added it again without end. The random comparison found it, and its queries about products now have
  more sums and more equal factors, because two of five planted mistakes had stayed hidden.

**Still to do:** products of real numbers in circuits, implied equations and disequalities of numbers, cuts
for integers, products and divisions of wide words as inputs, with facts about them, `distinct` with many
arguments, simplification that goes on during the search, and arrays with elements or indices of declared sorts. What
the unsolved finite models need is probably [symmetry reduction](brainstorm.md#x7--symmetry-reduction),
because their constants can be exchanged.

### Sums of products in circuits

Templates for invariants need Farkas's lemma: multipliers for some inequalities, whose sum is the inequality to
show. The coefficients are unknown too, so this is about products. Many such problems have a reason to be
`unsat` that no value matters for. For example, a sum of inequalities cannot be false if one point satisfies all
of them. Facts about values never end there.

**A [linear program](../Eremos/Circuit/Relax.lean) finds such reasons,** with one variable for each monomial, as in
the reformulation-linearization technique of Sherali and Adams. Its rows are the comparisons that make the
assertions true in the solution, and products of them with terms: an equation with any term, and an inequality
with one that has a known sign. If it has no solution, then a sum of the rows is a negative number. That is a
fact for the search, and the checker already knew [this kind of reason](#milestone-5-products-of-real-numbers).

- **Few products matter.** A monomial that has the same sign wherever it occurs cannot cancel, so its rows are
  left out, and then others are. In eight small files, up to a few thousand products become a few dozen like
  this, and 6 to 12 rows are enough for most sums.
- **If there is no such sum, the values of the solution are put in** for factors that have few of them. If there
  is still none, the bounds that the search has decided on are used too. The fact then has only those values as
  conditions that do not cancel. Where the sign of the rest of a monomial is known, it takes one side of `t = v`.
- **Facts about values come in addition to the usual ones.** In their place, they rule out so little that
  the search had thousands of solutions in a row.

At 5 seconds, on held-out files, with 16 to 20 of them at a time:

| | Files | Eremos | Without these sums | Yices 2.8.0 | z3 5.5.0 | cvc5, safe mode |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| QF_NIA, VeryMax | 300 | 222 | 203 | 207 | 198 | 130 |
| Of these, `unsat` | | 75 | 57 | 62 | 72 | 43 |
| Other families with products of integers | 273 | 176 | 173 | | | |

No answers contradict each other. Of 240 development files, 160 are solved without these sums, 173 with those that
are about all values, and 176 or 177 with all of them. Those about values take time where they do not help, so
after each failure the search leaves them out for longer.

**Still open:** 55 of the 300 files are solved by none of these. Yices or z3 solves 22 that Eremos does not, of
which 12 are `sat` and 10 are `unsat`.

### Milestone 4: verification conditions

The target are problems that the verifier Verus writes for programs in Rust. They use
quantifiers with triggers, declared sorts and functions, datatypes and integers, and some
use bit-vectors. Nearly all are `unsat`, so a missing model costs nothing here. A sample of
96 shows what they need:

- **A third needs no quantifier at all.** Without every assertion that has one, 28 of the
  96 are still `unsat`.
- **The others need few instances.** cvc5 refutes 53 of them in 5 seconds. Its proofs use
  14 instances in the median and at most 199, of 5 to 756 that it makes. So finding the
  right instances matters more than the speed of the search below them.

**Equality and functions (done).** The [closure](../Eremos/Cover/Classes.lean) keeps classes
of equal terms and says why they are equal, as a list of [links](../Eremos/Equality.lean)
that the checker follows. Congruence is proven once, for every operator without a binder.
Terms of a class share their domains, and a link can be the source of an inequality, so that
`a = b` refutes `f a < f b`. Equations are terms of the closure too. If `a = b` is true, then
`a = c` and `c = b` are equal, so whether one holds says the same of the other. Without that, the
search has to find out for each class again which terms it can join. In the quasigroups of
SMT-LIB that is nearly all of the work: of 22 files that were not solved in 10 seconds, 13 are.

Of 40 random files for each logic, in 2.5 seconds and with covers only ([circuits](#milestone-3-engines-that-differ)
solve more of them):

| | cvc5 `unsat` | Eremos `unsat` | cvc5 `sat` |
| --- | --- | --- | --- |
| QF_UF | 21 | 13 | 17 |
| QF_UFLIA | 14 | 13 | 22 |
| QF_UFIDL | 17 | 7 | 9 |

**Terms that are added during a search (done).** The [graph](../Eremos/Cover/Graph.lean) of
terms grows. When the search is stuck in a cell, it asks for more terms and goes on with them
in the same cell. What is new forms a batch that knows the level at which it was looked at.
When the search goes back below that level, it looks at the batch again. If arithmetic gives
two arguments of a function the same value, it asks for the equation between them and splits on
that.

**Quantifiers (done).** A bound variable is a node, numbered by its depth, so that nothing
can be captured and names do not matter. A quantifier that is false has a witness, which is
Logos's `choice`. The [matching](../Eremos/Cover/Match.lean) finds instances:

- **Patterns match classes of equal terms,** only among the terms that matter for why the
  assertions hold in the cell. The search splits only on those.
- **Each instance is evaluated in the cell first.** If it is true there, it is left out. If
  it is false there, it refutes the cell, and nothing else is added.
- **When no pattern matches any more,** the patterns are matched with all terms, also those that
  do not matter in the cell. After that, all terms of the right sorts are tried. The first of
  these solves 3 of 1,500 files in under 2 seconds that otherwise take more than 15. Smaller
  samples had not shown that.

Of random files from SMT-LIB that are marked `unsat`, in 4 seconds:

| | Files | cvc5 | Eremos | Only Eremos |
| --- | --- | --- | --- | --- |
| UF | 40 | 34 | 32 | 4 |
| UFLIA | 40 | 35 | 33 | 0 |
| UFIDL | 12 | 12 | 12 | 0 |
| UFNIA | 20 | 14 | 13 | 1 |

**Datatypes (done).** Constructors, selectors and testers are functions for the closure, with
two more kinds of links: a selector of what its constructor builds is an argument, and
arguments of equal applications of a constructor are equal. What is left concerns values
that no term builds yet:

- **The search splits on the constructor** of a term only if the term has to differ from
  another one, or if its sort has finitely many values.
- **Then it asks for what that constructor builds** from the fields of the term. An
  [axiom](../Eremos/Cover/Axioms.lean) says that this is the term, or that another
  constructor builds it.
- **A selector of another constructor** is an unknown function, as in Logos.
- **No value contains itself.** If the links lead from a term through arguments of constructors
  back to the same class, the cell is empty. That is one more [goal](../Eremos/Equality.lean) for
  the closure, and its proof is that values get smaller from each term to the next.

Of random files from SMT-LIB, with and without a known answer, in 3 seconds:

| | Files | cvc5 `unsat` | Eremos `unsat` | cvc5 `sat` |
| --- | --- | --- | --- | --- |
| QF_DT | 35 | 19 | 19 | 15 |
| QF_UFDT | 25 | 0 | 0 | 4 |
| UFDT | 40 | 18 | 19 | 0 |
| UFDTLIA | 40 | 28 | 35 | 0 |
| UFDTNIA | 20 | 7 | 15 | 0 |

**A deduction must rest on one entry for each fact.** The search finds out which entry
of its trail made a fact true. That failed for sets of constructors at first, because one entry can
exclude a constructor and a later one another. So an explanation now speaks of each
excluded constructor on its own, and of each bound and each bit of a number.

**Division by a term (done).** `a div b` and `a mod b` are operators whose value for `b = 0` is
up to the model, as in Logos. Covers say that `a = b * q + r` with `0 ≤ r < |b|` on each side
of `b = 0`, and the search splits on the sign of a divisor that matters. In an instance
whose divisor is a literal, they equal the operators for literals, which are linear.

**Bit-vectors that are equal bit by bit.** For each equation `a = b` of bit-vectors, the
search has the term `a xor b`, which is `0` exactly if the equation holds. "`a` and `b` differ
in bit `k`" is then a fact about the domain of one term. Refuting it for one bit after another
takes about two conflicts for each. Without this, a cover had to fix every bit of both sides.
`a & (2^31 - 1) = a urem 2^31` at width 64 takes 0.01 seconds, and did not end in 20 before.
The bit-vectors of a cell are settled before the search asks for instances, since a
quantifier can always produce more.

**Products of terms that are equal to others (done).** The verifier writes `Mul x y` for `x * y`
and says what it means with a quantifier, so the terms in a product are often known only up to
equations. Seven things deal with that:

- **Products are functions for the closure,** and the order of their factors does not matter.
- **The search asks for a product** if a factor equals a sum, or if two inequalities could
  then be multiplied and the solution of the simplex violates the result.
- **A factor can equal a product.** Then `x * (y * z)` and `(x * y) * z` are one product of three
  terms. A term can equal a product of itself, so this ends at degree 4.
- **It asks for products that equal no term** if nothing else is left to do. `a < c` and `b ≤ d`
  give `a * b < c * d` only through `a * d`, which the script does not have.
- **It asks for a division by a literal** if the divisor equals that in the cell. The division by the
  literal is linear, and the two are equal because their arguments are.
- **Bounds of sums are multiplied too.** A script says `Sub y x ≥ 1`, and `Sub y x = y - x` comes
  from a quantifier. Then the bound is about a term that is no factor, but the term `y - x` has it
  too, and with `z ≥ 0` it follows that `x * z + z ≤ y * z`.
- **It splits on the order of two factors** that have to be different, if a product of one of them
  is wrong in the solution. An order is an inequality, and `a ≠ b` is none.

The simplex has solutions with fractions, and as soon as there was a product of two terms, the search
did not split on them or cut them off. So it did not find that `z = r` if `64 * x + z = 64 * q + r`
and both are between `0` and `63`. Now it does, but not without end: some files have numbers with 250
bits, and the solution then moves too little with each split. It looks at fractions at most 20 times
more often than it does something else. It first tries the side of the fraction where `0` is: the
other side let the values of two terms grow in turn without end, and with it none of 15 files of
QF_AUFNIA were solved, instead of 11. There were 6 files among 1,500 of the target that cvc5
refutes in 12 seconds or less, and that Eremos had not refuted in 30. With these changes, all of them
take less than 2.

Two inequalities that hold in the solution of the simplex can only have a product that does not if some
product of their terms has a wrong value there. So only pairs with such terms are multiplied, which
saves a fifth of the time in the files with products, and half in some.

Two splits compete once the cell has no other gap: one for a product that is wrong, and one for a
term that does not have the value that its arguments give it. Neither has to end. With the first one
always ahead, two files with a model were lost, one of which took 0.02 seconds. So they take turns.

Without functions the closure stays off. Turning it on for all products lost 2 of the 26 files of
QF_NIA with a model that are solved in 4 seconds, and others took a quarter longer.

**Multiples of one number (done).** `a < c < a + b` has no solution if `b` divides `a` and `c`.
With `a = b * p` and `c = b * q`, neither the order of `p` and `b` nor that of `q` and `b` matters,
so splits on single factors have no end. What matters is `q - p`: it is at most `0` or at least
`1`, and `b` times that contradicts one of the two inequalities. So the search looks for such sums:

- **Equations show what belongs together.** Elimination replaces all terms that are neither
  products nor remainders. In what is left of the equations and comparisons, the products with a
  common factor `b` are `b * x` for a sum `x`. That `a + c` is a multiple too takes three products.
- **The solution of the simplex says where to split.** If the products add up to a value between
  `k * b` and `(k + 1) * b`, then the split is between `x ≤ k` and `x ≥ k + 1`.
- **A hidden factor gets a product of its own.** In `(b * c) * q`, the factor besides `b` is
  `c * q`.
- **The sum tried least often comes first.** Most sums have no bounds, and splitting on one of them
  forever hides the one that helps. The first eight sums also come before new products, which are
  many.

Rows of the simplex seemed to show the same without elimination. But its cuts have rows too, and
these gave sums that say nothing about the problem.

Of 1,800 random facts about multiples, quotients and remainders of one number, Eremos refutes 1,138
and cvc5 976, each in 3 seconds, and cvc5 alone refutes 4. On the first 500 of them, Eremos went
from 211 to 331. In the second family of the target, cvc5 alone had solved 14 files of the half
that guided the work. Now Eremos refutes each of them in 0.05 seconds or less.

**Staying in the cell (done).** The search used to start over whenever terms were added. It now
keeps the domains, the classes and the simplex, which makes large files 1.5 to 2.4 times as fast.
Three things went wrong at first:

- **An old term can matter in a new way.** Two terms with the same number are merged only if a
  function uses them, and a selector says something only if the constructor is known. So a new
  function or selector must look at its old arguments. The search found nothing wrong without
  this. It ran out of patterns in cells where there was more to find.
- **An axiom can contradict the cell.** Above level 0, the conflict must name the fact that it
  contradicts. The checker rejected the refutations that did not.
- **It is good to choose again sometimes.** The search starts over with each new generation of
  instances. Doing so after every round, or after each one without a conflict, solves as many
  files and takes about a tenth longer.

**What a term costs in each round.** Large files have tens of thousands of relevant terms, and
most are relevant whatever the search does. Before its first split, the search now marks all that
follow without one, so that going back does not lose them. Going on after a split *inside* one
assertion as well made files up to three times slower, because it walks through the same terms
again and again.

**Names that are distinct.** Each file of the target says that its names are distinct, and there
can be more than a thousand. As an equation for each pair, that made 1.4 million equations in one
file, which took 12 seconds. So `distinct` is one node for terms of a declared sort, and for ten or more
numbers, unless it is below a quantifier.
Each class of equal terms knows which of its terms are arguments of one, so two classes that both
have some cannot be merged, and an equation between them is false. That file takes 0.24 seconds,
and the median file of the samples less than half of what it took.

- **Where it stands does not matter.** It can be inside another formula, and it can be false. Only if the search
  makes it false, it asks for an equation for each pair, of which one is true. Numbers can be equal without
  being in one class, so the search asks for the equation of two that have the same value. The engine for
  circuits does the same with facts.
- **Below a quantifier, pairs are better.** The search for instances looks at equations and comparisons, and a
  node that hides them gives it nothing to go by.
- **What this gave:** one development file in 26 has a `distinct` of ten or more terms. Of a sample of 337 from
  all 18 families of these, with 8 seconds for each, 275 are solved instead of 254, none of those solved before
  is lost, and none needs more than 1.1 GB instead of 2.5. It was one constraint of 1,226 terms that made 2.2
  million nodes of a file with 420 KB, which took 15 seconds and 3 GB, and now 0.1 seconds.
- **Its equations have to be cheap.** Before the search is content with a cell, it compares the sides of every
  equation that is false, and all neighbors in the classes. With 60,000 equations that was three quarters of the
  time. For integers that are a variable and a number, it now only looks at the two variables. Of 40 files of
  `UFNIA/spec_sharp`, 29 are solved within 10 seconds instead of 25. In 18 other logics it changes nothing.

**The order of operands is not worth a rule.** Terms such as `(s + t) mod p` and `(t + s) mod p` can be told to
be equal at once, by a number for each term that does not depend on the order of its operands. The search then
assumes an equation between two such terms first. That solves some rules for bit-vectors in UFNIA in no time, but
of 936 held-out files of these families only one more, apart from those close to the time limit.

**Candidates for a pattern.** Most patterns have an argument that is known: one without variables,
or one with a variable that an earlier term of the pattern has bound. Trying all applications of
the function took up to 40 million tries for half a million matches. An index from a function, one
of its arguments and a class to the applications gives the same matches, in half the time for files
that spend most of it on matching.

**No match twice.** A class of equal terms can have many applications of one function to equal
arguments, and each is a way to match a nested pattern. One pattern matched in 10.7 million ways, of
which 6 were distinct. Three things avoid that:

- **Of the applications in one class with equal arguments,** only one is tried.
- **What a part of a pattern matches in a class** is remembered during a round.
- **If all variables of a part have terms,** its class is looked up and not searched for.

That file takes 0.8 seconds and did not end in 20. Another one takes 0.1 instead of 9.8.

**What else a round costs.** A round looks at 1,000 to 2,000 quantifiers. The patterns of 70% of them
have a function without any application that matters, and are now left out at once. Looking for
numbers that are equal in the solution of the simplex took a quarter of the time in large files.
It compared the arguments of all functions after every split, and used the first pair. Now it looks
at one function at a time and stops at that pair. If the patterns match nothing new, all terms of
the right sorts are tried, and that stops after 1,000 instances instead of finding up to 1.4
million, of which 100 were used. With all of this, 198 files that took more than 0.25 seconds take a
quarter less time, and 23 of 162 files that had not ended in 3 seconds now do.

**Stopping at the first instance that refutes the cell** saves most of a round, but costs as much as
it saves. In two of five rounds some instance does, from 1.4 quantifiers in the mean. With the
instances of only one of them, the search needs more rounds.

**Going back less far.** What a learned cover implies often holds at a level far below that of the
conflict. Going back there undid 300 to 1,300 of about 10,000 deductions for each conflict in large
files, and nearly all of them were made again. The search now undoes the level that the conflict
depends on, and at most 3 more. It looks at the cover again whenever it goes back further. Each
deduction knows its basis, which is the level that its reasons depend on, and a conflict is
explained by that. Without it, the search mistakes a late deduction for one that depends on the last
split. Then each conflict only goes back one level, there are 8 to 35 times as many, and files get
slower. How far to go back does not matter much: with a limit between 0 and 60, times differ by at
most a tenth.

**Links only for conflicts.** The links that show that two terms are equal are worked out when a
conflict needs them, and not for each deduction. In the forest of a class, the path between two
terms does not change before the search goes back. The two changes together save 40% of the time in
94 files that took more than 0.8 seconds, and a quarter in others.

**Which quantifiers matter.** Of the instances in 36 large files, the refutation uses 17% in the
median, and 38% come from quantifiers that it does not use at all. But it is not known in advance
which these are. Letting a quantifier wait whose instances were in few conflicts made these files a
tenth slower, and sorting instances by that lost four of them.

**Rounds that build on the last one.** In large files, a round found 3,300 matches, and 97% of them
said nothing new: they had an instance already, or were still true. But only 1 to 3% of the
applications that a pattern can match are new in a round. So matching now works like the evaluation
of Datalog. An operator is a relation between classes, a pattern is a join of relations, and it only
looks for matches with a tuple that was not there when it was matched before. The other matches wait
in a pool, with the facts that make them true. That saves another 5 to 17% of the time. What was
learned, by comparing with the old matching in each round:

- **The numbers of classes are used again.** A tuple with the same numbers can be about other terms.
  It is only an old one if the same term still has them.
- **Which of several equal terms is used matters, and so does the order of the instances.** With
  terms that no longer mattered in the cell, and with old matches first, the same matches gave
  searches with 18 to 52% more conflicts.
- **An equation can be true for two reasons:** the classes of its sides, or their values. The facts
  that are kept must be those that were used.

Together with the two changes before, 94 files that took more than 0.8 seconds need half of the
time. Of 1,000 files that have not guided the work, 937 instead of 923 are solved in 5 seconds.

**Bounds that creep.** Without sums, `x < y` and `y < x` raise the bounds of `x` and `y` step by
step without end, so a term is only followed for some changes after each split. For integers,
these small steps were 90% of all deductions in the target, and the simplex finds what they
would. With 2 changes instead of 30, 200 of 216 files are solved in 3 seconds instead of 195.

**Cells that only look complete.** When the search asks for instances, the facts of its cell
without quantifiers should have a model. Two checks test that: one repeats every deduction in
the cell, and one gives these facts to another solver. Both found mistakes that cost no wrong
answer, but let the search look for instances in cells that were already contradictory:

- **A comparison whose terms cancel out,** as in `f x < f x + 1`, had no bound and no rule. It is
  now an axiom.
- **An equation can be false in a cell without mattering there.** Two values of a datatype had
  equal fields, but the search did not ask for the equation between them, because the problem
  had it already.
- **A term must be followed again before a split, not after it.** Otherwise what follows belongs
  to the new level, and is lost when the search goes back.
- **A variable of the simplex must not move when its bounds contradict each other.** When the
  newer bound was removed, the value still violated the older one, and nothing looked at it again.
- **A product of two inequalities needs the bound that the search used.** The checker has better
  bounds sometimes, and with these the terms no longer cancel, so it rejected a refutation.

One file needs only the first of these, and takes 0.1 seconds instead of more than 15. After
them, the first check finds nothing in 318 files, where it found something in 20 before.

**Shifts by terms, and masks (done).** `x & ~((1 << s) - 1) = (x >> s) << s` is about all shifts
`s` at once, and at width 64 there are too many values to try. Five parts deal with that:

- **A bit at a position that is a term.** Bit `j` of `u` is the lowest bit of the node `u >> j`.
  An [axiom](../Eremos/Cover/Axioms.lean) says what an operator does to it. For example, bit `j` of
  `x << s` is `0` if `j < s`, and otherwise bit `j - s` of `x`. So one cover holds for all
  positions, and the simplex reasons about `j` and `s`.
- **A position that says why.** If `a ≠ b`, the operator `lowest` gives the first position where
  they differ, which is that of the lowest one of `a xor b`. For `a < b`, `highest` gives the last.
  The search asks for the bits of the terms there, and at the positions that it already knows. No
  script has these two operators.
- **Equations modulo `2 ^ w` together.** The simplex does not know that sums wrap. If a cell has no
  other conflict, elimination over its equations of bit-vectors looks for a sum of them that
  contradicts it, and that sum is one cover.
- **Sums of bitwise operators.** `(a | b) + (a & b) = a + b` and `(a xor b) + 2 * (a & b) = a + b`
  are axioms for terms that the problem has.
- **Sums in which nothing is carried.** `a + b` is `a | b` if no bit is one in both, and `a - c` is
  `a & ~c` if `a` has all bits of `c`. If the bits of a sum are asked for and nothing else says
  what they are, the search splits on whether this is so.

Two samples of the files with bit-vectors and nonlinear arithmetic (UFBVDTNIA) show the effect, in
4 seconds. Of the one that guided the work, 266 of 267 are solved instead of 252. Of the one that
did not, it is 265 of 268 instead of 257. Of 213 random formulas about masks at widths up to 64 that
cvc5 refutes, Eremos refutes 212 in 5 seconds, and 183 without these parts. What was learned:

- **Few positions are enough.** With no limit on them, files without shifts by terms got slower, and
  two files of QF_BV with a model were lost. The search now tries a model first.
- **If a term is none of many numbers, positions do not help.** One file excludes 64 powers of two.
  Asking where the term differs from each of them took more than 10 seconds instead of 1.
- **Bounds of bit-vectors creep too.** With 8 changes after a split instead of more than 64, a small
  problem takes 0.06 seconds instead of 2.1, which were spent on explaining a conflict.
- **A split must leave something.** The bits and the bounds of a term that is no longer followed can
  contradict each other. A split outside of the bounds looked like a refutation, and the checker
  rejected it.
- **An old term can get a new axiom.** An axiom needs all of its terms, and the last of them can
  come long after the first. The search only asked for the axioms of new terms, and so it stayed in
  cells that an axiom contradicts.

**Masks as division (done).** Code that aligns addresses mixes `x & ~(2^25 - 1)` with sums and
comparisons. Bit by bit, `x - (x & ~(2^25 - 1)) < 2^25` has a carry at each of 64 places. As
integers, it is one division: the mask gives `2^25 * (x div 2^25)`, which the simplex knows. So an
[axiom](../Eremos/Cover/Axioms.lean) says this of each `field`, that is, of consecutive bits that a
constant mask, a shift by a constant or an extraction picks. Two things were needed for it to help:

- **The constant is often a sum.** Nobody writes the mask as a literal. The axiom works out what
  `~(size - 1)` is from the table of sums.
- **Two words that differ are split by their order first,** if both are known as integers. The
  position where they differ says nothing to the simplex.

Six facts about multiples of `2^25` at width 64 take 0.01 seconds each, and none was refuted in 5
before. In 5,500 random formulas with masks, shifts and extraction, Eremos and cvc5 never contradict
each other. But of the last 4,000, half of which also have a function, 46 have a model that only cvc5
finds in 5 seconds. For 42 of them this was so before.

**Words put together from pieces (done).** A shift, a mask and `bvor` are how a program puts bytes
together, and `bvadd` or `concat` do the same. If two words can never have a one at the same
position, then `x | y` and `x ^ y` are `x + y`, and nothing is carried. For each word there is a
[mask](../Eremos/Linear.lean) of the positions that can have a one, which only depends on the
operators below it. With it, unions, sums and shifts that lose nothing are exact linear
expressions, so the ways to put a word together are equal without looking at a bit. Of 100 random
files from `dwp_formulas`, a family of SMT-LIB with many such words, 91 are solved in 5 seconds
instead of 81, and 88 by cvc5.

**Comparisons that say nothing new (done).** Most integers in a cell change often, and each change looks at
all comparisons with them. In the target these were 75 to 90% of what the general rules were applied to, and more
than 90% of that said nothing new. The [core](../Eremos/Cover/Core.lean) knows comparisons of integers now, and
drops those that are settled by comparing a few numbers. The unit tests compare this with the rule for all
small intervals. Files that take long are up to 2.8 times faster.

**Splits that get longer.** If a sum is split on where the simplex has its solution, the solution can stay
at each new bound, and then a million values are a million splits. After 32 splits on one sum the steps
double, up to the middle of what is left. Starting after 8 lost a file that needs the exact values.

**Values that are equal by accident.** Many integers of a program can be anything, and in the solution of
the simplex all of them are at the same bound. Each two that are arguments of the same function then ask for an
equation. Before that, the search moves one of the two to a value that no other term has, if the bounds leave room.
Doing so for all terms in each cell took two thirds of the time and lost files, so it is only for the pairs that
would need an equation.

**Definitions in branches (done).** The verifier gives each value of a program a name, and defines it where
it is used: `x = e → …`. The median file has 36 of these. Where that branch does not matter, `x` can be
anything, so an instance for `f x` says nothing about `f e`. [Instances](../Eremos/Cover/Definitions.lean)
have `e` for `x`, if there is no other equation about `x`. One lemma about counting takes 0.02
seconds, and is not solved in 60 without this.

**Rules for quotients (done).** `x div (y * 2) = (x div y) div 2` needs the product of `y` and the last quotient,
and no term has it. The search only asked for products of terms that are factors already, and split on values
without end. After 8 splits on one term, it now asks for products where one term of each inequality is a factor.
Asking at once lost five files that values solve in less than a second. For `(x mod (y * 2)) div y = (x div y) mod 2`,
multiples of one number (above) have to be found across two divisions: `(y * 2) * q` is a multiple of `y * q`,
and a remainder that is divided again is a sum with a product. Of 600 random facts about quotients, remainders and
products, each in 2 seconds, Eremos refutes the negation of 470 instead of 435, z3 of 450 and cvc5 of 431.

**What a cover implies holds in its cell only.** The covers of terms that are no longer followed are looked at once
more before a split. What one implied about an integer could be left waiting there, and was applied after the search
had gone back, where it did not hold. The checker rejected the refutation, for 1 of 700 files.

**Instances before splits (done).** When every Boolean that matters has a value, the search looks for instances
first, and only then splits on constructors, on numbers that could be equal, and on the order of integers. Before, a
slow file typically needed 1,000 to 6,000 of these splits, and now 10 to 800. The instances often decide what the split was
about. Three things around it:

- **The inequalities for equal terms still come first.** Without them, files take a fifth longer than with them.
- **Other needs must have their turn.** After 8 rounds in a row that only add instances, the search looks at
  everything, such as products and elements of arrays. Without this limit, 105 of 148 slow files are solved in 10
  seconds, and with it 113.
- **Adding all useful instances instead of those that refute the cell** does not help here either. Up to 100 of them
  make files 6% slower, and up to 30 change nothing.

**What did not change is not looked at again (done).** With that, matching took 38% of the time in slow files, most
of it to find that nothing was new:

- **Most matches have to wait** because they are of a later generation. In 30 slow files, a round evaluated up to
  770 matches in the mean, of which at most 97 could be used. The others are now left alone until there is nothing
  else to do.
- **A relation is only compared with its terms if something about them changed:** their classes, their values, or
  whether they matter. The search takes note of that when it goes back, and reads the rest from its trails. This was
  compared with the full test for all relations in 88 files, and no change was missed.
- **A term can only contain itself if its class was merged** since the last time that this was tested.
- **A reference to an old state is expensive.** One of them made each round copy the tables of all matches.

**Bounds that creep are a sign (done).** In a cell with `f a < x`, `x < f b` and `a = b`, the bounds rise by one step after
another. Only a few steps are followed after each split, but there can be a hundred splits before the search has
made all its choices. Only then was the simplex told that `f a` and `f b` are equal. In one file, 260 integers
changed 170,000 times before that contradiction was found. Now the simplex is told as soon as there are terms that
keep changing. In 11 slow files, up to half of these checks find a contradiction at once, and the files take less than
half of the time. Also looking at products at that point makes them slower.

With all three changes, 88 files that took 0.5 to 7 seconds need 31% less time, and of 148 slow ones, 113 instead of 100
are solved in 10 seconds. Files of other logics change little. To see such differences, each file has to run on
the same core with both builds. The time for one file varies by up to 50% otherwise, and the mean by 1% with it.

**What did not help:** making several of these splits from one look at the cell saves 3% of the time, and
moving numbers apart in the simplex before assuming that they are equal makes files a third slower.

**The samples of the target.** Of 700 random files that have not guided the work, each in 5 seconds and with 20 at a
time:

| | Files | cvc5 | z3 | Eremos | Only Eremos | Not Eremos |
| --- | --- | --- | --- | --- | --- | --- |
| UFDTLIA | 460 | 390 | 434 | 439 | 7 | 2 |
| UFDTNIA | 95 | 72 | 90 | 90 | 1 | 1 |
| UFBVDTLIA | 12 | 12 | 12 | 12 | 0 | 0 |
| UFBVDTNIA | 44 | 44 | 44 | 43 | 0 | 1 |
| Projects with more arithmetic | 89 | 66 | 83 | 85 | 3 | 1 |
| All | 700 | 584 | 663 | 669 | 11 | 5 |

The last column counts files that cvc5 or z3 refutes. For the 582 files that Eremos and cvc5 both refute,
Eremos takes 43 seconds and cvc5 403. For the 658 that Eremos and z3 both refute, Eremos takes 121 seconds and
z3 113. cvc5 runs in its safe mode. No refutation was rejected. Files near the limit make the numbers change by
up to four between runs.

**Conditions of SPARK programs.** The logic AUFBVDTNIRA has about 2,100 of them. Integers, bit-vectors of up
to 128 bits, functions and quantifiers meet there. Two things kept most of these files open:

- **Equal bit-vectors were not used.** `u = v` did not say that `u mod 10 = v mod 10`, because only functions
  and products of integers took part in the closure. The search tried the bits of `u` and `v` instead. Now
  every operator on numbers and bit-vectors takes part that no sum describes. The proof of congruence was
  there already.
- **The number that a bit-vector stands for is defined as a sum of 128 terms,** one for each bit. It says
  nothing until most bits are known, and one such sum is enough to keep the search from a refutation that needs
  two other assertions. Now it is [recognized](../Eremos/Rewrite.lean). The nodes of the sum have to go too:
  without that, 76 of 120 development files are solved and not 81.

Of 200 held-out files, 123 are solved in 5 seconds, and 86 without the two. z3 solves 77 and cvc5 28. Files of the other
logics hardly change.

To see what a file needs, it helps to reduce it twice: to the assertions that another solver needs, and then
the rest to those that keep Eremos from an answer. If the first part alone is open, a deduction is missing.

**Other ideas for files with many axioms.** They were measured on 220 development files of the logics UF, UFLIA,
UFNIA and UFDT, most of them from Isabelle, of which 89 are solved in 4 seconds (cvc5 90, z3 70):

- Looking at a model, or at quantifiers without patterns, before the matches of the next generation solves two
  more. Of 500 held-out files it solves as many as before, and of 148 slow ones from Verus 78 and not 108.
- Only keeping the axioms that share rare symbols with the goal solves 4 of the 131 open files, with the best of
  five settings for each.
- Letting the matches of the next generation in after 200 or 1,000 conflicts gains one of 42 files that
  others solve, and with 1,000 it loses another.

**Still to do:**

1. **Sums with carries.** The bits of `a + b` are only known if one of the two is a constant, or if
   nothing is carried. A carry at a position would say more.
2. **A build that checks its own cells.** The two checks above are not part of the repository yet.
3. **Relations with coefficients.** In `(b + b + 4 * y) mod y = (b + b) mod y`, `2 * b` has to be eliminated.
   Elimination only knows terms with the coefficient 1 or -1.

### Models with functions, declared sorts and datatypes

About half of the files of SMT-LIB with functions or datatypes and without quantifiers are `sat`.
When a cell is complete, its terms [get values](../Eremos/Cover/Model.lean):

- **Each class of a declared sort** gets a value of its own. A class of a datatype gets what its
  constructor builds, or else a value that no other class has.
- **The terms are evaluated in order,** and each application adds a row to the table of its
  function, unless there is one for the same arguments. So the tables always agree with the values
  of the terms.
- **If a term does not get the value that it has in the cell,** the search splits on something that
  matters for the first one, or asks for the equation between two arguments that got equal values.

**Logos applies a function to one argument at a time,** and its models know each function by a real
number. What is left of a function after some arguments is a function too. So the proof that a model
exists needs a different number for each list of values, and
[there are enough](../verification/EremosProofs/Interpretation.lean).

Of random files, each in 3 seconds:

| | Files | cvc5 `sat` | Eremos `sat` | cvc5 `unsat` | Eremos `unsat` |
| --- | --- | --- | --- | --- | --- |
| QF_UF | 60 | 23 | 22 | 37 | 21 |
| QF_UFLIA | 60 | 38 | 27 | 16 | 15 |
| QF_UFIDL | 60 | 23 | 11 | 22 | 14 |
| QF_UFNIA | 60 | 27 | 21 | 14 | 10 |
| QF_UFBV | 60 | 15 | 11 | 15 | 19 |
| QF_DT | 60 | 25 | 25 | 31 | 29 |
| QF_UFDT | 48 | 3 | 0 | 0 | 0 |
| QF_UFDTLIA | 20 | 5 | 4 | 0 | 1 |
| QF_UFDTNIA | 24 | 7 | 2 | 2 | 1 |
| QF_UFBVDT | 16 | 2 | 0 | 2 | 1 |
| All | 468 | 168 | 123 | 139 | 111 |

### Models of quantifiers

A cell in which no pattern matches anything new can have a model, but nobody has looked at what the
quantifiers say of other values. **One search answers both questions that this raises:** is the
model right, and if not, which instance is missing?

- **The search is about one model.** It says that some quantifier is false, and has new
  [axioms](../Eremos/Cover/Axioms.lean), which only hold in models that agree with this one: the
  value of a term without variables, the row or the default of a table for an application, and that
  a term of a finite sort is one of its values.
- **If it finds values,** they give an instance that rules out the model. There can be infinitely
  many models like it, so the [terms](../Eremos/Cover/Project.lean) for the instance say where the
  values come from. For an argument of a function, that is an argument that the function already
  has. For an integer, it is a bound that the counterexample has for it, as in Cooper's
  quantifier elimination, but only for the case that this counterexample is in.
- **If it is refuted,** the refutation is a proof that the quantifiers hold in the model. The
  [checker](../Eremos/Cover/Check.lean) for `unsat` also checks this, with one proof for both.
- **A quantifier inside another** is no special case: a search for a counterexample can have a cell
  in which a quantifier has to hold, and then starts one of its own.

Other solvers check such a model by evaluating it or with a solver that they trust. Here the
answer `sat` has the same kind of evidence as `unsat`.

What these files showed:

- **Values of new elements never end.** If a table's default makes a quantifier false, then all new
  elements do, and each gives another instance and another model. So a variable gets a term that the
  function already has as an argument, if that makes the body false too.
- **A value that does not matter still matters elsewhere.** An instance for a new term made the sort
  larger, and the models grew without end. An old term does the same without that.
- **Models alone are not fair.** After every 48 of them, the search looks at a few instances for all
  terms. Every 16 models with 100 instances, it lost 3 of the 417 files that it solved in a sample
  for tuning.
- **A counterexample must not have terms that it made up.** They have no value in the model, and the
  default `0` for them hid some.

Of random files that have not guided the work, each in 3 seconds:

| | Files | cvc5 `sat` | Eremos `sat` | cvc5 `unsat` | Eremos `unsat` |
| --- | --- | --- | --- | --- | --- |
| UF | 60 | 0 | 0 | 28 | 30 |
| UFLIA | 60 | 0 | 0 | 48 | 45 |
| UFIDL | 21 | 0 | 0 | 18 | 17 |
| UFNIA | 60 | 6 | 5 | 14 | 12 |
| UFDT | 60 | 0 | 1 | 24 | 24 |
| UFDTLIA | 60 | 0 | 0 | 42 | 44 |
| UFDTNIA | 60 | 0 | 0 | 30 | 53 |
| UFBV | 39 | 2 | 2 | 14 | 24 |
| UFBVLIA | 51 | 0 | 0 | 0 | 0 |
| BV | 60 | 3 | 5 | 50 | 50 |
| LIA | 60 | 19 | 19 | 30 | 30 |
| NIA | 55 | 11 | 9 | 38 | 28 |
| All | 646 | 41 | 41 | 336 | 357 |

There are no disagreements. Without this, Eremos refutes 310 of these files, and has no `sat`.

**An instance can need integers.** `∃ a b, z = 8 * a + 8 * b` and `∀ c, z ≠ 8 * c` gave the right
instance, `z div 8`, but then the search split on numbers without end. It now adds
[Gomory's cuts](../Eremos/Cover/Arithmetic.lean): a sum of inequalities whose coefficients have a
common divisor that the constant does not have, so that it can be rounded. The checker already
rounded each inequality before adding it, so it only needed a source that is a sum of others. That
is 17 of the files above, 13 of them in LIA and NIA. Of 180 files without quantifiers it gains one.

**Still to do:**

1. **Tables that say more.** In a model of `∀ x, f x ≥ x`, a function has infinitely many values. A
   table could give an integer the value of the row below it, or a sum.
2. **Facts about remainders.** `(x + y) mod 3 = x mod 3` holds if `y = 6`, but the search looks at
   one `x` after the other. This takes cuts that know the remainder, or a normal form modulo `3`.
3. **Division by `0` in a model.** Its table has no axioms yet, and neither have the selectors of
   other constructors.
4. **Searches that build on the last one.** Each search for a counterexample starts again from a
   new graph, although the model has hardly changed. Problems about nothing but real numbers and Booleans
   have a [game](#milestone-5-quantifiers-that-take-turns) instead.

### Milestone 5: real numbers

**Integers and real numbers have separate operators,** and the reader inserts `to_real` where
a script mixes them. So nothing about integers became weaker or needed a new proof, and files
without real numbers take 0 to 4% more time.

- **A weighted sum of inequalities is the only new reason** that the
  [checker](../Eremos/Cover/Check.lean) knows. An [inequality](../Eremos/LinearReal.lean) has
  integer coefficients and says whether it is strict. The proof is about Mathlib's real
  numbers, and the program only computes with integers.
- **Inequalities about integers are among the summands.** If all terms of a sum are integers,
  even with `to_real` around them, it is rounded as before.
- **The simplex is the same.** A value has a second part, a multiple of a small amount, which
  is how `x < y` is a bound. That amount is chosen at the end, when a model needs numbers.
- **Division by a literal is a product.** For products and quotients of terms, see
  [below](#milestone-5-products-of-real-numbers).

- **An instance for a real variable is a bound that the counterexample has for it,** or the middle
  between two bounds that are both strict, as in Ferrante and Rackoff's quantifier elimination. If
  an integer variable is compared with a real term, its bound is that term rounded down.

**Speed of the search.** These came from profiles of problems with real numbers, and help others:

- **Booleans are propagated without the rules.** What `and`, `or`, `not`, `=` and `ite` imply for
  Booleans is computed from three small numbers, and a node is not looked at if that is nothing. The
  checker still uses the rules. This took 28% off the time for quantifier-free real problems.
- **A learned cover leaves out facts that follow from its others.** It gets 5 to 55% shorter, and
  12% less time is needed. The checker needs the reasons for these facts as further hints.

**What did not help:** covers that say which of two bounds on the same sum implies the other. With
hundreds of them, the search solved the same problems.

**Results.** On samples of 216 and 215 files from eight logics with real numbers, at 5 seconds, by a version
of Eremos without the [game](#milestone-5-quantifiers-that-take-turns):

| | Sample used for development | Held-out sample |
| --- | ---: | ---: |
| Eremos | 159 | 148 |
| cvc5 1.4.3 (development version), default options | 182 | 168 |

The gap is in `LRA`, which the game closes, and in `QF_LRA` and `QF_RDL`, where covers find 400 to 900
conflicts a second. With [circuits](#milestone-3-engines-that-differ), the two solve about as many files
without quantifiers.

### Milestone 5: quantifiers that take turns

The formulas in `LRA` have up to ten alternations of quantifiers. A search for a counterexample inside a search
for a counterexample finds few of the instances that these need, and forgets them each time.

**Such a formula is a game,** as in Bjørner and Janota's *Playing with quantified satisfaction* (LPAR 2015). One
player chooses the variables that exist, and the other one those that are arbitrary. The
[game](../Eremos/Cover/Game.lean) is about real numbers and Booleans, and other problems do without it:

- **A player looks for a move** with a [small search](../Eremos/Cover/Play.lean) for clauses and a simplex. The
  conditions that hold for the variables chosen before are assumed.
- **If there is no move, the other player has won** if some of these conditions hold. Their own variables are
  eliminated from the conditions, with Fourier and Motzkin's method, or Loos and Weispfenning's if that would
  take too many. This gives a rule, which says when to choose which bound, and a clause for the loser.
- **The rules of the winner are a [strategy](../Eremos/Cover/Strategy.lean).** For each quantifier that has to be
  true in a cell, it says which terms to put for the variables, by the values that the outer ones have there.

**Nothing about the game is proven.** It only proposes instances. An `unsat` is a refutation of these
instances by covers, and a `sat` is the refutation of a counterexample, so the checker is the same as before.
In turn with this, the usual search goes on without a strategy, with a quarter as many steps.

**Results.** On 300 held-out files of `LRA`, at 4 seconds, with 20 files at a time:

| | Solved | Within 1 second | Only it, compared with Eremos | Only Eremos |
| --- | ---: | ---: | ---: | ---: |
| Eremos | 282 | 279 | | |
| Eremos without the game | 199 | 177 | 1 | 84 |
| z3 5.5.0 | 252 | 230 | 3 | 33 |
| cvc5, safe mode | 236 | 232 | 0 | 46 |

No answers contradict each other. On the 450 files used for development, Eremos solves 427, and 299 without the
game. There, one rule is enough for half of the files, and seven are enough for nine out of ten.

What these files showed:

- **Only decide what is wrong.** A player who gives every condition a value has pivots with numbers that get
  longer and longer. If the solution of the simplex already makes a clause true, there is nothing to decide.
- **Start each move with the original rows,** and with the values of the last position. The rows that many pivots
  leave have long numbers too.
- **The sizes need limits.** Formulas of 4 MB took 5.5 GB of memory before there was one for all sums together.

**What is missing:** about 12 of the 23 files that are left for development are won quickly, but covers are slow
to refute the instances, which are 100 to 240 conditions about real numbers. Most of the time is spent on
narrowing domains. [Circuits](#milestone-3-engines-that-differ) could refute them, but they have no
evidence for instances of quantifiers. Integers have no game: in samples of `LIA` and `NIA`, the unsolved files
have few alternations.

### Milestone 5: products of real numbers

**A refutation is a sum of products of inequalities** that is a negative number when it is
[multiplied out](../Eremos/Products.lean). The factors are inequalities that hold in the cell, and
any square is one more. By Stengle's Positivstellensatz, that is all that polynomials over the real
numbers need. So the checker has one new reason with one short proof, and the search can use any
method that finds the factors. It has these:

- **Each product of terms is a variable of the simplex.** Where the solution gets one wrong, the
  [search](../Eremos/Cover/Nonlinear.lean) adds an inequality that the solution violates: a product
  of two ends of domains (McCormick), a square `(x - c)²` or `(x - r * y)²`, an equation times a
  term, or a product of two other inequalities. If there is none, it splits a factor's domain.
- **Rules know products of intervals,** what a product says about a factor, and roots of squares.
- **An unbounded domain is probed first.** If the simplex refutes a large part of it, that part is
  split off, so that the products have ends to work with.
- **Only simple numbers are added.** With the exact values of the simplex in the squares, numbers
  became twice as long in each round, up to 849,000 bits.
- **Division by a term has an axiom:** `y` is `0`, or `x = y * (x / y)`.

**Models come from two searches.** One gives the factors simple values near those of the simplex,
one after the other, until everything is linear. The other is a
[local search](../Eremos/Cover/Sample.lean) that moves one variable at a time to an interval between
roots, with floating-point numbers. It solves equations for a variable first, or gives the points of
a circle a parameter. The values that they find are only suggestions, and the checker evaluates the
problem with rational numbers.

**A value can be a root of a polynomial (done).** `x * x = 2` has no rational solution. If the local search
finds none, it [looks again](../Eremos/Cover/Near.lean) for a point at which the equations only nearly
hold. Then each equation gets a variable of its own, in an order in which it has no other unknown one, and
that variable is a root between two rational numbers. The certificate has one
[step](../Eremos/Roots.lean) for each root, which makes two claims: from what is known already, the
polynomial is not positive at one of the numbers, and not negative at the other. By the
[intermediate value theorem](../verification/EremosProofs/Roots.lean), it is zero somewhere between them. A last
claim says that the assertions follow from the bounds and equations. Covers refute the negation of each
claim, so the checker needs no arithmetic with algebraic numbers. Four things matter:

- **The polynomial is the term from the assertion.** With the same polynomial written in another way, the
  last claim has to multiply out large monomials, and fails.
- **Equations that depend on others are left out,** which the derivatives at the point show. The bounds of a
  cell often repeat what an assertion says.
- **An inequality that only nearly holds is an equation.** `x ≤ y * z` can have its only solutions where both
  sides are equal.
- **A claim needs no models.** Without the search for points in the cells of a claim, it takes a fifth of the
  time.

An engine of its own for this repeated the search with covers. It found the same models, but later, and
took time from refutations.

**Long numbers cost more steps.** Rows and values of the simplex with hundreds of digits counted as much as
short ones, and a search for a point as one step for each polynomial. So one call with a limit of 20,000
steps took more than a minute. A cell now also has a limit on the work for cuts.

**What did not help:** adding all products of a low degree from the start, so that more products of
inequalities are sums of known terms. That solved 202 files instead of 207. Some small problems need
it, such as `x > y > 0` with `x² ≤ y²`, so there is a short second attempt with them.

**Results.** On samples of 329 and 327 files from four logics (`QF_NRA`, `NRA`, `QF_UFNRA`,
`UFNIRA`), at 5 seconds:

| | Sample used for development | Held-out sample |
| --- | ---: | ---: |
| Eremos, only linear | 106 | 115 |
| Eremos | 206 | 201 |
| cvc5 1.4.3 (development version), default options | 239 | 256 |

On one held-out file (`UFNIRA`, `problem_U65`), Eremos finds a model although the recorded status is
`unsat`. In the model, the function is `0` everywhere, and cvc5 confirms it.

These numbers are from before roots could be values. With roots, on development files of QF_NRA at 5
seconds, by their recorded status:

| | Files | Without roots | With roots | z3 5.5.0 |
| --- | ---: | ---: | ---: | ---: |
| `sat` or unknown | 313 | 161 | 212 | 230 |
| Of these, `meti-tarski` | 130 | 102 | 128 | 130 |
| `unsat` | 178 | 113 | 114 | |

Of 300 random held-out files, 237 are solved instead of 210, by z3 254, and by cvc5 in safe mode 206.

**What is missing:** equations that have to be solved together, such as `x * x + y * y = 3` and
`x * y = 1`, since no order gives each of them one new variable. The other gap is in refutations that need
products of high degree.

### Milestone 5: arrays

**The search knows three facts about arrays,** each an [axiom](../Eremos/Cover/Axioms.lean) with a
proof, and adds them for the terms of the cell that need them:

- An element that was written is read again.
- At another index, writing changes nothing. This is asked for if the array that is read has the
  class of the result, or of the array before.
- Arrays that are different have different elements at some index. Logos has an operator for such
  an index, `map_diff`. No script can use it, but the search does.

Reading and writing are functions for the closure and for triggers. So arrays needed no new reason
in the checker.

**Canonical values.** An array in Logos is a list of indices with their elements, and equal arrays
are equal lists only if these are ordered and have no element that is the same as elsewhere. Every
value in a model is like that. The proof that a node's value has its sort therefore also says that
it is [canonical](../verification/EremosProofs/Semantics.lean).

**Values.** An array in a model is an element for all indices, and a list of indices with others, in
the order of Logos. So the evaluator can read and write arrays as Logos does. An index sort with
finitely many values leaves no choice for the element everywhere else, which is the default of its
sort.

A cell gives each class of arrays the elements that are read from it. The search has asked for all
that writing passes on, so arrays that are related by it only have to agree on the element
everywhere else. With quantifiers that is the one that is read most often, as for functions. Always
taking the default does not end for `(forall ((i Int)) (= (select a i) 3))`.

**Arrays of a given model.** To find out whether a quantifier holds in a model, the search has to
know the elements of the arrays there. Two more axioms say what an array has at an index of the
list, and at all others. This showed three things that such a search needs:

- **Arrays that are equal in the cell can have different values in the model.** Then the search asks
  for their elements at an index where the values differ. If the elements are arrays too, it goes on
  inside them.
- **An instance for an array needs a term.** `∀ v, a ≠ store(b, i, v)` is refuted by the element of `a`
  at `i`, so an array that is written somewhere is [looked for](../Eremos/Cover/Project.lean) there.
  Otherwise the term is some array of the sort, with the elements written into it that the
  counterexample reads.
- **An index that has to differ from another** can be a term of the search only, so no assertion says
  that the two values are different. The search splits until they are.

Program verifiers for heaps write many such problems, with an array for each object. Of 3,000
development files from all logics, 75 are in ABV, ALIA and ANIA, and of these it solves 56 instead of
28 in 8 seconds.

**An instance can need two terms at once.** For `select(select(store(a, i, w), v[j]), u[j]) = c`, the
values `v[j] = i` and `u[j] = k` refute the model, where `w` has another element at `k`, but each of them
alone does not. Then the search counts the values of `v[j]` instead. Two ideas did not help. To replace
one element at a time by the value of a term, if that still gives a counterexample, gains 2 of 450 files
and loses 5. To search for the counterexample again, with values that terms of the problem have, solves
342 of 551 files, and so does the search without it. What helps is less: an instance only has the
elements that the counterexample reads, since others bring in numbers that mean nothing, and it prefers
terms of the problem to those of other instances.

**What is missing:** constant arrays, `((as const (Array Int Int)) 0)`, for which Logos has no term;
and the default of a datatype, without which a model has no arrays from a finite sort to a datatype.

### Milestone 5: finite sets

SMT-LIB has no theory of finite sets. The names and sorts of the operators are those of cvc5, and the
meaning is that of Logos, where a set is an array of Booleans with `false` everywhere else. So values of sets
are canonical for the same reason as arrays, and models use the same code.

**The search knows three facts about sets,** each an [axiom](../Eremos/Cover/Axioms.lean) with a proof:

- **Whether something is in the result of an operator** follows from whether it is in the arguments. This is
  asked for if it matters whether it is in a set that has the class of the result or of an argument. The
  element of `{y}` is in it.
- **Sets that are different** differ in an element, for which Logos has the same operator as for arrays.
- **A set has one element** if it is `{d}`, where `d` is an element in which it differs from the empty set.
  This only leads to an answer if the search also decides whether the set is empty.

`a ⊆ b` is read as `a ∩ b = a`, as in Logos, and all else needs no more facts. Membership is a function for
the closure and for triggers, as reading an array is.

**Order.** A set with two elements has a value only if the elements have an order, which has to be that of
Logos. So there is now one for [all sorts](../Eremos/Model.lean): for datatypes, the number of fields
decides, then the constructor, then the first field that differs. That also gives values to arrays whose
indices are datatypes, arrays or sets.

**Results.** Of the 95 regression tests of cvc5 with sets that use no other operators on them, 86 are solved in 10
seconds, and no answer is wrong. Five of the others need sorts or terms that Eremos does not read, such as datatypes
with parameters, and two an array from a finite sort to a datatype. Random formulas agree with cvc5, among them laws of sets and their opposites. Of 60 generated
problems with up to 40 sets, such as laws for long unions, chains of subsets and disjoint sets, all are solved in
less than a second each.

**What is missing:** the number of elements, complements, the set of all values, `set.filter`, `set.map`,
`set.fold` and relations, for which Logos has no terms. `set.choose` is left out on purpose. In Logos, the
element that is chosen from the empty set is the default value of its sort, so that
`(= (set.choose (as set.empty (Set Int))) 0)` is valid. Others leave it open.

### Milestone 5: strings

**What a string is to the checker.** A clause about strings only has two kinds of
[literals](../Eremos/Cover/TextAxioms.lean): that a sum of integer terms and lengths is not negative,
and that a Boolean term is true or false. So the engine for integers does all reasoning about lengths
and positions, and strings add three kinds of axioms, each with a
[proof](../verification/EremosProofs/Cover/TextAxioms.lean):

- **Meanings** say what an operator does in terms of lengths, parts and first occurrences. A
  `replace`, for example, is the string itself, or what is before the first occurrence, the new text
  and the rest.
- **Chains** follow one character from string to string: through an equation, into a side of `++`, or
  into a part. If it arrives where another character is, the positions or one of the equations are
  wrong. The clause has only what the chain used.
- **Lengths** come from regular expressions. All that is known of a string becomes one expression, and
  if that has no word between two lengths, the string has none of them. The expression can also give
  the parts of the string ranges of lengths. So one clause says that `x` cannot be longer than 40 if
  `x ++ y` starts with 40 characters that `x` allows and then has another one.

**The search chooses lengths first.** Then every string is a row of cells, and equal cells are found
by merging. What is left is a choice of characters, for which an automaton of derivatives says which
ones can still end in a word. It looks at short strings first. None of this is trusted: a conflict is
turned into the axiom that explains it, and a model is evaluated. If two strings that have to differ
get the same characters, it looks for others at the same lengths first.

**Long strings.** An attack on a regular expression needs a word such as `.+(…){5000}@`. An automaton
that reads it has to remember all the places where the repetition can have started. Two ideas avoid
that. The search first tries a word that is made of shortest words for the parts, which it can read off
the expression. The [evaluator](../Eremos/Regex.lean) first matches part by part, where each part takes
the first characters that it can. This finds exactly such words, and has a proof that it is never wrong.
Of 240 files of that family, 236 are solved with them, and 22 without.

**Where a part is** can be said from the front, from the end, or not at all. If a string has to match
`[2-9][a-c]+` and its last character is a digit, then this is wrong at each position from the front for another
reason, and the search would try one length after the other. From the end, one clause rules out all lengths. If a
part cannot be anywhere, the clause says so, and does not depend on the position. On held-out files of the
subfamily that needs this most (`add_binary`), 318 of 318 are solved instead of 275. Of 3,000 other held-out
files with strings, the same number is solved as before.

**Terms that always are the same.** `replace x x y` is `y`, `x ++ ""` is `x`, and `replace x "" y` is `y ++ x`. The
search would see that for one length after the other. An equation between the two terms says it for all lengths,
and makes other terms with these arguments equal. The same goes for the numerals of equal sums. Before a number
is taken apart into digits, the search looks for a conflict in all that is known of the string, such as a letter
in a numeral. Of 1,428 development files of `20190311-str-small-rw-Noetzli`, 1,378 are solved instead of 1,341
(cvc5: 1,415). Most of the others need that `replace` and `contains` can be moved past `++`.

**Strings that stand for a known number** are its digits with any zeros before them. So `str.to_int x = 6` and a
prefix `"11"` contradict each other for all lengths. This solves 3 of 639 development files that were chosen as
open, slow or random, and nothing more of 3,000 held-out files.

**Bounds for lengths.** An assumption can be wrong for a string of each length. For example, if `x` must have
two `W` and the search has assumed that no `W` comes after the first one, then it finds a longer `x` each time,
without a conflict. So once a constant is long in the solution of the simplex, the search starts again and first
assumes a bound for the lengths of all constants. The bound is 8, or twice the greatest length that a constant
has to have whatever is assumed. If it is refuted, it doubles. Of 3,000 held-out files with strings, 2,889 are
solved within 4 seconds instead of 2,870, one of the others is lost. An equation without a solution of any length
can take longer than without bounds. Two variants are worse: to bound only the constants that got long, since
others then grow instead, and to count those with a fixed length, since these can be long and say nothing of
the rest.

**Counting characters.** If the sides of an equation have the same terms, but their literals do not have a
character equally often, they are different. That also holds for beginnings or ends of both sides with the same
terms and equally long literals. So `x ++ "deb" ++ y ++ … = y ++ "bcd" ++ x ++ …` has no solution of any length.
Of 442 development files of `QF_SLIA/2018-Kepler`, 329 are solved instead of 218 (cvc5: 266), each in no time.

**Results.** At 5 seconds and 16 files at a time, on 3,000 held-out files that are drawn evenly from both
logics, where cvc5 runs in its safe mode:

| | Eremos | cvc5 | Only Eremos | Only cvc5 |
| --- | ---: | ---: | ---: | ---: |
| Files | 2,893 | 2,761 | 151 | 19 |
| Share | 96.4 % | 92.0 % | | |

The standard error of the difference is 0.4 % of all files. No answers contradict each other. Eremos leads
most in `redos_attack_detection` (78 files to 2) and `stringfuzz-lu` (45 to 3).

**What is missing:**

- Other equations that have no solution of any length. Eremos tries one length after the other, so it only
  answers `unsat` if something bounds them, or if characters can be counted.
- Looking for a long text in a longer one. The search in a sum of 2,500 strings with 150 characters takes
  quadratic time if both repeat one character, as in `sub-matching` in QF_S. The values of such sums are not
  computed from 20,000 characters on, because each part of the sum would have its own copy, which took 6 GB.
  If the reader nested sums to the right, the copies would be shared. That solves none of these files either, and
  loses 4 of 900 others.
- Axioms for `str.replace_re` and `str.replace_re_all`, which are in 98 and 97 files of SMT-LIB.
- Lengths with a remainder: `(bb)*` only has words of even length, but a clause can only rule out one
  range of lengths after the other.
- Of the 62 sampled files from `pcp-string`, `rna`, `transducer-plus`, `omark` and
  `negated-predicates`, Eremos solves two and cvc5 none. Most of these replace all occurrences many
  times in a row. The last family asks whether different words made from the same repeated pieces can be
  equal.

### Milestone 6: less time for each conflict

On problems with many conflicts, cvc5 makes about as many decisions as Eremos, but each took Eremos many
times as long. What helped:

- **A core for Booleans.** Truth values, gates and covers are numbers, and most covers are left alone
  because a member that holds is stored with the watch. Reading off a gate what explains it replaces
  trying to leave out facts.
- **Numbers instead of lists and sets.** The facts of a conflict are in a heap of numbers, applications of
  up to two arguments have one number as their key, and reasons on the trail are codes.
- **No large literals and no shifts to the left in programs that run often.** Lean reads a literal from
  `2 ^ 32` on from its digits each time that it is used, and shifts to the left always use large numbers.
  A name for the constant and a product avoid both. Powers of two are large numbers too, so they come from a
  table, which a theorem allows the compiler to use.
- **Potentials for differences.** The simplex took 70 % to 85 % of the time in difference logic. A bound
  that gets tighter now changes the potentials that depend on it, and nothing else.

A QF_UF problem with about 14,000 conflicts took 22.5 seconds, and now takes 5.2 (cvc5: 0.7).

What did not help:

- **Removing learned covers** that have facts from many levels and were not used for a while. On 38 hard
  problems with 15 seconds, the same number was solved, but it took 24 % more time. With 55 seconds, no
  more were solved either.
- **Restarts that are 2.5 times as frequent** solved some other problems, but not more.
- **A loop that also decides** what to do in a cell without conflicts. Its compiled code kept every old
  state, and problems with bit-vectors took gigabytes. A function that only decides returns first.
- **Potentials in problems with functions.** Terms have other values than in the simplex, so the search
  splits on other equations. That was no better on balance, so these problems use the simplex.

### Milestone 7: proof output

After `unsat`, Eremos can print a [proof](output.md#proofs) in
[Eunoia](https://github.com/cvc5/ethos/blob/main/user_manual.md), and Ethos checks it against the SMT-LIB file. The
rules are those of [Skepe](../proofs/eo/README.md), a calculus of Eremos's own. Numbers, functions,
quantifiers, datatypes, arrays, finite sets, bit-vectors, strings and all circuits have rules.

**What that adds to the theorems.** They start from the problem that the reader produces, and rely on Lean's
compiler. With `--reference`, Ethos reads the file itself, so an accepted proof depends on neither. It depends on
Ethos and on the signature instead. So this is a second check of an answer, and does not replace the first one.
The signature can get a theorem later: Logos compiles CPC from Eunoia to Lean, and the part of
its soundness proof that is about the checker
[does not depend on the calculus](https://github.com/cvc5/logos/blob/main/docs/modularity.md).

**From evidence to a proof.** The evidence is made for a checker with a state. It keeps a domain for each
term, so a step only names a rule or a learned cover, and the checker works out what follows. Ethos has no such
state, so each step has to say what it proves, and from what.
[`Explain`](../Eremos/Cover/Explain.lean) runs the evidence again, and finds out for each step which facts it used:

| Evidence | In Skepe |
| --- | --- |
| a fact, "the value of `t` is in the domain `D`" | a formula: `t`, `(not t)`, `(<= 5 t)`, a tester, `(= (extract 3 3 t) #b1)`. Sets of strings have no form yet |
| a cover | a disjunction of facts |
| `shrink r` | one `step` or a few, with the facts that the rule used as premises |
| `learn c hints` | `assume-push` for the opposite of each member, a `step` for each hint, and `step-pop` |
| `Reason.linear`, `real`, `product` | rules that add inequalities with weights, or multiply two of them |
| `Reason.equal` | steps along equations, and congruence |
| `Axiom` | instances and witnesses of quantifiers, and a rule for each axiom of a theory |
| a circuit | an equation of each term and its wires, which a program of the signature computes from those of its arguments |
| a learned clause | one step, with the clauses as premises that leave no wire open in turn |

**A sum is computed twice.** The checker cancels terms that Ethos prints in the same way, or does not. So `Explain`
computes each sum as the rule will, and prints `todo` if the rule would not accept it. Wrong steps are errors of
the program and not of the proof, and [random scripts](../scripts/README.md#proofs) find them.

**A bit-vector is a number, a sum and some bits.** Three small rules say most of what operators do. If `e` is the
same sum as `t` modulo `2 ^ w` and `0 <= e < 2 ^ w`, then `e` is the number of `t`, which covers `+`, `-`, `not`,
multiples and shifts in all directions. Concatenation, extraction and division by a number are quotients and
remainders of integers. And a bit of an operator follows from known bits of its arguments, which the signature
computes with a third value for a bit that is not known. What follows for an argument is shown by contradiction, so
no operator needs a rule for each direction. Other arguments become one of these: `x` is `~(~(x + y) + y)`, which gives
its bits from those of the sum, and `x | y` is `x + y` if the bits of `x & y` are all zero.

**A bit at a position that is a term** has a cover for each case, such as "`j < s`, or bit `j` of `x << s` is
bit `j - s` of `x`". All of these have the form `(or E L1 ... Ln)`, where `E` says what one bit is. A rule computes that bit
from the operator while it takes `L1 ... Ln` as false. To test the rules for positions and bit-vectors, z3 decided
for 24,000 random steps with 1 to 4 bits whether what they say holds. Ethos accepts 6,159 of these, which all hold, and
rejects all 11,568 that do not.

**A string is a length, and characters at positions.** `linear` takes the length of `x ++ y` as the sum of both
lengths, so lengths need no rules of their own. For each operator, there is one small rule for each thing that it
says, such as "if the index of `y` in `x` is not negative, then `y` ends in `x` if it starts there". The engine
refutes an equation of strings by following one character from a literal to another one where it would have to be a
different one. A proof does so with equations between terms `(str.substr x p 1)`, where `p` can be any sum.

**A regular expression is explored again.** The engine shows that an expression matches nothing with some lengths by
looking at all of its derivatives. Printing them would be long. So the rule `no_word` only names the expression and
the lengths, and a program of the signature looks at the partial derivatives itself. That takes Ethos 0.02 s in the
median, with the time for loading the signature.

**To test these rules,** a program writes random expressions and steps, and looks for strings and numbers for which
they are wrong. For 4,200 random expressions and strings, the signature says rightly whether they match. It accepts
1,357 right claims that nothing matches with lengths up to 5, and rejects 2,526 wrong ones. Of 16,400 random changes
of steps with the rules for strings, Ethos accepts 3,103, for which no wrong case is found, and rejects 7,321 for
which there is one. For the others no wrong case is found either, but no rule covers them.

The rules for quotients, products and sums of bit-vectors are tested in the same way. Of 28,000 random steps, Ethos
accepts 9,760, for which no wrong case is found, and rejects all 15,402 for which there is one. The cases are all
values of the bit-vectors, and some of the integers. To test the test, mistakes are put into a copy of the signature
on purpose, and it has to find them.

**A witness contains the formula that it comes from,** and that has the witnesses of the quantifiers further out. As a
tree, such a term grows exponentially with the depth. Ethos remembers what a program returns only for the same
arguments, so a program must not take a list of variables along into a witness. Instead, a witness is not allowed to
have free variables, and a program only asks for that.

**A circuit is built twice.** Naming each gate by a new variable would need a step for every gate of every operator.
Instead a wire is the formula that it computes, and the signature has a program for each operator that builds the same
circuit as Lean's `bv_decide` or as Eremos's own [circuits](../Eremos/Circuit). One step says what all wires of a
product are. If the two circuits differ in one gate, then Ethos rejects the step, so
[random scripts](../scripts/README.md#proofs) find a mistake in the program. A mistake in both would be another matter.
For
all arguments of 2, 3 and 4 bits, the programs compute what SMT-LIB says, which are 10,956 cases, and Ethos rejects
2,117 wrong results.

**The assertions need steps too.** The reader writes `=>`, `>` and others with fewer operators. Ethos compares an
`assume` with the assertion in the file. So the program reads the script again to print each assertion as it was, and
a proof starts with a step from that to the term that Eremos works with. The rule `read` computes this translation
again, which is what makes such a proof a check of the reader. `let` and `define-fun` need no steps, since Ethos
expands both in the file, the second with `--reference-define-fun=macro`.

**Proofs cost nothing if nobody asks for one.** The search does not know of them: the last event of the cover engine
has a function that works out the proof from the accepted evidence, and only the option `--proof` calls it.
On 88 verification conditions of Verus, solving takes 93 s in total without the option, as it did before there
were proofs.

**On these 88 files,** Ethos accepts all proofs as `correct`. Solving and printing take 1.4 s in the median, and Ethos
takes 0.5 s, and 4 s at most. A proof has 11,600 steps in the median and 127,000 at most, which are 1.3 and 16 MB. Of
112 files of SMT-LIB with bit-vectors and arrays, 58 are refuted in 10 s, and Ethos accepts all of these proofs as
`correct`. For one of them, with 66 MB, it needs 147 s. All 182 files that are refuted among 435 files with strings
have a complete proof as well.

**On files that the rules were not developed with,** 577 from all logics without floating point, Eremos refutes 299 in
6 s. Ethos accepts 297 of the proofs as `correct`, 293 of them in 6 s and the others in 15 s. One has a step without a
rule, and one script is among those that [Ethos cannot read](../proofs/eo/README.md#checking-a-proof). Of 19,676
refutations of random scripts that it can read, 19,655 have a complete proof. No step is wrong in any of these.

**Steps:**

| | Build | Done when |
| --- | --- | --- |
| **a. Explicit evidence** (done) | a pass over accepted evidence that notes which facts each step used, and drops the steps that nothing needs | Ethos gets no step that the contradiction does not need |
| **b. A small signature** (done) | Booleans, equality, functions, quantifiers and the reader's translation, and an option that prints proofs | Ethos accepts proofs of files with uninterpreted functions and quantifiers, in CI, with a pinned version |
| **c. Linear arithmetic** (done) | intervals, sums with weights, `div` and `mod` by numbers | the files above have proofs, with times of Ethos next to those of the solver |
| **d. Theories of data** (done) | datatypes, arrays, finite sets | random scripts about them have proofs |
| **e. Bit-vectors and circuits** (done) | bounds, sums and known bits of bit-vectors, gates, clauses | the circuit engine's refutations have proofs |
| **f. Strings** (done) | operators, characters at positions, regular expressions | random scripts and files with strings have proofs |
| **g. The rest** | bounds of real numbers from products, some bounds of bit-vectors, operators that replace what an expression matches | no step is left without a rule |
| **h. A theorem** | the signature compiled to Lean | its rules are proven in Logos's semantics |

A step without a rule yet is printed with one that is marked `:sorry`. Ethos then answers `incomplete` and not `correct`,
so every stage can print proofs for all files, and the share of such steps measures what is missing.

**Decided:**

- **Eremos has a calculus of its own, named Skepe**, in [`proofs/eo/`](../proofs/eo/README.md), next to the code that prints its
  steps, so that both change together.
- **The theory files are a copy of CPC's**, and are maintained separately. Terms start out the same as in CPC, and
  can change if a rule needs it. A change of what an operator means has to agree with Logos, or step h is lost.
- **Rules are free to differ from CPC's.** Those about domains and covers have no counterpart there. Instantiation,
  congruence and sums of inequalities do, and a rule can be copied where it fits. The Lean code still imports
  nothing of CPC.
- **Every rule says why it is sound in Logos's semantics.** That is what step h has to prove.

**Still open:**

- **What `sat` gets.** A model can be evaluated, but Ethos only checks that formulas follow. With quantifiers, the
  evidence is a refutation in the model, so it could be printed as a proof that the assertions follow from the
  definitions in the model. That can wait.

**Alternative:** one rule that runs the whole checker as a Eunoia program on the evidence as it is. Printing would be
easy, and a proof small. But the program would look up domains in lists, a failure would not say which step is wrong,
and the proof would explain nothing to a reader.

## Measuring success

- **Correctness:** the theorems, plus differential testing for the reader.
- **Orthogonality:** problems solved that cvc5, Z3 and Telos do not solve within
  the same limits. This matters more early on than total solved.
- **Coverage:** total solved, and the reason for each `unknown`.

`scripts/benchmark.py` has a fixed sample, and holds out a quarter of the files. Only
look at the totals for those.

**Compared with cvc5 over all of SMT-LIB in scope.** cvc5 runs in its safe mode, which only has the
features that it can prove and is as reliable as it gets. These are 2,000 held-out files, drawn evenly
from the 369,673 files of all logics without floating point, 16 at a time and with 20 seconds for each:

| | Files | Eremos | cvc5 | Only Eremos | Only cvc5 |
| --- | --- | --- | --- | --- | --- |
| All | 2,000 | 86.7 % | 79.7 % | 172 | 32 |
| Without strings | 1,394 | 82.3 % | 73.9 % | 148 | 31 |
| Strings | 606 | 96.9 % | 93.1 % | 24 | 1 |

The standard error of the difference is 0.7 % of all files, and no answers contradict each other. With 1
second, the two solve 80.8 % and 71.7 %, and with 5 seconds 85.2 % and 76.8 %. Eremos leads most in QF_NIA
(116 to 77 of 164), QF_LIA (66 to 49 of 75), QF_SLIA (474 to 453 of 477), ABV (17 to 0 of 27) and ALIA (14 to
2 of 20). cvc5 leads in QF_UFIDL (3 to 0 of 3), AUFDTLIRA (49 to 47 of 53) and UF (14 to 12 of 32).

**Compared with other solvers.** These are the same files, and for each solver only those in the logics that
it supports. The others may use 8 GB of memory, and Eremos 4 GB:

| | Files | It solves | Eremos solves | Only it | Only Eremos |
| --- | ---: | ---: | ---: | ---: | ---: |
| z3 5.5.0 | 2,000 | 1,747 | 1,734 | 78 | 65 |
| cvc5, default options | 2,000 | 1,611 | 1,734 | 32 | 155 |
| cvc5, safe mode | 2,000 | 1,594 | 1,734 | 32 | 172 |
| Yices 2.8.0 | 752 | 655 | 656 | 25 | 26 |
| Bitwuzla 0.11.1 | 388 | 372 | 352 | 23 | 3 |
| OpenSMT 2.9.2 | 185 | 150 | 165 | 3 | 18 |
| Vampire 5.1.2 | 498 | 322 | 382 | 18 | 78 |

z3 solves 87.4 % of all files, and Eremos 86.7 %, with a standard error of 0.6 % for the difference. No
answers contradict each other. 17 files are solved by Eremos alone, and 104 by some other solver but not by
Eremos. z3 leads most in QF_S (121 to 112 of 128), QF_NIA (119 to 116 of 164) and LRA (10 to 5 of 12, by a
version without the [game](#milestone-5-quantifiers-that-take-turns)). In QF_BV, Eremos solves 220 of 233
files, z3 221 and Bitwuzla 229. Eremos leads z3 in ALIA (14 to 7), QF_NRA (62 to 57 of 69), QF_LIA (66 to 62)
and UFLIA (39 to 36 of 48).

**cvc5 gains more from time.** Between 5 and 20 seconds, it solves 59 more of these files, and Eremos 30.
Its portfolio tries several strategies in turn, as in the competition. Of 800 held-out files without
strings, in proportion to the sizes of the logics, solved within these times, by a version of Eremos without
[milestone 6](#milestone-6-less-time-for-each-conflict) and the [engine for
circuits](#third-engine-circuits-and-clauses):

| | 1 s | 5 s | 20 s | 60 s |
| --- | --- | --- | --- | --- |
| Eremos | 567 | 607 | 625 | 632 |
| cvc5, safe mode | 536 | 590 | 611 | 621 |
| cvc5, safe mode, portfolio | 550 | 608 | 630 | 651 |
| cvc5 | 552 | 599 | 622 | 632 |
| cvc5, portfolio | 561 | 621 | 650 | 674 |

Eremos has three engines, but only one strategy for each of them.

**Other settings of the same search are not the answer.** Of 3,000 development files, 551 are not solved in
8 seconds. Twelve variations were tried on these for 5 seconds each: true as the first value of a term,
the last disjunct first, other restarts, decay, backjumping and numbers of instances. The best two solve
14 and 11 of the 551, and as defaults they lose as many files as they gain. Taking turns within 8 seconds
gives between 2,441 and 2,452 files, and one strategy alone 2,449. So a second way to search has to
differ in what it can prove, not in the order of its splits.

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

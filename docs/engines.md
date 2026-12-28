# How the engines work together

By default, Eremos tries **Repair, Cover, then Circuit**, one at a time. The first accepted `sat` or
`unsat` ends the search. Each engine gets the whole problem. Engines share code, but they never pass
learned facts or partial models to each other.

The [driver](../Eremos/Solve.lean) checks the sorts and [prepares the problem](../Eremos/Rewrite.lean)
once. For example, it recognizes a sum of weighted bits as the integer value of a bit-vector. All three
engines see the same graph of terms and assertions.

| Engine | How it searches | What it can return |
| --- | --- | --- |
| [Repair](../Eremos/Repair.lean) | Starts with values for the constants and changes one at a time to satisfy more assertions. | A candidate model |
| [Cover](../Eremos/Cover/Engine.lean) | Narrows the possible values of terms, splits into cases and learns which combinations of facts lead to a contradiction. | A candidate model, a certified model or a refutation |
| [Circuit](../Eremos/Circuit/Engine.lean) | Builds Boolean circuits and uses conflict-driven clause learning (CDCL) with theory reasoning. | A candidate model or a refutation |

## Follow one problem through the engines

Can an eight-bit word square to `#x03`? Every square is 0 or 1 modulo 4, so the answer is `unsat`.
A small step limit lets us see all three engines try. Run this from the repository root
after [building Eremos](../README.md#build).

```sh
.lake/build/bin/eremos -o strategy --steps 40 <<'EOF'
(declare-const x (_ BitVec 8))
(assert (= (bvmul x x) #x03))
(check-sat)
EOF
```

1. **Repair** returns `unknown` immediately. There is no integer constant to repair.
2. **Cover** tries first without adding terms and then with them. Both attempts reach the step limit.
3. **Circuit** builds a circuit for the multiplication and equality, refutes the clauses and checks
   the refutation. The trace shows `circuit check :accepted true` and the driver returns `unsat`.

Remove `--steps 40` and Cover finishes on its first attempt. Circuit gets no turn. To see Circuit
alone, use `--engine circuit`. The [trace and statistics guide](output.md) explains the events and
the counters that `--stats` sums over turns.

## How the scheduler divides the work

One **turn** is one call to an [engine](../Eremos/Engine.lean). A **round** gives each remaining engine
a turn in order, stopping as soon as one answers. **Each turn starts from scratch.** Learned clauses,
covers, quantifier instances, partial models and the state of the simplex stay within the turn that
produces them. An engine can keep deductions across its own internal restarts.

Consider a quantifier-free linear integer problem with integer constants and no function applications.
If all three engines keep reaching their limits, the driver gives them these step budgets by default.

| Round | Repair | Cover | Circuit |
| --- | ---: | ---: | ---: |
| 1 | 15,000,000 | 400,000 | 800,000,000 |
| 2 | 100,000,000 | 3,200,000 | 6,400,000,000 |
| 3 | — | 25,600,000 | 10,000,000,000 |
| Final turn | — | 10,000,000,000 | — |

Each engine counts work in its own units. `--steps N` sets the maximum budget the driver gives
**each call**. One turn leaves the next turn's budget intact. An engine can check its limit after
a batch of work or use the same limit for several attempts, so the trace can show more than `N` steps.

- Each new numbered round gives an engine eight times its previous budget, up to the smaller of
  `--steps` (10 billion by default) and the engine's `most`. Repair reaches its own ceiling in round 2.
- Circuit starts with 100 million steps if there are no integer or real terms, or if the problem applies
  an uninterpreted function. Otherwise it starts with 300 million for integer products with no literal factor
  and 800 million for the other problems it handles.
- After an inconclusive round, engines at their ceiling drop out. An engine can also return `hopeless`
  to decline further turns. If just one remains, the driver gives it the full `--steps` limit at once.
  If none remains, the answer is `unknown`.

The driver uses `handles` to decide whether to run numbered rounds at all. If at most one selected
engine handles the problem, the driver makes a single pass at the full limit. For example, on a
quantified problem the trace can show Repair declining, then Cover starting with the full budget.
With `--engine cover`, the driver calls only Cover.

## What the engines share

**Circuit reuses Cover's arithmetic and its checker.** Suppose Circuit's Boolean search makes three
comparisons true together, `x ≤ y`, `y ≤ z` and `z < x`. Its [arithmetic solver](../Eremos/Circuit/Numbers.lean)
uses `Cover.Bounds` to find the contradiction. Circuit learns the clause

```text
¬(x ≤ y) ∨ ¬(y ≤ z) ∨ ¬(z < x)
```

If the refutation needs this clause, the [clause checker](../Eremos/Circuit/Clauses.lean) replays the
arithmetic explanation with `Cover.replay`. All of this happens inside Circuit's turn, even when
running with `--engine circuit`.

**Cover handles quantifiers itself.** Its [search](../Eremos/Cover/Search.lean) can match patterns
against terms, look for counterexamples in a proposed model, or use a [game](../Eremos/Cover/Game.lean)
to choose instances in linear real arithmetic. Cover adds those instances to its own search. Even
when the instances contain only bit-vectors and Booleans, the driver never sends them to Circuit.

Cover also handles strings, sets, datatypes and nonlinear real arithmetic. Both Cover and Circuit
can reason about arrays. Circuit requires both the index and element sorts to be Booleans or
bit-vectors. Within its turn it [adds facts](../Eremos/Circuit/Refine.lean) when a proposed model
violates the rules for arrays or functions.

**Repair only looks for models.** It needs an integer constant and works with Booleans, integers and
bit-vectors. It declines problems with quantifiers or uninterpreted function applications. If its
search runs out of steps, Cover starts with the prepared problem and supplies its own values.

## How Eremos checks an answer

The driver calls `Claim.settle` after each turn. For a `candidate`, it evaluates the assertions in the
proposed model with [`Problem.holds`](../Eremos/Problem.lean). A failed check counts as `unknown`,
so another engine can try.
Cover can also establish `sat` by checking a certificate. For a quantified assertion it can prove
that no counterexample exists in the model.

For `unsat`, Cover checks its deduction steps. Circuit validates the theory clauses and uses Lean's
LRAT checker for the Boolean refutation. Each engine has its own
[soundness proof](../verification/EremosProofs/Correct.lean).
The driver needs no second engine to confirm the answer. The optional [printed proof](output.md#proofs)
is a separate step after `unsat`.

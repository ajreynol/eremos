# How the engines work together

By default, Eremos tries **Repair, Cover, then Circuit**, one at a time. The first accepted `sat` or
`unsat` ends the search. Each engine gets the whole problem. Engines share code, but they never pass
learned facts or partial models to each other.

The [driver](../Eremos/Solve.lean) checks the sorts and [prepares the problem](../Eremos/Rewrite.lean)
once. For example, it recognizes a sum of weighted bits as the integer value of a bit-vector. All three
engines see the same graph of terms and assertions.

```text
SMT-LIB → Reader → Prepared problem
                         │
                         ▼
                      Repair ──── accepted model ───────────► sat
                         │ no answer
                         ▼
                      Cover ───── accepted evidence ────────► sat or unsat
                         │ no answer
                         ▼
                      Circuit ─── accepted evidence ────────► sat or unsat
                         │ no answer
                         ▼
                 Any engines left? ── no ───────────────────► unknown
                         │ yes
                         ▼
              Next round or one final turn
```

The downward arrows show **control flow**. When Repair gives up, Cover gets the prepared problem
without any of Repair's guesses. Later rounds skip engines that have dropped out.

## Which engine handles what?

The table describes what each engine can try. A dash means the capability is unavailable.
For a mixed problem, an engine needs to handle the whole combination.

| Capability | [Repair](../Eremos/Repair.lean) | [Cover](../Eremos/Cover/Engine.lean) | [Circuit](../Eremos/Circuit/Engine.lean) |
| --- | --- | --- | --- |
| Search | Local changes to an assignment | Narrow domains, split cases and learn covers | Conflict-driven clause learning (CDCL) |
| Establish `sat` | Candidate model | Candidate model or checked certificate | Candidate model |
| Establish `unsat` | — | Checked refutation by covers | Theory clauses and an LRAT refutation |
| Booleans | With integers | Propagation and splitting | Boolean gates and clauses |
| Bit-vectors | With integers | Word-level bounds and known bits | Bit-blasting |
| Linear integer arithmetic | Yes | Yes | Yes |
| Nonlinear integer arithmetic | Yes | Yes | Product refinement and sums of products |
| Linear real arithmetic | — | Yes | Yes |
| Nonlinear real arithmetic | — | Yes, including some irrational models | — |
| Uninterpreted functions and sorts | — | Yes | Yes, for supported signatures |
| Arrays | — | Includes nested arrays | Boolean or bit-vector indices and elements |
| Datatypes | — | Yes | — |
| Strings and regular expressions | — | Yes | — |
| Finite sets | — | Yes | — |
| Quantifiers | — | Matching, model-based instances and games | — |

Repair needs at least one declared integer constant. It also declines a `distinct` constraint that
remains in the prepared graph. See [scope](../README.md#scope) for limits that apply to the solver
as a whole.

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

Circuit chooses its first budget by taking the first matching row.

| Problem | Initial Circuit budget |
| --- | ---: |
| No integer or real terms, or at least one uninterpreted function application | 100,000,000 |
| An integer product with no literal factor | 300,000,000 |
| Other supported problems | 800,000,000 |

Each new numbered round gives an engine eight times its previous budget, up to the smaller of
`--steps` (10 billion by default) and the engine's `most`. Engines at their ceiling drop out, as
Repair does after round 2 above. If just one remains, the driver gives it the full `--steps` limit
at once. If none remains, the answer is `unknown`.

The driver uses `handles` to decide whether to run numbered rounds at all. If at most one selected
engine handles the problem, the driver makes a single pass at the full limit. For example, on a
quantified problem the trace can show Repair declining, then Cover starting with the full budget.
With `--engine cover`, the driver calls only Cover.

## What the engines share

| Resource | Who uses it? |
| --- | --- |
| Prepared term graph and assertions | All three engines receive the same input. |
| Model evaluator | The driver checks candidates from all three engines. |
| Simplex, difference constraints and arithmetic explanations | Cover and Circuit use the same code with separate state. |
| Partial assignments, simplex tableau and equality classes | Each search keeps its own state. |
| Learned clauses, covers and quantifier instances | Only the turn that produces them can use them. |

### How Circuit uses Cover's arithmetic

Suppose Circuit's Boolean search assigns true to `x ≤ y`, `y ≤ z` and `z < x` together.
Its [arithmetic solver](../Eremos/Circuit/Numbers.lean) uses `Cover.Bounds` to find the contradiction.
The explanation gives Circuit a clause that rules out this combination in later branches.

```text
                Circuit's CDCL search ◄────────┐
                         │                     │
                         │ x ≤ y, y ≤ z, z < x │
                         ▼                     │
                    Cover.Bounds               │
                         │                     │
                         │ conflict            │ learned clause
                         ▼                     │
            ¬(x ≤ y) ∨ ¬(y ≤ z) ∨ ¬(z < x) ────┘
```

If the refutation needs this clause, the [clause checker](../Eremos/Circuit/Clauses.lean) replays the
arithmetic explanation with `Cover.replay`. All of this happens inside Circuit's turn, even when
running with `--engine circuit`. Circuit also [adds facts](../Eremos/Circuit/Refine.lean) when
a proposed model violates the rules for arrays or functions.

### How Cover handles quantifiers

Cover's [search](../Eremos/Cover/Search.lean) can generate instances in several ways. The arrows
show how three sources of instances feed the same search.

```text
   E-matching          Model-based search        Real arithmetic game
  Match patterns      Find a counterexample       Follow a strategy
        │                      │                        │
        └──────────────────────┼────────────────────────┘
                               ▼
                      Quantifier instances
                               │
                               ▼
                  Cover's ground reasoning
                 (equality, arithmetic, ...)
```

New ground terms can in turn trigger more matches. The [game](../Eremos/Cover/Game.lean) supplies
strategies for quantified linear real arithmetic. Even when the resulting instances contain only
bit-vectors and Booleans, Cover handles them itself. The driver never sends them to Circuit.

## How Eremos checks an answer

The driver calls `Claim.settle` after each turn.

| [Engine claim](../Eremos/Engine.lean) | What the driver does |
| --- | --- |
| `candidate` | Evaluates the assertions with [`Problem.holds`](../Eremos/Problem.lean). Returns `sat` on success and treats failure as `unknown`. |
| `sat` | Accepts the certified model. Cover can prove that no counterexample to a quantified assertion exists in the model. |
| `unsat` | Accepts the engine's refutation. |
| `unknown` | Tries the next engine. The current one can get a later turn. |
| `hopeless` | Tries the next engine and drops the current one from later rounds. |

For `unsat`, Cover checks its deduction steps. Circuit validates the theory clauses and uses Lean's
LRAT checker for the Boolean refutation. Each engine has its own
[soundness proof](../verification/EremosProofs/Correct.lean).
The driver needs no second engine to confirm the answer. The optional [printed proof](output.md#proofs)
is a separate step after `unsat`.

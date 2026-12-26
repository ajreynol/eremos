# Brainstorm

**Ideas for engines, with no assignment or commitment implied.** The
[plan](plan.md) holds what has been decided. An engine is any search paired with
evidence that Lean can check.

## How to maintain this page

Anyone, including an agent, may add an idea. Give it the next unused `X` number
and never reuse one. When an idea is adopted, move it to the plan and remove it
here. When it fails, record what was measured in the plan, and remove it here.

```
## X<N> — <the idea in a few words>

**Status:** proposed | exploring | deferred
**Idea:** what it does, and what evidence it returns.
**Why:** what it might solve that others do not.
**Open questions:** what could sink it.
**Revisit when:** the result or event that would make it worth starting.
```

## X1 — automata for integers and bit-vectors

**Status:** proposed
**Idea:** Represent the solutions of a formula over integers and bit-vectors as a
finite automaton that reads numbers digit by digit. The evidence is the
automaton, with a check that it accepts nothing.
**Why:** One representation covers linear arithmetic, bitwise operations and
quantifiers, which most solvers treat separately.
**Open questions:** Whether automata stay small enough on real problems, and what
to do with multiplication of two variables.
**Revisit when:** a sample shows which problems with quantifiers are left in `LIA` and `BV`.

## X2 — algebraic refutation

**Status:** proposed
**Idea:** Refute a system of polynomial constraints by finding an identity, such
as a sum of squares equal to -1. The evidence is the identity, which Lean checks
by expanding it.
**Why:** The search can be numeric and unverified, and the check is short.
**Open questions:** How to round numeric solutions to exact ones, and how large
the identities get.
**Revisit when:** possible now. Eremos checks sums of products of inequalities and squares, and finds them with
the simplex, one violated inequality at a time. This would find them all at once.

## X3 — decision diagrams over theory atoms

**Status:** proposed
**Idea:** Compile the Boolean structure of a formula into a decision diagram, and
remove the paths that the theories rule out. The evidence is a diagram with no
path to true.
**Why:** It shares work between cases that clause learning visits separately.
**Open questions:** Sensitivity to the order of the atoms, and size.
**Revisit when:** a family of problems shows that clause learning in the engine for circuits repeats work.

## X4 — small-model theorems proven once

**Status:** proposed
**Idea:** Prove in Lean that a satisfiable formula of some class has a model below
a computable size, then search only up to that size.
**Why:** The proof is done once, so an `unsat` answer needs no certificate.
**Open questions:** Which classes have bounds small enough to use.
**Revisit when:** possible now for functions and declared sorts, whose bound is linear in the number of terms.

## X5 — equality saturation

**Status:** proposed
**Idea:** Grow a graph of terms known to be equal until it proves a contradiction.
The evidence is a path of rewrites.
**Why:** It explores many rewrites at once without choosing an order.
**Open questions:** How to stop the graph growing, and how to handle
disequalities and case splits.
**Revisit when:** possible now. The graph of terms grows during the search and has classes of equal terms, but
only gets the terms that a deduction asks for.

## X7 — symmetry reduction

**Status:** proposed
**Idea:** Find permutations of a formula's symbols that leave it unchanged, and
search only one case of each symmetric group. The evidence is the permutation.
**Why:** It can remove an exponential factor, and any engine could use it.
**Evidence:** The 6,396 files of QF_UF about quasigroups are symmetric in the names of the elements.
There cvc5 needs about a third of the conflicts with its symmetry breaker, and half of the time.
**Open questions:** The cost of finding symmetries, and how often they occur elsewhere.
**Revisit when:** possible now. Conflicts have become much cheaper with the engine for circuits, and what is left
of these files are mostly finite models.

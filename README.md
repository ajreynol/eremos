# Eremos

Eremos is a new SMT solver, written in Lean and proven correct in Lean. A theorem
says that whenever it answers `sat` or `unsat`, the answer is right for the problem
it read, under the semantics of SMT-LIB defined by
[Logos](https://github.com/cvc5/logos).

That semantics is the only thing fixed. Eremos is not a port of an existing
solver, and its proofs need not follow an existing proof calculus. AI agents are
encouraged to devise their own algorithms, preferably ones that other solvers do
not use.

**Status: Eremos works end to end.** It reads SMT-LIB files with Booleans, integers, real numbers,
bit-vectors, arrays, finite sets, strings, datatypes, functions and quantifiers. With 20 seconds for a file, it solves
86.7 % of a sample of SMT-LIB without floating point, z3 87.4 %, and cvc5 79.7 % in its safe mode. The
[plan](docs/plan.md#measuring-success) has the comparison, also with more time and with other solvers, and
describes what comes next.

```console
$ cat squares.smt2
(declare-const x Int)
(declare-const y Int)
(assert (and (< 0 x y) (= (+ (* x x) (* y y)) 1000)))
(check-sat)
(get-model)
$ .lake/build/bin/eremos squares.smt2
sat
(
  (define-fun x () Int 10)
  (define-fun y () Int 30)
)
```

These are the [two theorems](verification/EremosProofs/Correct.lean), where
`p.toSmt` is the meaning of the problem `p` in Logos:

```lean
theorem solve_unsat (h : solve p limits = .unsat) : smt_satisfiability p.toSmt false
theorem solve_sat   (h : solve p limits = .sat m) : smt_satisfiability p.toSmt true
```

## Scope

**Today:** constants and functions over `Bool`, `Int`, `Real`, `String`, `(_ BitVec w)`, arrays,
declared sorts and datatypes without parameters, the Boolean operators, quantifiers with or without patterns,
constructors, selectors and testers, the operators on bit-vectors, integer arithmetic
including multiplication, `div` and `mod`, arithmetic with real numbers, `select`,
`store`, the operators on strings and regular expressions, `let`, `define-fun`, and incremental
commands such as `push` and `check-sat-assuming`. There are no constant arrays, since Logos has no
term for them. Finite sets are written as in cvc5: the sort `(Set T)`, `(as set.empty (Set T))`, and
`set.singleton`, `set.insert`, `set.union`, `set.inter`, `set.minus`, `set.member`, `set.subset`, `set.is_empty`
and `set.is_singleton`. A regular expression has to be known: it cannot contain a string that is not.

With quantifiers, a `sat` takes a model that Eremos can describe: a function has a table with
finitely many rows, and one value for everything else. `get-model` prints functions as such
tables, and values of a declared sort `U` as `(as @0 U)`, since SMT-LIB has no names for them.

A real constant can be a root of a polynomial, as `x * x = 2` needs. `get-model` then prints a term with
`witness`, the number between two others for which the polynomial is zero. The coefficients can be constants
that come before it in the model. Without functions and quantifiers, this finds many models, but not all:
`unknown` is also the answer if several equations have to be solved together.

Strings that no bound limits are searched from the shortest on, so an equation between them that has
no solution can take forever. `str.replace_re`, `str.replace_re_all`, `str.<` and `str.<=` are only
evaluated. Sequences of other sorts are out of scope to start.

On input outside its scope, Eremos answers `unknown` and prints the reason on
standard error.

## Build

You need [elan](https://github.com/leanprover/elan), which installs the Lean
version that [`lean-toolchain`](lean-toolchain) names.

```sh
lake build                       # the solver, in .lake/build/bin/eremos, and its tests
bash scripts/cache-mathlib.sh    # once: download Mathlib for the proofs
lake -d verification build       # the soundness proofs and their audit
```

`./install_eremos.sh` builds the solver and copies it to `~/bin`, or to a folder that it is given.
`bash scripts/run-ci.sh` runs the checks that CI runs.

By default, [Repair, Cover and Circuit take turns](docs/engines.md) on a problem. `--steps N` limits the work
per turn, and `--engine NAME` runs one engine alone. `-o strategy` prints which engines run and what their
parts do, and `--stats` prints statistics, such as the number of instances of quantifiers.
[Seeing what Eremos does](docs/output.md) explains both. `--proof FILE` writes a proof of the first `unsat`, which
[Ethos](https://github.com/cvc5/ethos) can [check](proofs/eo/README.md), and `--dump-proofs` prints one after each
`unsat`. With `--check-proofs`, `--stats` also counts the rules in the proofs. Use the limits of the shell for time and
memory. Lean reserves 1 GB of addresses for the stack of each of three threads, which is hardly used, so a
limit on addresses such as `ulimit -v` should be about 8 GB.

## What is trusted

An answer is as good as:

- **The reader and the command loop** ([`Sexp`](Eremos/Sexp.lean),
  [`Reader`](Eremos/Reader.lean), [`Script`](Eremos/Script.lean)). The theorems
  start from the problem they produce. They are not proven, but
  [compared with another solver](docs/maintenance.md#testing-the-reader) on random
  scripts.
- **The meaning of a problem**, [`Problem.toSmt`](verification/EremosProofs/Meaning.lean),
  which translates it to a Logos term in about 190 lines.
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
| [`Eremos/`](Eremos) | the solver, which depends only on Lean |
| [`verification/`](verification) | the soundness proofs and their audit, a separate Lake project that uses Mathlib |
| [`proofs/eo/`](proofs/eo/README.md) | Skepe, the calculus of the proofs that Eremos prints, as a signature in Eunoia |
| [`test/`](test) | tests that run while they compile, and tests of the calculus |
| [`scripts/`](scripts) | [source and certificate reports](scripts/README.md), checks of printed proofs, the Mathlib download, CI checks, runs on SMT-LIB files and comparison with another solver |

| Document | What it is for |
| --- | --- |
| [`docs/engines.md`](docs/engines.md) | how the three engines take turns, what they share and how an answer is checked |
| [`docs/plan.md`](docs/plan.md) | the design, the milestones and the decisions behind them |
| [`docs/output.md`](docs/output.md) | what the trace, the statistics and a proof say, next to those of other solvers |
| [`proofs/eo/README.md`](proofs/eo/README.md) | the calculus, and how to check a proof |
| [`docs/brainstorm.md`](docs/brainstorm.md) | ideas for engines that nobody has committed to |
| [`docs/maintenance.md`](docs/maintenance.md) | the rules for changing this repository, and how to add an engine |

## The name

*Eremos* (ἔρημος) is Greek for solitary, and for the desert: the place someone
goes to work things out alone. The solver starts away from the established ones,
and its answers are meant to stand without a second tool to vouch for them.

## Licence

Eremos is distributed under the [BSD 3-clause license](COPYING), as are Logos and Telos. The files in
`proofs/eo/theories/` started as a copy of files of cvc5, whose [license](licenses/cvc5-COPYING) is also BSD 3-clause.

## How this repository is maintained

This repository is part of the **Eunoia ecosystem** and follows its shared
repository policy, kept by [kanon](https://github.com/ajreynol/kanon) in
[`docs/policy.md`](https://github.com/ajreynol/kanon/blob/main/docs/policy.md).
CI checks it against policy contract 1. Eremos sets its own goals.

**AI agents write the code, the proofs and the documentation, and a person
directs the work.** That direction covers goals, scope and design decisions. It
does not include checking each algorithm or proof by hand. Lean checks the
proofs. Nothing checks the claims in the documentation about other projects, or
that an algorithm is a good one.

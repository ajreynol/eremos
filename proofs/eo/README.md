# Skepe, the calculus of Eremos's proofs

*Skepe* (σκέπη) is Greek for a cover, and for shelter. A proof in this calculus is made of covers: lists of
facts, one of which must hold. A refutation is a cover with nothing in it.

These files are a signature in [Eunoia](https://github.com/cvc5/ethos/blob/main/user_manual.md). With it,
[Ethos](https://github.com/cvc5/ethos) checks the proofs that Eremos prints after `unsat`.

| Path | What it holds |
| --- | --- |
| [`Skepe.eo`](Skepe.eo) | what a proof includes: all rules, and names for terms that SMT-LIB cannot write |
| [`rules/`](rules) | the rules, one file for each theory |
| [`programs/`](programs) | the programs that compute what a rule says |
| [`theories/`](theories) | sorts and operators, one file for each theory |

## Checking a proof

```sh
bash scripts/get-ethos.sh     # once: download and build Ethos in .ethos/
eremos --proof example.proof example.smt2
.ethos/ethos --include=proofs/eo/Skepe.eo --reference=example.smt2 --reference-define-fun=macro example.proof
```

- `correct` means that the assertions of `example.smt2` contradict each other. Ethos reads that file itself.
- `incomplete` means that a step has no rule yet. It is printed with the rule `todo`, which says anything and is
  marked `:sorry`. The first argument of such a step says what is missing.
- Everything else is an error in a step.

In a script that is only about real numbers, such as one with the logic `QF_LRA`, a numeral stands for a real number,
and Ethos needs the option `--normalize-num`.
[`scripts/check-proofs.py`](../../scripts/README.md#proofs) does all of this for many files.

**Ethos cannot read every script that Eremos can.** It does not know testers that are called `is-C`, which are written
`(_ is C)` in SMT-LIB 2.6, names from `:named` that are used later in the script, and arithmetic that mixes integers
and real numbers without `to_real`. The proof can be right then, but nothing compares it with the file.

## What a proof looks like

```console
$ cat example.smt2
(declare-fun f (Int) Int)
(assert (forall ((x Int)) (> (f x) x)))
(assert (= (f 3) 2))
(check-sat)
$ eremos --proof example.proof example.smt2
unsat
$ cat example.proof
(define @r0 () (@var "x" Int))
(assume @a0 (forall (@list @r0) (> (f @r0) @r0)))
(assume @a1 (= (f 3) 2))
(define @t0 () (@var "@v0" Int))
(define @t4 () (forall (@list (@var "@v0" Int)) (not (<= (f @t0) @t0))))
(define @t6 () (f 3))
(define @t9 () (<= @t6 2))
(define @t11 () (<= @t6 3))
(step @p0 @t4 :rule read :premises (@a0))
(step @p1 (= @t6 2) :rule read :premises (@a1))
(assume-push @p2 (not @t9))
(step @p3 false :rule linear :premises (@p2 @p1) :args ((@list 1 1)))
(step-pop @p4 (or @t9) :rule cover :premises (@p3) :args (@t9))
(step @p5 @t9 :rule exclude :premises (@p4))
(step @p6 (<= @t6 2) :rule linear_goal :premises (@p5) :args ((<= @t6 2) 1 (@list 1)))
(step @p7 (or (not @t4) (not @t11)) :rule instance :premises () :args (@t4 (@list 3)))
(step @p8 (not @t11) :rule exclude :premises (@p7 @p0))
(step @p9 (<= 4 @t6) :rule linear_goal :premises (@p8) :args ((<= 4 @t6) 1 (@list 1)))
(step @p10 false :rule clash :premises (@p6 @p9))
```

- **`@a0`, `@a1`** are the assertions as they are in the file, and `@p0`, `@p1` are what the reader makes of them. It
  writes `>` with `<=` and `not`, and gives the variables other names.
- **A fact** says something about one term: that it is true or false, at most or at least a number, built by a
  constructor, or equal to a bit-vector or string that is given.
- **A cover** is learned by assuming the opposite of each of its facts, until there is a contradiction.
- **`exclude`** leaves out the facts of a cover that conflict with something that is known.

## The rules

| File | What its rules say |
| --- | --- |
| [`Reading`](rules/Reading.eo) | what the reader makes of an assertion |
| [`Covers`](rules/Covers.eo) | how covers are learned and used, what facts say about each other, and `and` and `or` |
| [`Equality`](rules/Equality.eo) | paths of equations, congruence, a choice between two branches, `distinct` |
| [`Quantifiers`](rules/Quantifiers.eo) | an instance, and a term for which a quantifier is false if there is one |
| [`Linear`](rules/Linear.eo) | sums of inequalities with weights, over integers, real numbers and both |
| [`Integers`](rules/Integers.eo) | `div`, `mod` and `to_int` |
| [`Products`](rules/Products.eo) | products from bounds of their factors, squares, and polynomials that are the same |
| [`Datatypes`](rules/Datatypes.eo), [`Arrays`](rules/Arrays.eo), [`Sets`](rules/Sets.eo) | the axioms of these theories |
| [`Words`](rules/Words.eo) | bit-vectors as numbers, as sums modulo a power of two, and as bits, and operators whose arguments are given |

There are no rules yet for a bit whose position is a term, for the circuit engine, for bounds of real numbers that
come from their products with others, and for strings. Only `read` knows the operators on strings, and computes them
if their arguments are given. The
[plan](../../docs/plan.md#milestone-7-proof-output) says what comes next.

**Each rule has to be sound in the semantics of [Logos](https://github.com/cvc5/logos),** and has a note that says why
(`sound:`). Nobody has proven that yet. So a rule must not rely on more than what Logos says. For example, nothing is
known about a remainder by zero.

**A pattern does not check types.** A parameter `(a Int)` of a rule or a program also matches a real number, and
`(w (BitVec m))` a bit-vector of any width. Ethos only checks that the conclusion has a type. So a rule that is wrong
for another type has to compare `(eo::typeof a)`, and so does a program for bit-vectors of one width.

A step must not be printed with a rule that does not accept it. If the program cannot find out why something holds, it
prints `todo`, and lists what was assumed at that point.

## Where the theory files come from

They are a copy of files of CPC, the calculus in which cvc5 prints proofs, from
[revision `68ebcc2c`](https://github.com/cvc5/cvc5/tree/68ebcc2c1706e2b963ef0ef5c12bac7d330b4542/proofs/eo/cpc)
of cvc5 (2026-12-26), with `Arith.eo`, `Nary.eo` and `Utils.eo` in `programs/`, which they need.
[cvc5's license](../../licenses/cvc5-COPYING) applies to them.

**Eremos maintains its copy separately.** It may change in any way that its own rules need. Nothing compares it
with CPC, so somebody has to bring over a correction that is made there. So far there is one difference:

- `theories/Quantifiers.eo` includes `theories/Strings.eo`, because it uses the sort `String`. Every file loads on
  its own that way.

They declare every operator that the reader accepts, and some that it does not, such as those on tuples
and sequences. The rules are Eremos's own.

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

`--dump-proofs` prints the same text to standard output after each `unsat`, between a line `(` and a line `)`. Ethos
needs it without these two lines. It reads no scripts with `push` or several questions, so the reference for a proof
from such a script is one with only the assertions for its question.

In a script that is only about real numbers, such as one with the logic `QF_LRA`, a numeral stands for a real number,
and Ethos needs the option `--normalize-num`.
[`scripts/check-proofs.py`](../../scripts/README.md#proofs) does all of this for many files.

**Ethos cannot read every script that Eremos can.** It does not know testers that are called `is-C`, which are written
`(_ is C)` in SMT-LIB 2.6, names from `:named` that are used later in the script, and arithmetic that mixes integers
and real numbers without `to_real`. It also needs different names for a sort and for a constant or a constructor. The
proof can be right then, but nothing compares it with the file.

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

**The proof of a refutation by circuits** starts with the wires of each term, and ends with clauses about them:

```console
$ cat bits.smt2
(declare-const x (_ BitVec 2))
(declare-const y (_ BitVec 2))
(assert (= (bvand x y) #b01))
(assert (= (bvxor x y) #b11))
(check-sat)
$ eremos --engine circuit --proof bits.proof bits.smt2
unsat
$ cat bits.proof
(assume @a0 (= (bvand x y) #b01))
(assume @a1 (= (bvxor x y) #b11))
(define @t2 () (bvand x y))
(define @t4 () (= @t2 #b01))
(define @t5 () (bvxor x y))
(define @t7 () (= @t5 #b11))
(define @g1 () (= (extract 0 0 y) #b1))
(define @g2 () (= (extract 1 1 y) #b1))
(define @g3 () (= (extract 0 0 x) #b1))
(define @g4 () (= (extract 1 1 x) #b1))
(define @g5 () (@gate @g1 @g3))
(define @g6 () (@gate @g2 @g4))
(define @g7 () (@gate @g5 (not @g6)))
(define @g8 () (@gate (not @g1) (not @g3)))
(define @g9 () (@gate (not @g5) (not @g8)))
(define @g10 () (@gate (not @g2) (not @g4)))
(define @g11 () (@gate (not @g6) (not @g10)))
(define @g12 () (@gate @g9 @g11))
(step @p0 @t4 :rule read :premises (@a0))
(step @p1 @t7 :rule read :premises (@a1))
(step @p2 (= #b01 (@from_bools true false)) :rule circuit :premises () :args (#b01))
(step @p3 (= y (@from_bools @g1 @g2)) :rule inputs :premises () :args (y))
(step @p4 (= x (@from_bools @g3 @g4)) :rule inputs :premises () :args (x))
(step @p5 (= @t2 (@from_bools @g5 @g6)) :rule circuit :premises (@p4 @p3) :args (@t2))
(step @p6 (= @t4 @g7) :rule circuit :premises (@p5 @p2) :args (@t4))
(step @p7 (= #b11 (@from_bools true true)) :rule circuit :premises () :args (#b11))
(step @p8 (= @t5 (@from_bools @g9 @g11)) :rule circuit :premises (@p4 @p3) :args (@t5))
(step @p9 (= @t7 @g12) :rule circuit :premises (@p8 @p7) :args (@t7))
(step @p10 (or @g7) :rule wire :premises (@p0 @p6))
(step @p11 (or @g12) :rule wire :premises (@p1 @p9))
(step @p12 (or (not @g12) @g9) :rule gate :premises () :args ((or (not @g12) @g9)))
(step @p13 (or (not @g9) (not @g1) (not @g3)) :rule gate :premises () :args ((or (not @g9) (not @g1) (not @g3))))
(step @p14 (or (not @g7) @g5) :rule gate :premises () :args ((or (not @g7) @g5)))
(step @p15 (or (not @g5) @g1) :rule gate :premises () :args ((or (not @g5) @g1)))
(step @p16 (or (not @g5) @g3) :rule gate :premises () :args ((or (not @g5) @g3)))
(step @p17 (or @g5) :rule propagate :premises (@p10 @p14) :args ((or @g5)))
(step @p18 (or @g9) :rule propagate :premises (@p11 @p12) :args ((or @g9)))
(step @p19 (or @g1) :rule propagate :premises (@p17 @p15) :args ((or @g1)))
(step @p20 (or @g3) :rule propagate :premises (@p17 @p16) :args ((or @g3)))
(step @p21 (or (not @g1) (not @g3)) :rule propagate :premises (@p18 @p13) :args ((or (not @g1) (not @g3))))
(step @p22 (or (not @g3)) :rule propagate :premises (@p19 @p21) :args ((or (not @g3))))
(step @p23 false :rule propagate :premises (@p20 @p22) :args (false))
```

- **An equation `(= t W)`** says which wires a term has. Those of a bit-vector are `(@from_bools B0 B1 ...)`, the lowest
  one first. An integer has the wires of a bit-vector that is long enough, in two's complement.
- **A wire is a formula,** and a gate is a conjunction of two wires or their opposites. `@g3` and other names stand for
  gates, so a circuit can have many gates and a short proof. Every gate has its sides in one order, and simplifies if one
  of them is constant. So the program and the signature get the same circuit, and compare it by its name.
- **`gate`** gives the clauses of a gate, and **`propagate`** learns a clause from others: if it were false, then each
  of these would leave one wire, and the last one none.

## The rules

| File | What its rules say |
| --- | --- |
| [`Reading`](rules/Reading.eo) | what the reader makes of an assertion |
| [`Covers`](rules/Covers.eo) | how covers are learned and used, what facts say about each other, and `and` and `or` |
| [`Equality`](rules/Equality.eo) | paths of equations, congruence, a choice between two branches, `distinct` |
| [`Quantifiers`](rules/Quantifiers.eo) | an instance, and a term for which a quantifier is false if there is one |
| [`Linear`](rules/Linear.eo) | sums of inequalities with weights, over integers, real numbers and both |
| [`Integers`](rules/Integers.eo) | `div`, `mod` and `to_int` |
| [`Products`](rules/Products.eo) | products from bounds of their factors, squares, polynomials that are the same, and sums of products of inequalities |
| [`Datatypes`](rules/Datatypes.eo), [`Arrays`](rules/Arrays.eo), [`Sets`](rules/Sets.eo) | the axioms of these theories |
| [`Literals`](rules/Literals.eo) | operators on bit-vectors and strings whose arguments are given |
| [`Words`](rules/Words.eo) | bit-vectors as numbers, as sums modulo a power of two, and as bits, and sums of equations of them |
| [`Positions`](rules/Positions.eo) | a bit whose position is a term, and the positions of the lowest and the highest one |
| [`Strings`](rules/Strings.eo) | what the operators on strings say of lengths, parts, places, codes and numbers, and characters at a position |
| [`Regexes`](rules/Regexes.eo) | expressions that match a string, and ones that match nothing with some lengths |
| [`Circuits`](rules/Circuits.eo) | the wires of each operator, the clauses of gates, and what follows from clauses |

There are no rules yet for bounds of real numbers that come from their products with others, for some bounds of
bit-vectors, and for `str.indexof_re`, `str.replace_re` and `str.replace_re_all`. The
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
with CPC, so somebody has to bring over a correction that is made there. These are the differences:

- `theories/Quantifiers.eo` includes `theories/Strings.eo`, because it uses the sort `String`. Every file loads on
  its own that way.
- In `theories/Sets.eo`, `set.union`, `set.inter` and `set.minus` can have more than two arguments, as in cvc5's
  input language.

They declare every operator that the reader accepts, and some that it does not, such as those on tuples
and sequences. The rules are Eremos's own.

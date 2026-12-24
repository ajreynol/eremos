import Eremos.LinearReal
import Eremos.Polynomial

/-!
# Products of real numbers

An inequality between real numbers that are products of terms is one about polynomials. The product
of two such inequalities is an inequality again, and so is the square of any polynomial. A sum of
these that is a negative number shows that a cell is empty. For real numbers, that is all that
it can take: Stengle's Positivstellensatz says so.

A polynomial has integer coefficients here, after multiplying by a positive integer.
-/

namespace Eremos

namespace Polynomial

/-- Multiply by a number. -/
def times (k : Int) (x : Polynomial) : Polynomial :=
  if k = 0 then [] else x.map fun (m, a) => (m, k * a)

/-- The greatest common divisor of the coefficients. -/
def divisor (x : Polynomial) : Nat := x.foldl (fun g (_, a) => g.gcd a.natAbs) 0

/-- All terms stand for integers. -/
def isInteger (sorts : Array (Option Srt)) (x : Polynomial) : Bool :=
  x.all fun (m, _) => m.all fun i => (sorts.getD i none).any Srt.isNumber

end Polynomial

/-- `sum / den`, where `den` is positive. -/
structure Fraction where
  sum : Polynomial := []
  den : Nat := 1
deriving Repr, Inhabited, BEq, DecidableEq

namespace Fraction

/-- The polynomial that is just the term `i`. -/
def term (i : Nat) : Fraction := { sum := .term i }

def const (q : Rat) : Fraction := { sum := if q.num = 0 then [] else [([], q.num)], den := q.den }

/-- Divide by what the numbers have in common. -/
def reduce (x : Fraction) : Fraction :=
  if x.den = 1 then x
  else
    let g := x.den.gcd x.sum.divisor
    if g ≤ 1 then x
    else if x.den % g = 0 ∧ x.sum.all fun (_, a) => a % g == 0 then
      ⟨x.sum.map fun (m, a) => (m, a / g), x.den / g⟩
    else x

def add (x y : Fraction) : Fraction :=
  if x.den = y.den then ⟨x.sum.add y.sum, x.den⟩
  else reduce ⟨(x.sum.times y.den).add (y.sum.times x.den), x.den * y.den⟩

def mul (x y : Fraction) : Fraction := reduce ⟨x.sum.mul y.sum, x.den * y.den⟩

/-- A polynomial with more monomials than this is treated as a term of its own. -/
def maxTerms : Nat := 100

/-- The polynomial, or the term `i` if it is too long. -/
def orTerm (i : Nat) (x : Fraction) : Fraction :=
  if x.sum.length > maxTerms then .term i else x

end Fraction

/-- A node as a polynomial, given those of its arguments. Only `polynomial` says something about
integers. -/
def Node.fraction (sorts : Array (Option Srt)) (polynomial : Nat → Polynomial)
    (get : Nat → Fraction) (i : Nat) (n : Node) : Fraction :=
  let integer (a : Nat) : Fraction :=
    if (polynomial a).isInteger sorts then { sum := polynomial a } else .term i
  match n.op, n.args with
  | .real q, [] => .const q
  | .realAdd, [a, b] => ((get a).add (get b)).orTerm i
  | .realMul, [a, b] =>
    let (x, y) := (get a, get b)
    if x.sum.length * y.sum.length > 4 * Fraction.maxTerms then .term i else (x.mul y).orTerm i
  | .toReal, [a] => integer a
  | .add, [_, _] | .mul, [_, _] => integer i
  | _, _ => .term i

/-- Every node as a polynomial. -/
def Problem.fractions (p : Problem) (sorts : Array (Option Srt)) (polynomials : Array Polynomial) :
    Array Fraction :=
  Nat.fold p.nodes.size (init := Array.mkEmpty p.nodes.size) fun i _ done =>
    done.push (p.nodes[i].fraction sorts (fun a => polynomials.getD a (.term a))
      (fun a => done.getD a (.term a)) i)

/-- Put polynomials for the terms of an expression. -/
def Linear.substitute (get : Nat → Fraction) (x : Linear) : Fraction :=
  x.terms.foldl (init := .const x.const) fun sum (i, a) =>
    sum.add { get i with sum := (get i).sum.times a }

/-- A polynomial that is not negative, and not `0` either if `strict`. -/
structure Sign where
  sum : Polynomial := []
  strict : Bool := false
deriving Repr, Inhabited, BEq, DecidableEq

namespace Sign

/-- Add `w * y`. -/
def add (x : Sign) (w : Nat) (y : Sign) : Sign :=
  { sum := x.sum.add (y.sum.times w), strict := x.strict || (y.strict && w != 0) }

/-- There is no such polynomial. -/
def isFalse (x : Sign) : Bool :=
  match x.sum with
  | [] => x.strict
  | [([], a)] => a < 0
  | _ => false

end Sign

/-- An inequality between products of real numbers, if the domains imply it. `inequality` gives those
that are linear. -/
def signOf (sorts : Array (Option Srt)) (fraction : Nat → Fraction)
    (inequality : RealSource → Option Positive) : RealSource → Option Sign
  | .times s t => do
    let x ← signOf sorts fraction inequality s
    let y ← signOf sorts fraction inequality t
    return { sum := x.sum.mul y.sum, strict := x.strict && y.strict }
  | .square x =>
    let x := (x.substitute fraction).sum
    some { sum := x.mul x }
  | .cancel s t x => do
    let y ← signOf sorts fraction inequality s
    let z ← signOf sorts fraction inequality t
    if y.sum.add z.sum = [] then some { sum := y.sum.mul (x.substitute fraction).sum } else none
  | s => (inequality s).map fun x =>
    let x := x.round sorts
    { sum := (x.sum.substitute fraction).sum, strict := x.strict }

/-- Add inequalities with weights. -/
def combineSigns (sorts : Array (Option Srt)) (fraction : Nat → Fraction)
    (inequality : RealSource → Option Positive) (weights : List (Nat × RealSource)) : Sign :=
  weights.foldl (init := {}) fun sum (w, s) =>
    match signOf sorts fraction inequality s with
    | some x => sum.add w x
    | none => sum

end Eremos

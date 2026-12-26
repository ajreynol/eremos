import Eremos.Linear

/-!
# Linear arithmetic with real numbers

An inequality between real numbers can be multiplied by a positive integer, so that all of its
coefficients are integers. Then it is a `Linear` that is not negative, or that is positive. A sum
of these with positive weights is one too.

Terms can be integers here, which stand for their values among the real numbers. If all terms of
an inequality are integers, it can be rounded, and what `inequality` gives for integers can be used
here.
-/

namespace Eremos

/-- `sum / den`, where `den` is positive. -/
structure Quotient where
  sum : Linear := {}
  den : Nat := 1
deriving Repr, Inhabited, BEq, DecidableEq, Hashable

namespace Quotient

/-- The expression that is just the term `i`. -/
def term (i : Nat) : Quotient := { sum := .term i }

def const (q : Rat) : Quotient := { sum := { const := q.num }, den := q.den }

/-- Divide by what the numbers have in common. -/
def reduce (x : Quotient) : Quotient :=
  if x.den = 1 then x
  else
    let g := (x.den.gcd x.sum.const.natAbs).gcd x.sum.divisor
    if g ≤ 1 then x
    else if x.den % g = 0 ∧ x.sum.const % g = 0 ∧ x.sum.terms.all fun (_, a) => a % g == 0 then
      ⟨⟨x.sum.const / g, x.sum.terms.map fun (i, a) => (i, a / g)⟩, x.den / g⟩
    else x

def add (x y : Quotient) : Quotient :=
  if x.den = y.den then ⟨x.sum.add y.sum, x.den⟩
  else reduce ⟨(x.sum.scale y.den).add (y.sum.scale x.den), x.den * y.den⟩

def scale (q : Rat) (x : Quotient) : Quotient := reduce ⟨x.sum.scale q.num, x.den * q.den⟩

/-- The value, if there are no terms. -/
def const? (x : Quotient) : Option Rat :=
  if x.sum.terms.isEmpty then some (mkRat x.sum.const x.den) else none

/-- The expression, or the term `i` if it is too long. -/
def orTerm (i : Nat) (x : Quotient) : Quotient :=
  if x.sum.terms.length > maxTerms then .term i else x

end Quotient

/-- Values of this sort stand for integers. -/
def Srt.isNumber : Srt → Bool
  | .bool | .int | .word _ => true
  | _ => false

/-- All terms of an expression stand for integers. -/
def Linear.isInteger (sorts : Array (Option Srt)) (x : Linear) : Bool :=
  x.terms.all fun (i, _) => (sorts.getD i none).any Srt.isNumber

/-- A node as an expression, given those of its arguments. Only `linears` says something about
integers. -/
def Node.quotient (sorts : Array (Option Srt)) (linear : Nat → Linear) (get : Nat → Quotient)
    (i : Nat) (n : Node) : Quotient :=
  match n.op, n.args with
  | .real q, [] => .const q
  | .realAdd, [a, b] => ((get a).add (get b)).orTerm i
  | .realMul, [a, b] => match (get a).const?, (get b).const? with
    | some q, _ => (get b).scale q
    | _, some q => (get a).scale q
    | _, _ => .term i
  | .toReal, [a] => if (linear a).isInteger sorts then { sum := linear a } else .term i
  | _, _ => .term i

/-- Every node as an expression. -/
def Problem.quotients (p : Problem) (sorts : Array (Option Srt)) (linears : Array Linear) :
    Array Quotient :=
  Nat.fold p.nodes.size (init := Array.mkEmpty p.nodes.size) fun i _ done =>
    done.push (p.nodes[i].quotient sorts (fun a => linears.getD a (.term a))
      (fun a => done.getD a (.term a)) i)

/-- Where an inequality between real numbers comes from. -/
inductive RealSource where
  /-- An inequality between integers. -/
  | integer (s : Source)
  /-- The domain of a node has an end, an upper one if `upper`. -/
  | bound (node : Nat) (l : Limit) (upper : Bool)
  /-- What a node's operator says about its arguments. It can say two things: an upper and
  a lower bound. -/
  | relation (node : Nat) (upper : Bool)
  /-- A product with one argument, the first if `first`, that has the value `k`. Or a quotient by
  `k`. -/
  | multiple (node : Nat) (k : Rat) (first upper : Bool)
  /-- `a ≤ b`, because the links say that these terms are equal. -/
  | equal (links : List Link) (a b : Nat)
  /-- `x * y ≥ 0` for what two other sources say, `x ≥ 0` and `y ≥ 0`. This and the next two are about
  products of terms, which `Eremos/Products.lean` knows. -/
  | times (s t : RealSource)
  /-- `x * x ≥ 0`. -/
  | square (x : Linear)
  /-- `y * x ≥ 0`, because two other sources say `y ≥ 0` and `-y ≥ 0`. -/
  | cancel (s t : RealSource) (x : Linear)
deriving Repr, Inhabited, BEq, DecidableEq, Hashable

/-- An expression that is not negative, and not `0` either if `strict`. -/
structure Positive where
  sum : Linear := {}
  strict : Bool := false
deriving Repr, Inhabited, BEq, DecidableEq

namespace Positive

/-- `x ≤ y`, or `x < y`. -/
def between (x y : Quotient) (strict : Bool := false) : Positive :=
  { sum := (y.add (x.scale (-1))).sum, strict }

/-- `x ≤ y` if `upper`, and `y ≤ x` if not. -/
def compare (upper : Bool) (x y : Quotient) (strict : Bool := false) : Positive :=
  if upper then between x y strict else between y x strict

/-- Round the constant, if all terms are integers. -/
def round (sorts : Array (Option Srt)) (x : Positive) : Positive :=
  if x.sum.isInteger sorts then
    { sum := (if x.strict then x.sum.add { const := -1 } else x.sum).tighten }
  else x

/-- Add `w * y`. -/
def add (x : Positive) (w : Nat) (y : Positive) : Positive :=
  { sum := x.sum.add (y.sum.scale w), strict := x.strict || (y.strict && w != 0) }

/-- There is no such expression. -/
def isFalse (x : Positive) : Bool :=
  x.sum.terms.isEmpty && (x.sum.const < 0 || (x.strict && x.sum.const == 0))

end Positive

/-- An inequality between real numbers, if the domains imply it. -/
def realInequality (p : Problem) (sorts : Array (Option Srt)) (linears : Array Linear)
    (quotients : Array Quotient) (get : Nat → Dom) (s : RealSource) : Option Positive :=
  let quotient (a : Nat) : Quotient := quotients.getD a (.term a)
  match s with
  | .integer s =>
    (inequality p sorts linears get s).bind fun x =>
      if x.isInteger sorts then some { sum := x } else none
  | .bound i l upper => match get i with
    | .real S =>
      if S.within l upper then some (.compare upper (quotient i) (.const l.value) l.strict) else none
    | _ => none
  | .relation i upper => match p.nodes[i]? with
    | some ⟨.realLe, [a, b]⟩ =>
      if (get i).itv.isTrue then some (.between (quotient a) (quotient b))
      else if (get i).itv.isFalse then some (.between (quotient b) (quotient a) true)
      else none
    | some ⟨.eq, [a, b]⟩ =>
      if (get i).itv.isTrue then some (.compare upper (quotient a) (quotient b)) else none
    | some ⟨.ite, [c, a, b]⟩ =>
      if (get c).itv.isTrue then some (.compare upper (quotient i) (quotient a))
      else if (get c).itv.isFalse then some (.compare upper (quotient i) (quotient b))
      else none
    | some ⟨.realAdd, [a, b]⟩ => some (.compare upper (quotient i) ((quotient a).add (quotient b)))
    | some ⟨.floor, [a]⟩ =>
      if upper then some (.between (.term i) (quotient a))
      else some (.between (quotient a) ((Quotient.term i).add (.const 1)) true)
    | _ => none
  | .multiple i k first upper => match p.nodes[i]? with
    | some ⟨.realMul, [a, b]⟩ =>
      let (x, y) := if first then (a, b) else (b, a)
      if (get x).span.point? = some k then
        some (.compare upper (quotient i) ((quotient y).scale k))
      else none
    | some ⟨.realDiv, [a, b]⟩ =>
      if k ≠ 0 ∧ (get b).span.point? = some k then
        some (.compare upper (quotient a) ((quotient i).scale k))
      else none
    | _ => none
  | .equal ls a b =>
    if (links p sorts get ls).same a b then some (.between (quotient a) (quotient b)) else none
  | .times .. | .square _ | .cancel .. => none

/-- Add inequalities with weights. -/
def combineReal (p : Problem) (sorts : Array (Option Srt)) (linears : Array Linear)
    (quotients : Array Quotient) (get : Nat → Dom) (weights : List (Nat × RealSource)) : Positive :=
  weights.foldl (init := {}) fun sum (w, s) =>
    match realInequality p sorts linears quotients get s with
    | some x => sum.add w (x.round sorts)
    | none => sum

end Eremos

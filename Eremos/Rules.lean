import Eremos.Dom
import Eremos.WordRules

/-!
# What an operator implies

`implied` says what the domains of a node and its arguments imply about each other.
It is all that the covering engine knows about an operator. An operator without a
rule is not reasoned about, which is sound.

Every rule should be monotone: with smaller domains, it should still imply what it
did before. The engine replays rules after generalizing what it learned, and a rule
that then says less makes it lose an answer, though never give a wrong one.
-/

namespace Eremos

/-- The domain that has a value, and no other one of the sort if that can be said. -/
def Val.dom : Val → Option Dom
  | .bool b => some (.bool b)
  | .int n => some (.num (.point n))
  | .word _ x => some (.num (.point x.toNat))
  | .real q => some (.real (.point q))
  | .text s => some (.text (.only s))
  | .element _ _ | .array _ _ | .updated .. | .set _ => none
  | .built d c _ => some (.oneOf d.size (2 ^ c))

/-- What it implies that node `i` is `a / k`. -/
def impliedDiv (get : Nat → Itv) (i a : Nat) (k : Int) : List (Nat × Itv) :=
  given (k != 0)
    [(i, (get a).div k), (a, ((get i).scale k).add ⟨some 0, some (k.natAbs - 1)⟩)]

/-- What it implies that node `i` is `a % k`. -/
def impliedMod (get : Nat → Itv) (i a : Nat) (k : Int) : List (Nat × Itv) :=
  given (k != 0) ([(i, ⟨some 0, some (k.natAbs - 1)⟩)] ++
    match (get a).point? with
    | some n => [(i, .point (n % k))]
    | none => [])

/-- What an operator on Booleans and integers implies, in terms of intervals. -/
def impliedNum (get : Nat → Itv) (i : Nat) : Op → List Nat → List (Nat × Itv)
  | .bool b, [] => [(i, .point (if b then 1 else 0))]
  | .int n, [] => [(i, .point n)]
  | .not, [a] => [(i, (Itv.point 1).sub (get a)), (a, (Itv.point 1).sub (get i))]
  | .and, [a, b] =>
    let (r, x, y) := (get i, get a, get b)
    given r.isTrue [(a, .point 1), (b, .point 1)] ++
      given (x.isFalse || y.isFalse) [(i, .point 0)] ++
      given x.isTrue [(i, y), (b, r)] ++ given y.isTrue [(i, x), (a, r)]
  | .or, [a, b] =>
    let (r, x, y) := (get i, get a, get b)
    given r.isFalse [(a, .point 0), (b, .point 0)] ++
      given (x.isTrue || y.isTrue) [(i, .point 1)] ++
      given x.isFalse [(i, y), (b, r)] ++ given y.isFalse [(i, x), (a, r)]
  | .add, [a, b] =>
    let (r, x, y) := (get i, get a, get b)
    [(i, x.add y), (a, r.sub y), (b, r.sub x)]
  | .mul, [a, b] =>
    let (r, x, y) := (get i, get a, get b)
    let byConstant (d : Itv) (c : Nat) := match d.point? with
      | some k => given (k != 0) [(c, r.unscale k)]
      | none => []
    [(i, x.mul y)] ++ given (a == b) [(i, .atLeast 0)] ++ byConstant x b ++ byConstant y a
  | .le, [a, b] =>
    let (r, x, y) := (get i, get a, get b)
    given r.isTrue [(a, ⟨none, y.hi⟩), (b, ⟨x.lo, none⟩)] ++
      given r.isFalse [(a, ⟨y.lo.map (· + 1), none⟩), (b, ⟨none, x.hi.map (· - 1)⟩)] ++
      given (x.sub y).isFalse [(i, .point 1)] ++ given (x.sub y).isTrue [(i, .point 0)]
  | .div k, [a] => impliedDiv get i a k
  | .mod k, [a] => impliedMod get i a k
  | .quotient, [a, b] =>
    let (x, y) := (get a, get b)
    (match y.point? with
      | some k => impliedDiv get i a k
      | none => []) ++
      given (y.isTrue && x.lo.any (0 ≤ ·)) [(i, ⟨some 0, x.hi⟩)]
  | .remainder, [a, b] =>
    let (x, y) := (get a, get b)
    (match y.point? with
      | some k => impliedMod get i a k
      | none => []) ++
      given y.isTrue [(i, ⟨some 0, y.hi.map (· - 1)⟩)] ++
      given (y.isTrue && x.lo.any (0 ≤ ·)) [(i, ⟨none, x.hi⟩)]
  | .wordLt, [a, b] =>
    let (r, x, y) := (get i, get a, get b)
    given r.isTrue [(a, ⟨none, y.hi.map (· - 1)⟩), (b, ⟨x.lo.map (· + 1), none⟩)] ++
      given r.isFalse [(a, ⟨y.lo, none⟩), (b, ⟨none, x.hi⟩)] ++
      given (y.sub x).isTrue [(i, .point 1)] ++ given (y.sub x).isFalse [(i, .point 0)]
  | .wordToInt, [a] => [(i, get a), (a, get i)]
  | _, _ => []

/-- What an operator on real numbers implies. -/
def impliedReal (get : Nat → Dom) (i : Nat) : Op → List Nat → List (Nat × Dom)
  | .real q, [] => [(i, .real (.point q))]
  | .realAdd, [a, b] =>
    let (r, x, y) := ((get i).span, (get a).span, (get b).span)
    [(i, .real (x.add y)), (a, .real (r.add (y.scale (-1)))), (b, .real (r.add (x.scale (-1))))]
  | .realMul, [a, b] =>
    let (r, x, y) := ((get i).span, (get a).span, (get b).span)
    -- If the product is not `0`, then neither are the factors.
    let other (d : Span) (c : Nat) (e : Span) : List (Nat × Dom) :=
      let d := if r.isPositive || r.isNegative then d.inter (d.without 0) else d
      given (r.isPositive || r.isNegative) [(c, .real (e.without 0))] ++
        given (d.isPositive || d.isNegative) [(c, .real (r.mul d.inverse))]
    if a = b then [(i, .real ((x.mul x).inter ⟨some { value := 0 }, none⟩)), (a, .real (r.ofSquare x))]
    else [(i, .real (x.mul y))] ++ other x b y ++ other y a x
  | .realLe, [a, b] =>
    let (r, x, y) := ((get i).itv, (get a).span, (get b).span)
    given r.isTrue [(a, .real ⟨none, y.hi⟩), (b, .real ⟨x.lo, none⟩)] ++
      given r.isFalse
        [(a, .real ⟨y.lo.map .open, none⟩), (b, .real ⟨none, x.hi.map .open⟩)] ++
      given (x.atMost y) [(i, .bool true)] ++ given (y.lessThan x) [(i, .bool false)]
  | .realDiv, [a, b] => match (get b).span.point? with
    | some k => given (k != 0)
      [(i, .real ((get a).span.scale k⁻¹)), (a, .real ((get i).span.scale k))]
    | none => []
  | .toReal, [a] => [(i, .real (.ofItv (get a).itv)), (a, .num (get i).span.integers)]
  | .floor, [a] =>
    [(i, .num (get a).span.floors),
      (a, .real ⟨(get i).itv.lo.map fun (l : Int) => { value := l },
        (get i).itv.hi.map fun (h : Int) => ⟨h + 1, true⟩⟩)]
  | _, _ => []

/-- What two equal or different real numbers imply. -/
def impliedRealEq (r : Itv) (a b : Nat) (S T : Span) : List (Nat × Dom) :=
  let differ (d : Span) (c : Nat) (e : Span) := match d.point? with
    | some q => given r.isFalse [(c, .real (e.without q))]
    | none => []
  differ S b T ++ differ T a S

/-- What two equal or different strings imply. -/
def impliedTextEq (r : Itv) (a b : Nat) (x y : Dom) : List (Nat × Dom) :=
  let differ (d : Dom) (c : Nat) := match d.text? with
    | some s => given r.isFalse [(c, .text (.except [s]))]
    | none => []
  differ x b ++ differ y a

/-- The only value of a term of this sort, if it is a string or an integer. -/
def Dom.value? (d : Dom) : Srt → Option Val
  | .string => d.text?.map .text
  | .int => d.point?.map .int
  | _ => none

/-- The numbers that an operator on strings can have as its value. -/
def TextOp.range : TextOp → Itv
  | length => .atLeast 0
  | toCode => ⟨some (-1), some Text.maxChar⟩
  | indexOf | toInt | indexIn _ => .atLeast (-1)
  | _ => .top

/-- The longest string that is computed from others. Each part of a sum of strings has its own copy, so that a
sum of thousands could take gigabytes. -/
def maxImplied : Nat := 20000

/-- What an operator on strings implies: its value, if those of all arguments are known. -/
def impliedText (get : Nat → Dom) (i : Nat) (f : TextOp) (args : List Nat) : List (Nat × Dom) :=
  given (f.result == .int) [(i, .num f.range)] ++
    match (args.zip f.params).mapM fun (a, s) => (get a).value? s with
    | some vs => if maxImplied < f.bound vs then [] else match (f.eval vs).bind Val.dom with
      | some d => [(i, d)]
      | none => []
    | none => []

/-- What the operator of node `i` implies about it and its arguments. -/
def impliedByOp (get : Nat → Dom) (i : Nat) (n : Node) : List (Nat × Dom) :=
  match n.op, n.args with
  -- Operators on any sort use domains, and not intervals.
  | .eq, [a, b] =>
    let (r, x, y) := ((get i).itv, get a, get b)
    let differ (d : Dom) (c : Nat) (e : Dom) := match d.point? with
      | some k => given r.isFalse [(c, e.without k)]
      | none => []
    given r.isTrue [(a, y), (b, x)] ++ given (x.meet y).isEmpty [(i, .bool false)] ++
      given (x.samePoint y) [(i, .bool true)] ++ differ x b y ++ differ y a x ++
      match x, y with
      | .real S, .real T => impliedRealEq r a b S T
      | .text _, .text _ => impliedTextEq r a b x y
      | _, _ => []
  | .ite, [c, a, b] =>
    let (r, t, x, y) := (get i, (get c).itv, get a, get b)
    given t.isTrue [(i, x), (a, r)] ++ given t.isFalse [(i, y), (b, r)] ++
      given (r.meet x).isEmpty [(c, .bool false)] ++
      given (r.meet y).isEmpty [(c, .bool true)] ++ [(i, x.join y)]
  | .construct d c, _ => [(i, .oneOf d.size (2 ^ c))]
  | .test d c, [a] =>
    let r := (get i).itv
    given r.isTrue [(a, .oneOf d.size (2 ^ c))] ++
      match get a with
      | .oneOf n s =>
        given r.isFalse [(a, .oneOf n (Bits.diff s (2 ^ c)))] ++
          given (!s.testBit c) [(i, .bool false)] ++ given (s == 2 ^ c) [(i, .bool true)]
      | _ => []
  | .text f, args => impliedText get i f args
  | op, args =>
    impliedReal get i op args ++
      ((impliedNum (fun j => (get j).itv) i op args).map (fun (j, I) => (j, .num I)) ++
        impliedWord get i op args)

/-- What the node with index `i` implies about itself and its arguments. -/
def implied (get : Nat → Dom) (i : Nat) (n : Node) : List (Nat × Dom) :=
  impliedByOp get i n ++ given ((get i).bits.zeros != 0) [(i, (get i).reduce)]

end Eremos

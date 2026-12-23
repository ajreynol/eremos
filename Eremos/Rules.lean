import Eremos.Dom
import Eremos.Problem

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

/-- The facts if the condition holds, and none otherwise. -/
@[inline] def given (c : Bool) (facts : List α) : List α := if c then facts else []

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
  | .div k, [a] =>
    given (k != 0)
      [(i, (get a).div k), (a, ((get i).scale k).add ⟨some 0, some (k.natAbs - 1)⟩)]
  | .mod k, [a] =>
    given (k != 0) ([(i, ⟨some 0, some (k.natAbs - 1)⟩)] ++
      match (get a).point? with
      | some n => [(i, .point (n % k))]
      | none => [])
  | _, _ => []

/-- What the node with index `i` implies about itself and its arguments. -/
def implied (get : Nat → Dom) (i : Nat) (n : Node) : List (Nat × Dom) :=
  match n.op, n.args with
  -- Operators on any sort use domains, and not intervals.
  | .eq, [a, b] =>
    let (r, x, y) := ((get i).itv, get a, get b)
    let differ (d : Dom) (c : Nat) (e : Dom) := match d.point? with
      | some k => given r.isFalse [(c, e.without k)]
      | none => []
    given r.isTrue [(a, y), (b, x)] ++ given (x.meet y).isEmpty [(i, .bool false)] ++
      given (x.point?.isSome && x.point? == y.point?) [(i, .bool true)] ++
      differ x b y ++ differ y a x
  | .ite, [c, a, b] =>
    let (r, t, x, y) := (get i, (get c).itv, get a, get b)
    given t.isTrue [(i, x), (a, r)] ++ given t.isFalse [(i, y), (b, r)] ++
      given (r.meet x).isEmpty [(c, .bool false)] ++
      given (r.meet y).isEmpty [(c, .bool true)] ++ [(i, x.join y)]
  | op, args => (impliedNum (fun j => (get j).itv) i op args).map fun (j, I) => (j, .num I)

end Eremos

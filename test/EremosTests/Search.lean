import Eremos.Cover.Search
import Eremos.Script

/-! Tests for how the search with covers chooses instances, values and splits. None of this can make an answer
wrong, but it can make the search miss it. -/

namespace Eremos.Cover.SearchTests

/-! ## Comparisons of integers -/

def bounds : List (Option Int) := [none, some 0, some 1, some 2]

/-- Small intervals that are not empty. -/
def intervals : List Itv :=
  bounds.flatMap fun lo => (bounds.map (⟨lo, ·⟩)).filter fun I => !(Dom.num I).isEmpty

/-- Whether the rule for a comparison says anything new. -/
def saysMore (n : Node) (r : UInt8) (x y : Dom) : Bool :=
  let get (t : Nat) : Dom := match t with
    | 0 => x
    | 1 => y
    | _ => if r == isOpen then .num ⟨some 0, some 1⟩ else .bool (r == isTrue)
  (impliedByOp get 2 n).any fun (t, d) => !(get t).subset d

/-- The short test says the same as the rule. -/
def isRight (n : Node) (isEq : Bool) : Bool :=
  [isFalse, isTrue, isOpen].all fun r => intervals.all fun I => intervals.all fun J =>
    Gate.isSettled r isEq (.num I) (.num J) == !saysMore n r (.num I) (.num J)

#guard isRight ⟨.le, [0, 1]⟩ false
#guard isRight ⟨.eq, [0, 1]⟩ true
#guard !Gate.isSettled isTrue false .any (.num .top)

/-! ## Constants with a definition -/

/-- `0` is `x`, `1` is `y`, `2` is `f y`, `3` is `x = f y` and `4` is `p`. -/
def nodes : List Node := [⟨.const "x" .int, []⟩, ⟨.const "y" .int, []⟩, ⟨.apply "f" [.int] .int, [1]⟩,
  ⟨.eq, [0, 2]⟩, ⟨.const "p" .bool, []⟩]

/-- The constants with a definition if `more` is added and the last node is asserted. -/
def defined (more : List Node) : List (Nat × Nat) :=
  let all := nodes ++ more
  let p : Problem := { nodes := all.toArray, asserts := #[all.length - 1] }
  (definitionsOf p (Graph.ofProblem p).sorts).toList.mergeSort fun a b => a.1 ≤ b.1

#guard defined [⟨.or, [3, 4]⟩] == [(0, 2)]
#guard defined [⟨.and, [3, 4]⟩, ⟨.not, [5]⟩] == []
-- As the condition of an implication whose negation is asserted, but only in one case.
#guard defined [⟨.not, [3]⟩, ⟨.or, [5, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 4]⟩] == [(0, 2)]
-- It always holds, so all terms with it are equal anyway.
#guard defined [⟨.and, [3, 4]⟩] == []
#guard defined [⟨.not, [3]⟩, ⟨.and, [5, 4]⟩, ⟨.not, [6]⟩, ⟨.not, [7]⟩] == []
-- There are two for `x`, but one for `y`. Then a condition, and one that leads back.
#guard defined [⟨.eq, [0, 1]⟩, ⟨.or, [3, 5]⟩] == [(1, 0)]
#guard defined [⟨.ite, [3, 4, 4]⟩] == []
#guard defined [⟨.apply "g" [.int] .int, [0]⟩, ⟨.eq, [1, 5]⟩, ⟨.or, [3, 6]⟩] == [(0, 2)]

/-- `f x`, `f (f y)` and `y` with the definition of `x`. -/
def expandedTerms : List Nat × Graph :=
  let p : Problem := { nodes := nodes.toArray.push ⟨.apply "f" [.int] .int, [0]⟩, asserts := #[] }
  (expandTerms 0 [5, 0, 1]).run { Graph.ofProblem p with definitions := {(0, 2)} }

#guard expandedTerms.1 == [6, 2, 1]
#guard expandedTerms.2.nodes[6]! == ⟨.apply "f" [.int] .int, [2]⟩

/-! ## Values that are different where they can be -/

/-- Three variables, the sum of the first two, and these bounds. -/
def simplex (all : List (Nat × Int × Int)) : Simplex := Id.run do
  let mut s : Simplex := {}
  for _ in [0:3] do s := s.addVar.2
  s := (s.addRow [(0, 1), (1, 1)]).2
  for (v, lo, hi) in all do
    s := (s.setBound v true { value := lo }).setBound v false { value := hi }
  return s

/-- The new value of the variable `v`, if it has to be different from `0` to `2`, and whether all bounds
hold. -/
def moved (s : Simplex) (v : Nat) (fixed : Nat → Bool := fun _ => false) : Option (Rat × Bool) :=
  let a : Arithmetic := { varOf := .ofList [(0, 0), (1, 1), (2, 2), (3, 3)] }
  (moveAway a s fixed (.term v) s.value[v]! (.ofList [0, 1, 2]) 0 2).map fun (x, s) =>
    (x, s.value[v]! == x && s.value[3]! == s.value[0]! + s.value[1]! &&
      (List.range 4).all fun v => !s.outOfBounds v)

#guard moved (simplex []) 0 == some (3, true)
#guard moved (simplex [(2, 0, 9)]) 2 == some (3, true)
#guard moved (simplex [(2, -5, 1)]) 2 == some (-1, true)
#guard moved (simplex [(2, 0, 2)]) 2 == none
-- The sum has bounds as well, or is what has to move.
#guard moved (simplex [(0, -9, 9), (3, -4, 1)]) 0 == some (-1, true)
#guard moved (simplex [(0, 0, 9), (1, 0, 9)]) 3 == some (3, true)
#guard moved (simplex [(3, 0, 0)]) 0 == some (3, false) || moved (simplex [(3, 0, 0)]) 0 == none
#guard moved (simplex []) 0 (· == 3) == none

/-! ## Splits that are not next to each other -/

#guard farther .top (.num (.atMost 100)) 0 1000000 == .num (.atMost 100)
#guard farther .top (.num (.atMost 100)) (maxNear + 5) 1000000 == .num (.atMost 68)
#guard farther (.atLeast 90) (.num (.atMost 100)) (maxNear + 5) 1000000 == .num (.atMost 95)
#guard farther (.atMost 101) (.num (.atLeast 100)) (maxNear + 5) 1000000 == .num (.atLeast 101)
#guard farther .top (.num (.atLeast 100)) (maxNear + 30) 1000 == .num (.atLeast 100)

/-! ## Covers of terms that are not followed -/

/-- The integers `x` and `y`, one of which is at least `5`. In a cell where `x` is less, but is not followed any
more, look at the covers. Returns whether something follows, then the bounds of `y` with it, and those of `y`
when the search goes back without it. -/
def left : Bool × Dom × Dom :=
  let p : Problem := { nodes := #[⟨.const "x" .int, []⟩, ⟨.const "y" .int, []⟩], asserts := #[] }
  let cover : Cover := [(0, .num (.atLeast 5)), (1, .num (.atLeast 5))]
  let ctx : Context := { problem := { p with nodes := #[] }, added := 2, rich := false }
  let (ctx, s) := Search.extend {} ctx (Graph.ofProblem p) 0 #[(cover, default)] #[] #[]
  let look : SearchM Bool := do
    saturate
    modify fun s => { s with changes := s.changes.set! 0 10, changed := #[0] }
    guess 0 (.num (.atMost 4))
    saturate
    followCovers
  let (follows, s) := (look.run ctx).run s
  let y (after : SearchM Unit) : Dom := ((after.run ctx).run s).2.doms[1]!
  (follows, y saturate, y (do backtrack 0; saturate))

#guard left == (true, .num (.atLeast 5), .num .top)

/-! ## Answers in few steps -/

def answer (rest : String) (steps : Nat) : List String :=
  Script.output ("(declare-sort P 0) (declare-fun I (Int) P) (declare-fun U (P) Int)
    (declare-fun f (P) Int) (declare-fun g (P) Int) (declare-const n Int) (declare-const t Int)
    (declare-const q Bool)
    (assert (forall ((x Int)) (! (= (U (I x)) x) :pattern ((I x)))))" ++ rest ++ "(check-sat)")
    { steps, engine := some "cover" }

-- What is known of `f` at `n - 1` follows from a term that only the other case has.
#guard answer "(assert (forall ((x P)) (! (and (= (f x) (g x)) (<= 0 (f x))) :pattern ((f x)))))
  (assert (or (and q (= t (- n 1)) (< (f (I t)) 0)) (and (not q) (< (g (I (- n 1))) 0))))" 20000 == ["unsat"]

/-- Terms that can be any numbers, of which only the first two have to be equal. -/
def free (count : Nat) : String :=
  let term (k : Nat) := s!"(g (I (+ n {2 * k})))"
  "(assert (= (f (I n)) (f (I t)))) (assert (= (g (I n)) (g (I (+ n 2)))))" ++
    String.join ((List.range count).map fun k => s!"(assert (<= 0 {term k} 1000)) (assert (< 0 (f (I {term k}))))")

#guard answer (free 12 ++ "(assert (distinct (f (I (g (I n)))) (f (I (g (I (+ n 2)))))))") 100000 == ["unsat"]

/-- Whether a fact about integers follows for `0 < n`. No other engine knows the quantifier. -/
def isFact (fact : String) (steps : Nat := 100000) : Bool :=
  answer s!"(assert (< 0 n)) (assert (not {fact}))" steps == ["unsat"]

-- This needs the product of `n` and the quotient by `2`, which nothing else has.
#guard isFact "(= (div t (* n 2)) (div (div t n) 2))"
-- The remainder is divided again, and `n * 2` is a multiple of `n`.
#guard isFact "(= (div (mod t (* n 2)) n) (mod (div t n) 2))"
#guard !isFact "(= (div (mod t (* n 2)) n) (mod (div t n) 3))"

end Eremos.Cover.SearchTests

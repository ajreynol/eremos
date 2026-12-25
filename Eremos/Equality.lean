import Eremos.Dom
import Eremos.Problem

/-!
# Equal terms

Equations and congruence say that terms are equal: if `a = b`, then `f a = f b`. So do
the constructors of a datatype, whose arguments can be read off from what they build. A
derivation is a list of links, each of which merges two classes of equal terms. This
file checks derivations. `Eremos/Cover/Classes.lean` finds them.
-/

namespace Eremos

/-- Why two terms are equal in a cell. -/
inductive Link where
  /-- The equation with this index is true. -/
  | equation (e : Nat)
  /-- The condition of the `ite` with this index is known, so it equals a branch. -/
  | branch (i : Nat)
  /-- Two terms of one sort have the same single value. -/
  | value (a b : Nat)
  /-- The same operator is applied to arguments that are equal by earlier links. -/
  | congruence (a b : Nat)
  /-- Two equations, or products of integers, whose arguments are equal by earlier links in the
  other order. -/
  | swapped (a b : Nat)
  /-- The selector `i` is applied to a term that equals `k`, an application of its
  constructor. So it equals an argument of that. -/
  | field (i k : Nat)
  /-- The arguments with this index of two applications of a constructor that are equal. -/
  | argument (a b index : Nat)
deriving Repr, Inhabited, DecidableEq, Hashable

/-- What follows from links. -/
inductive Goal where
  /-- Two terms are equal, so each is in the domain of the other. -/
  | same (a b : Nat)
  /-- The equation with this index is true. -/
  | equation (e : Nat)
  /-- The arguments `i` and `j` of the `distinct` with index `d` are equal, so it is false. -/
  | clash (d i j : Nat)
  /-- The sides of the equation `e` equal the arguments `i` and `j` of the `distinct` with index
  `d`, which is true. So the equation is false. -/
  | apart (e d i j : Nat)
  /-- Each of these terms is built by a constructor, and its argument with this index equals the
  next one. That of the last equals the first. No value contains itself, so the cell is empty. -/
  | cycle (terms : List (Nat × Nat))
deriving Repr, Inhabited, DecidableEq

/-- Classes of equal terms. A term that has a parent equals it. -/
abbrev Parents := Std.HashMap Nat Nat

namespace Parents

/-- Follow the parents of a term, but not more than `fuel` of them. -/
def find (c : Parents) (fuel a : Nat) : Nat :=
  match fuel with
  | 0 => a
  | n + 1 => match c[a]? with
    | some b => find c n b
    | none => a

/-- Whether the terms are known to be equal. -/
def same (c : Parents) (a b : Nat) : Bool := a == b || c.find c.size a == c.find c.size b

def merge (c : Parents) (a b : Nat) : Parents :=
  let (a, b) := (c.find c.size a, c.find c.size b)
  if a == b then c else c.insert a b

end Parents

/-- The terms that a link says are equal, if it holds in the cell. `sorts` is `p.sorts`. -/
def Link.pair (p : Problem) (sorts : Array (Option Srt)) (get : Nat → Dom) (c : Parents) :
    Link → Option (Nat × Nat)
  | .equation e => match p.nodes[e]? with
    | some ⟨.eq, [a, b]⟩ => if (get e).itv.isTrue then some (a, b) else none
    | _ => none
  | .branch i => match p.nodes[i]? with
    | some ⟨.ite, [t, a, b]⟩ =>
      if (get t).itv.isTrue then some (i, a) else if (get t).itv.isFalse then some (i, b) else none
    | _ => none
  | .value a b =>
    if (get a).samePoint (get b) ∧ (sorts.getD a none).isSome ∧
      sorts.getD a none = sorts.getD b none then some (a, b) else none
  | .congruence a b => match p.nodes[a]?, p.nodes[b]? with
    | some m, some n =>
      if m.op = n.op ∧ m.op.binds = none ∧ m.args.length = n.args.length ∧
        (m.args.zip n.args).all fun (x, y) => c.same x y then some (a, b) else none
    | _, _ => none
  | .swapped a b => match p.nodes[a]?, p.nodes[b]? with
    | some ⟨.mul, [x, y]⟩, some ⟨.mul, [z, w]⟩ | some ⟨.eq, [x, y]⟩, some ⟨.eq, [z, w]⟩ =>
      if c.same x w ∧ c.same y z then some (a, b) else none
    | _, _ => none
  | .field i k => match p.nodes[i]?, p.nodes[k]? with
    | some ⟨.select d n j, [x]⟩, some ⟨.construct e m, args⟩ =>
      if d = e ∧ n = m ∧ c.same x k then args[j]?.map (i, ·) else none
    | _, _ => none
  | .argument a b j => match p.nodes[a]?, p.nodes[b]? with
    | some ⟨.construct d n, xs⟩, some ⟨.construct e m, ys⟩ =>
      if d = e ∧ n = m ∧ c.same a b then do return (← xs[j]?, ← ys[j]?) else none
    | _, _ => none

/-- Merge the classes that the links say are equal. Links that do not hold are left out. -/
def links (p : Problem) (sorts : Array (Option Srt)) (get : Nat → Dom) (ls : List Link) : Parents :=
  ls.foldl (init := {}) fun c l =>
    match l.pair p sorts get c with
    | some (a, b) => c.merge a b
    | none => c

/-- Whether each term is built by a constructor from the next one, and the last from `first`. The
number with each term is the index of the argument. -/
def Parents.descends (c : Parents) (p : Problem) (first : Nat) : List (Nat × Nat) → Bool
  | [] => false
  | (k, j) :: rest =>
    match p.nodes[k]? with
    | some ⟨.construct .., args⟩ =>
      (args[j]?).any (c.same · ((rest.head?.map (·.1)).getD first)) &&
        (rest.isEmpty || c.descends p first rest)
    | _ => false

/-- What a goal implies about a cell, if it follows. -/
def Goal.implied (p : Problem) (get : Nat → Dom) (c : Parents) : Goal → List (Nat × Dom)
  | .same a b => if c.same a b then [(a, get b), (b, get a)] else []
  | .equation e => match p.nodes[e]? with
    | some ⟨.eq, [a, b]⟩ => if c.same a b then [(e, .bool true)] else []
    | _ => []
  | .clash d i j => match p.nodes[d]? with
    | some ⟨.distinct, args⟩ => match args[i]?, args[j]? with
      | some x, some y => if i ≠ j ∧ c.same x y then [(d, .bool false)] else []
      | _, _ => []
    | _ => []
  | .apart e d i j => match p.nodes[e]?, p.nodes[d]? with
    | some ⟨.eq, [a, b]⟩, some ⟨.distinct, args⟩ => match args[i]?, args[j]? with
      | some x, some y =>
        if i ≠ j ∧ (get d).itv.isTrue ∧ c.same a x ∧ c.same b y then [(e, .bool false)] else []
      | _, _ => []
    | _, _ => []
  | .cycle terms =>
    let first := (terms.head?.map (·.1)).getD 0
    if c.descends p first terms then [(first, .empty)] else []

end Eremos

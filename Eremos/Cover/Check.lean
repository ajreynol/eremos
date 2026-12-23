import Eremos.Cover.Axioms
import Eremos.Equality
import Eremos.Rules

/-!
# Checking a refutation

A *cell* gives every term a domain, and stands for the models in which each term's
value is in its domain. A refutation shows that the cell in which all assertions are
true has no model.

It is a list of steps. A step shrinks that cell by a reason, or adds a *cover*: a list of
terms with domains, such that in every model at least one of the terms has a value in its
domain. A cover can be an axiom (`Eremos/Cover/Axioms.lean`), or it is learned. To check a
learned one, assume the opposite and apply the reasons given as hints until a domain is
empty. A cover that has been added is itself a reason from then on.

`verification/EremosProofs/Cover/Check.lean` proves that `check` accepts nothing
but refutations. How the steps are found is up to `Eremos/Cover/Search.lean`.
-/

namespace Eremos.Cover

/-- Why a cell can be shrunk. -/
inductive Reason where
  /-- The rule for the node with this index. -/
  | node (i : Nat)
  /-- The learned cover with this number. -/
  | cover (j : Nat)
  /-- A sum of inequalities, each with a weight. -/
  | linear (weights : List (Nat × Source))
  /-- Equations and congruence. -/
  | equal (links : List Link) (goal : Goal)
deriving Repr, Inhabited, BEq

inductive Step where
  | shrink (r : Reason)
  | learn (c : Cover) (hints : List Reason)
  /-- Add an axiom. -/
  | assume (c : Cover) (a : Axiom)
deriving Repr, Inhabited

/-- What a cover implies: a contradiction if every domain is ruled out, and the
remaining one if all but one are. -/
def impliedByCover (get : Nat → Dom) (c : Cover) : List (Nat × Dom) :=
  match c.filter fun (t, d) => !((get t).meet d).isEmpty with
  | [] => [(0, .empty)]
  | [l] => [l]
  | _ => []

/-- What a reason implies about a cell. `sorts` is `p.sorts` and `linears` is `p.linears`. -/
def deduce (p : Problem) (sorts : Array (Option Srt)) (linears : Array Linear)
    (covers : Array Cover) (get : Nat → Dom) : Reason → List (Nat × Dom)
  | .node i => match p.nodes[i]? with
    | some n => implied get i n
    | none => []
  | .cover j => match covers[j]? with
    | some c => impliedByCover get c
    | none => []
  | .linear weights => (combine p sorts linears get weights).tighten.implied get
  | .equal ls goal => goal.implied p get (links p sorts get ls)

/-- The domains of the terms by their sorts alone. -/
def domOfSort : Option Srt → Dom
  | some .bool => .num ⟨some 0, some 1⟩
  | some .int => .num .top
  | some (.word w) => .num ⟨some 0, some (2 ^ w - 1 : Nat)⟩ ⟨0, 2 ^ w⟩
  | some (.datatype d) => .oneOf d.size (Bits.mask d.size)
  | some (.declared _) | none => .any

/-- The cell that every step so far leads to. -/
structure Root where
  doms : Array Dom
  /-- Some domain is empty. -/
  empty : Bool := false

namespace Root

def get (c : Root) (i : Nat) : Dom := c.doms.getD i .any

def meet (c : Root) (i : Nat) (d : Dom) : Root :=
  let new := (c.get i).meet d
  { doms := c.doms.setIfInBounds i new, empty := c.empty || new.isEmpty }

end Root

/-- The cell in which the assertions are true. -/
def initial (p : Problem) : Root :=
  p.asserts.foldl (fun c a => c.meet a (.bool true)) { doms := p.sorts.map domOfSort }

/-- A cell inside the root, which stores only what differs. -/
structure Cell where
  root : Root
  changed : Std.HashMap Nat Dom := {}
  empty : Bool := false

namespace Cell

def get (c : Cell) (i : Nat) : Dom := (c.changed[i]?).getD (c.root.get i)

def meet (c : Cell) (i : Nat) (d : Dom) : Cell :=
  let new := (c.get i).meet d
  { c with changed := c.changed.insert i new, empty := c.empty || new.isEmpty }

end Cell

structure State where
  root : Root
  covers : Array Cover := #[]

/-- Assume that no term has a value in its domain. -/
def assume (root : Root) (c : Cover) : Cell :=
  c.foldl (fun cell (t, d) => cell.meet t ((cell.get t).complement d)) { root, empty := root.empty }

/-- Shrink a cell by the reasons, until it is empty. -/
def replay (p : Problem) (sorts : Array (Option Srt)) (linears : Array Linear)
    (covers : Array Cover) : List Reason → Cell → Cell
  | [], c => c
  | r :: rs, c =>
    if c.empty then c
    else replay p sorts linears covers rs
      ((deduce p sorts linears covers c.get r).foldl (fun c (t, d) => c.meet t d) c)

def step (p : Problem) (t : Tables) (index : Index) (s : State) : Step → Option State
  | .shrink r =>
    let facts := deduce p t.sorts t.linears s.covers s.root.get r
    let { root, covers } := s
    some { root := facts.foldl (fun c (t, d) => c.meet t d) root, covers }
  | .learn c hints =>
    if (replay p t.sorts t.linears s.covers hints (assume s.root c)).empty then
      some { s with covers := s.covers.push c }
    else none
  | .assume c a =>
    if c ∈ a.covers p t index then some { s with covers := s.covers.push c } else none

/-- Whether the steps refute the problem. It does not matter whether `index` is right. -/
def check (p : Problem) (index : Index) (steps : Array Step) : Bool :=
  match steps.foldlM (step p p.tables index) { root := initial p } with
  | some s => s.root.empty
  | none => false

end Eremos.Cover

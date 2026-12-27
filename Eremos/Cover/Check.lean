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

**A refutation can also show that a quantifier holds.** Say that some assertion is false, and use
axioms about one model. If that is refuted, all assertions hold in this model. A `Certificate` is
such a refutation.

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
  /-- A sum of inequalities between real numbers that is false. -/
  | real (weights : List (Nat × RealSource))
  /-- A sum of products of inequalities between real numbers that is false. -/
  | product (weights : List (Nat × RealSource))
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

/-- What a reason implies about a cell. `t` is `p.tables`. -/
def deduce (p : Problem) (t : Tables) (covers : Array Cover) (get : Nat → Dom) :
    Reason → List (Nat × Dom)
  | .node i => match p.nodes[i]? with
    | some n => implied get i n
    | none => []
  | .cover j => match covers[j]? with
    | some c => impliedByCover get c
    | none => []
  | .linear weights => (combine p t.sorts t.linears get weights).tighten.implied get
  | .real weights =>
    if (combineReal p t.sorts t.linears t.quotients get weights).isFalse then [(0, .empty)] else []
  | .product weights =>
    let inequality := realInequality p t.sorts t.linears t.quotients get
    let fraction (a : Nat) : Fraction := t.fractions.get.getD a (.term a)
    if (combineSigns t.sorts fraction inequality weights).isFalse then [(0, .empty)] else []
  | .equal ls goal => goal.implied p get (links p t.sorts get ls)

/-- The domains of the terms by their sorts alone. -/
def domOfSort : Option Srt → Dom
  | some .bool => .num ⟨some 0, some 1⟩
  | some .int => .num .top
  | some (.word w) => .num ⟨some 0, some (2 ^ w - 1 : Nat)⟩ ⟨0, 2 ^ w⟩
  | some (.datatype d) => .oneOf d.size (Bits.mask d.size)
  | some .real => .real .top
  | some .string => .text .top
  | some (.declared _) | some (.array ..) | some (.set _) | none => .any

/-- The cell that every step so far leads to. -/
structure Root where
  doms : Array Dom
  /-- Some domain is empty. -/
  empty : Bool := false
deriving Inhabited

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
def replay (p : Problem) (t : Tables) (covers : Array Cover) : List Reason → Cell → Cell
  | [], c => c
  | r :: rs, c =>
    if c.empty then c
    else replay p t covers rs
      ((deduce p t covers c.get r).foldl (fun c (t, d) => c.meet t d) c)

def step (p : Problem) (t : Tables) (index : Index) (known : Option Known) (s : State) :
    Step → Option State
  | .shrink r =>
    let facts := deduce p t s.covers s.root.get r
    let { root, covers } := s
    some { root := facts.foldl (fun c (t, d) => c.meet t d) root, covers }
  | .learn c hints =>
    if (replay p t s.covers hints (assume s.root c)).empty then
      some { s with covers := s.covers.push c }
    else none
  | .assume c a =>
    if c ∈ a.covers p t index known then some { s with covers := s.covers.push c } else none

/-- Whether the steps refute the problem, or show that it has no model that agrees with a given
one. It does not matter whether `index` is right. -/
def check (p : Problem) (index : Index) (steps : Array Step) (model : Option Model := none) : Bool :=
  let known := model.map fun m => { model := m, values := p.values m }
  match steps.foldlM (step p p.tables index known) { root := initial p } with
  | some s => s.root.empty
  | none => false

/-! ## Checking a model -/

/-- The node `i` says that some of these nodes are false. -/
def denies (p : Problem) : List Nat → Nat → Bool
  | [], i => p.nodes[i]? == some ⟨.bool false, []⟩
  | a :: rest, i => match p.nodes[i]? with
    | some ⟨.or, [x, y]⟩ => p.nodes[x]? == some ⟨.not, [a]⟩ && denies p rest y
    | _ => false

/-- Why the assertions hold in a model, if some values cannot be computed there. -/
structure Certificate where
  /-- Nodes that the problem does not have. -/
  nodes : Array Node
  index : Index
  /-- The assertions whose values cannot be computed. -/
  open_ : List Nat
  /-- The node that says that one of them is false. -/
  root : Nat
  /-- A refutation of that. -/
  steps : Array Step

/-- Whether the assertions hold in every model that agrees with `m`. -/
def Certificate.check (c : Certificate) (p : Problem) (m : Model) : Bool :=
  let q := { p.extend c.nodes with asserts := #[c.root] }
  let values := p.values m
  m.proper && q.wellFormed && denies q c.open_ c.root &&
    (p.asserts.all fun a => values.getD a none == some (.bool true) || c.open_.contains a) &&
    Cover.check q c.index c.steps (some m)

end Eremos.Cover

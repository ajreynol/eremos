import Eremos.Circuit.Steps
import Std.Tactic.BVDecide.LRAT.Checker

/-!
# Circuits as clauses

Each gate gives clauses that say what it computes. The variable of a clause is a gate, and the
literals `2 * v` and `2 * v + 1` say that it is one and zero.

A refutation says which clauses it needs. They count if they are those of a gate, say what is known
about a node, or come from a `Fact` about equality.
-/

namespace Eremos.Circuit

open Std.Sat Std.Tactic.BVDecide

abbrev Clause := Array Nat

@[inline] def literal (r : AIG.Fanin) : Nat := 2 * r.gate + (if r.invert then 1 else 0)

@[inline] def negated (l : Nat) : Nat := l ^^^ 1

/-- How to say what a gate computes. -/
inductive Shape where
  | false
  | input
  /-- Both are true. -/
  | both (a b : AIG.Fanin)
  /-- If `c` is true then `a` is true, and otherwise `b` is true. -/
  | choice (c a b : AIG.Fanin)

/-- A gate `¬(c ∧ x) ∧ ¬(¬c ∧ y)` is a choice between `¬x` and `¬y`, which also covers
exclusive disjunctions. -/
def shape (g : Gates) (k : Nat) : Shape :=
  match g.decls[k]? with
  | none | some (.atom _) => .input
  | some .false => .false
  | some (.gate l r) =>
    if l.invert && r.invert then
      match g.decls[l.gate]?, g.decls[r.gate]? with
      | some (.gate a b), some (.gate c d) =>
        if a.flip true == c then .choice a (b.flip true) (d.flip true)
        else if a.flip true == d then .choice a (b.flip true) (c.flip true)
        else if b.flip true == c then .choice b (a.flip true) (d.flip true)
        else if b.flip true == d then .choice b (a.flip true) (c.flip true)
        else .both l r
      | _, _ => .both l r
    else .both l r

/-- The clauses that say that the gate `k` has a shape. -/
def Shape.clauses (k : Nat) : Shape → List Clause
  | false => [#[2 * k + 1]]
  | input => []
  | both a b =>
    let (a, b) := (literal a, literal b)
    [#[2 * k + 1, a], #[2 * k + 1, b], #[2 * k, negated a, negated b]]
  | choice c a b =>
    let same := a.flip true == b
    let (c, a, b) := (literal c, literal a, literal b)
    let main := [#[2 * k + 1, negated c, a], #[2 * k + 1, c, b],
      #[2 * k, negated c, negated a], #[2 * k, c, negated b]]
    -- If both are equal, the choice does not matter.
    if same then main else #[2 * k + 1, a, b] :: #[2 * k, negated a, negated b] :: main

/-- The gates that a shape mentions. -/
def Shape.gates : Shape → List Nat
  | false | input => []
  | both a b => [a.gate, b.gate]
  | choice c a b => [c.gate, a.gate, b.gate]

/-- The clauses for the gates with an index below `k` that are used, directly or not. In `used`, a
gate has `1` if it is, and `2` if its clauses are there already. -/
def clausesBelow (g : Gates) : (k : Nat) → (used : ByteArray) → Array Clause →
    ByteArray × Array Clause
  | 0, used, done => (used, done)
  | k + 1, used, done =>
    if used.get! k != 1 then clausesBelow g k used done
    else
      let s := shape g k
      let used := used.set! k 2
      let used := s.gates.foldl (init := used) fun used k =>
        if used.get! k == 0 then used.set! k 1 else used
      clausesBelow g k used ((s.clauses k).foldl (·.push ·) done)

/-- The nodes of the problem whose value is known, as a clause each. -/
def outputs (b : Build) (known : Array (Option Bool)) : Array Clause :=
  (Array.range b.done.size).filterMap fun i =>
    match known[i]?, b.wires i with
    | some (some v), some (.bool r) => some #[literal (.mk r.gate (r.invert ^^ !v))]
    | _, _ => none

/-! ## Facts about equality

These hold in every model, but there can be too many of them. So a search adds those that its models
do not satisfy. -/

/-- How to say that two nodes are equal. -/
inductive Conclusion where
  /-- Their wires are. -/
  | wires
  /-- An equation between them. -/
  | equal (e : Nat)
  /-- If the equation `q` says that the second is some term, then `p` says so about the first. -/
  | implied (p q : Nat)
deriving Repr, Inhabited, BEq, Hashable

/-- The reasons are not part of the hash, because the rest of a fact nearly always differs too. -/
instance : Hashable Cover.Reason := ⟨fun _ => 0⟩

inductive Fact where
  /-- The nodes `m` and `n` read an array or apply a function. If their arguments are equal, then so
  are they. For each pair of arguments, `equations` has a node that says that these are equal, or
  `none` if they always are. -/
  | congruence (m n : Nat) (equations : List (Option Nat)) (result : Conclusion)
  /-- The arrays in the equation `e` are equal, or the elements in the equation `q` are not, which are
  those at an index where the arrays are different. -/
  | difference (e q : Nat)
  /-- The equations on a path from `x` to another term say that both are equal, and so does `result`. -/
  | chain (x : Nat) (path : List Nat) (result : Nat)
  /-- If the node `d` says that some terms are distinct, then the equation `e` between two of them is
  false. -/
  | apart (d e : Nat)
  /-- The node `d` says that some terms are distinct, but has one of them twice. -/
  | repeated (d : Nat)
  /-- The node `i` chooses between two terms. The equation `e` says that it is the first, or else the
  second one. -/
  | choice (i e : Nat) (isFirst : Bool)
  /-- These nodes cannot all have these values. The reasons shrink the domains of terms until one is
  empty, as in a refutation by covers. -/
  | cell (parts : List (Nat × Bool)) (reasons : List Cover.Reason)
  /-- Some of these nodes has the value that is given here, as an axiom about the node `i` says. -/
  | law (i : Nat) (parts : List (Nat × Bool))
deriving Repr, Inhabited, BEq, Hashable

/-- Whether the operator reads an array or applies a function. -/
def isCall : Op → Bool
  | .read | .apply .. => true
  | _ => false

/-- Whether the arguments of two nodes are equal if the equations are true. -/
def areEqualIf (t : Context) : (xs ys : List Nat) → List (Option Nat) → Bool
  | [], [], [] => true
  | x :: xs, y :: ys, e :: es =>
    (match e with
      | none => t.areEqual x y
      | some e => t.isEquation e x y) && areEqualIf t xs ys es
  | _, _, _ => false

/-- The literal that says that a Boolean node has the value `v`. -/
def literalOf (b : Build) (i : Nat) (v : Bool) : Option Nat :=
  match b.wires i with
  | some (.bool r) => some (literal (.mk r.gate (r.invert ^^ !v)))
  | _ => none

/-- For each bit, two clauses that say that both words have the same one, or that `rest` holds. -/
def sameBits {g : Gates} {w : Nat} (u v : AIG.RefVec g w) (rest : List Nat) : List Clause :=
  (List.finRange w).flatMap fun k =>
    let (x, y) := (u.get k.1 k.2, v.get k.1 k.2)
    let (x, y) := (literal (.mk x.gate x.invert), literal (.mk y.gate y.invert))
    [(x :: negated y :: rest).toArray, (negated x :: y :: rest).toArray]

/-- The other side of an equation. -/
def otherSide (t : Context) (e x : Nat) : Option Nat :=
  match t.node e with
  | some ⟨.eq, [u, v]⟩ => if u == x then some v else if v == x then some u else none
  | _ => none

/-- Where a path of equations ends that starts at `x`. -/
def follow (t : Context) (x : Nat) : (path : List Nat) → Option Nat
  | [] => some x
  | e :: path => (otherSide t e x).bind (follow t · path)

/-- The clauses that a fact gives, or none if it is wrong. -/
def Fact.clauses (t : Context) (b : Build) : Fact → List Clause
  | congruence m n equations result => match t.node m, t.node n with
    | some ⟨f, xs⟩, some ⟨g, ys⟩ =>
      if f == g && isCall f && areEqualIf t xs ys equations then
        match (equations.filterMap id).mapM (literalOf b · false) with
        | none => []
        | some rest => match result with
          | .equal e => match literalOf b e true with
            | some l => if t.isEquation e m n then [(l :: rest).toArray] else []
            | none => []
          | .implied p q => match literalOf b p true, literalOf b q true, otherSide t p m with
            | some k, some l, some c =>
              if t.isEquation q n c then [(k :: negated l :: rest).toArray] else []
            | _, _, _ => []
          | .wires => match b.wires m, b.wires n with
            | some (.bool r), some (.bool s) =>
              let (x, y) := (literal (.mk r.gate r.invert), literal (.mk s.gate s.invert))
              [(x :: negated y :: rest).toArray, (negated x :: y :: rest).toArray]
            | some (.word u r), some (.word v s) =>
              if h : v = u then sameBits r (h ▸ s) rest else []
            | _, _ => []
      else []
    | _, _ => []
  | difference e q => match t.node e, t.node q with
    | some ⟨.eq, [x, y]⟩, some ⟨.eq, [r, s]⟩ =>
      if Cover.isDifference t.problem x y r s then
        match literalOf b e true, literalOf b q false with
        | some l, some m => [#[l, m]]
        | _, _ => []
      else []
    | _, _ => []
  | chain x path result => match follow t x path with
    | some y =>
      if t.isEquation result x y then match literalOf b result true, path.mapM (literalOf b · false) with
        | some l, some rest => [(l :: rest).toArray]
        | _, _ => []
      else []
    | none => []
  | apart d e => match t.node d, t.node e with
    | some ⟨.distinct, all⟩, some ⟨.eq, [x, y]⟩ =>
      if x != y && all.contains x && all.contains y then
        match literalOf b d false, literalOf b e false with
        | some l, some m => [#[l, m]]
        | _, _ => []
      else []
    | _, _ => []
  | repeated d => match t.node d with
    | some ⟨.distinct, all⟩ =>
      if all.Nodup then [] else match literalOf b d false with
        | some l => [#[l]]
        | none => []
    | _ => []
  | choice i e isFirst => match t.node i with
    | some ⟨.ite, [c, x, y]⟩ =>
      if t.isEquation e i (if isFirst then x else y) then
        match literalOf b c !isFirst, literalOf b e true with
        | some l, some m => [#[l, m]]
        | _, _ => []
      else []
    | _ => []
  | cell parts reasons =>
    let root := t.root.get
    let start : Cover.Cell := { root, empty := root.empty }
    let c := parts.foldl (init := start) fun c (i, v) => c.meet i (.bool v)
    if (Cover.replay t.problem t.tables.get #[] reasons c).empty then
      match parts.mapM fun (i, v) => literalOf b i !v with
      | some all => [all.toArray]
      | none => []
    else []
  | law i parts => match t.node i with
    | some n =>
      if (Cover.axiomsOf t.problem t.tables.get t.index.get i n).contains
          (parts.map fun (i, v) => (i, .bool v)) then
        match parts.mapM fun (i, v) => literalOf b i v with
        | some all => [all.toArray]
        | none => []
      else []
    | none => []

/-! ## Refutations -/

/-- The clauses that hold in every model of the problem, other than those for gates. -/
def clausesOf (t : Context) (b : Build) (facts : Array Fact) : Std.HashSet Clause :=
  let start := (outputs b t.known.values).foldl (init := (∅ : Std.HashSet Clause)) (·.insert ·)
  facts.foldl (init := start) fun all f => (f.clauses t b).foldl (init := all) (·.insert ·)

/-- Whether a clause is one of these, or one for a gate, which then has the largest index in it. -/
def isRight (b : Build) (others : Std.HashSet Clause) (c : Clause) : Bool :=
  let k := c.foldl (init := 0) fun k l => max k (l / 2)
  ((shape b.gates k).clauses k).contains c || others.contains c

/-- The same as a formula of `Std`. -/
def formula (clauses : Array Clause) : CNF Nat :=
  clauses.foldl (init := .empty) fun f c =>
    f.add (c.foldl (init := .empty) fun c l => c.add (l / 2) (l % 2 == 0))

/-- Whether the steps refute the clauses, and these hold in every model of the problem. The checker
of the steps is that of `Std`. -/
def refutes (t : Context) (b : Build) (facts : Array Fact) (clauses : Array Clause)
    (steps : Array LRAT.IntAction) : Bool :=
  let others := clausesOf t b facts
  clauses.all (isRight b others) && LRAT.check steps (formula clauses)

end Eremos.Circuit

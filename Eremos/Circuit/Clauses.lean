import Eremos.Circuit.Wires
import Std.Tactic.BVDecide.LRAT.Checker

/-!
# Circuits as clauses

Each gate gives clauses that say what it computes. The variable of a clause is a gate, and the
literals `2 * v` and `2 * v + 1` say that it is one and zero.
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

/-- The clauses for the gates with an index below `k` that are used, directly or not. -/
def clausesBelow (g : Gates) : (k : Nat) → (used : ByteArray) → Array Clause → Array Clause
  | 0, _, done => done
  | k + 1, used, done =>
    if used.get! k == 0 then clausesBelow g k used done
    else
      let s := shape g k
      clausesBelow g k (s.gates.foldl (·.set! · 1) used) ((s.clauses k).foldl (·.push ·) done)

/-- The nodes of the problem whose value is known, as a clause each. -/
def outputs (b : Build) (known : Array (Option Bool)) : Array Clause :=
  (Array.range b.done.size).filterMap fun i =>
    match known[i]?, b.wires i with
    | some (some v), some (.bool r) =>
      some #[literal (.mk r.gate (r.invert ^^ !v))]
    | _, _ => none

/-- The clauses that hold in every model of the problem. -/
def clauses (b : Build) (known : Array (Option Bool)) : Array Clause :=
  let outputs := outputs b known
  let used := outputs.foldl (init := ⟨Array.replicate b.gates.decls.size 0⟩) fun used c =>
    c.foldl (init := used) fun used l => used.set! (l / 2) 1
  clausesBelow b.gates b.gates.decls.size used outputs

/-- The same as a formula of `Std`. -/
def formula (clauses : Array Clause) : CNF Nat :=
  clauses.foldl (init := .empty) fun f c =>
    f.add (c.foldl (init := .empty) fun c l => c.add (l / 2) (l % 2 == 0))

/-- Whether the steps refute the clauses with the given indices. The checker is that of `Std`. -/
def refutes (clauses : Array Clause) (indices : Array Nat) (steps : Array LRAT.IntAction) : Bool :=
  LRAT.check steps (formula (indices.filterMap (clauses[·]?)))

end Eremos.Circuit

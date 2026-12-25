import Eremos.Circuit.Clauses
import EremosProofs.Circuit.Wires
import Std.Tactic.BVDecide.LRAT

/-!
# The clauses for a circuit hold

Whatever the inputs are, the values of the gates satisfy the clauses that say what the gates compute.
So if the clauses have no model, then no inputs give the outputs the values that they must have.
-/

namespace Eremos.Circuit

open Smtm Std.Sat Std.Tactic.BVDecide
open scoped Std.Sat.AIG

section

variable (a : BVBit → Bool) (g : Gates)

/-- The value of a gate. -/
def gateValue (k : Nat) : Bool := if h : k < g.decls.size then ⟦g, ⟨k, false, h⟩, a⟧ else false

/-- The value of a wire. -/
def faninValue (r : AIG.Fanin) : Bool := gateValue a g r.gate ^^ r.invert

/-- Whether a literal is true. -/
def literalValue (l : Nat) : Bool := gateValue a g (l / 2) == (l % 2 == 0)

/-- Whether a clause has a true literal. -/
def ClauseHolds (c : Clause) : Prop := ∃ l ∈ c, literalValue a g l = true

variable {a g}

theorem denote_ref (r : AIG.Ref g) : ⟦g, r, a⟧ = (gateValue a g r.gate ^^ r.invert) := by
  rw [gateValue, dite_eq_left r.hgate]
  unfold AIG.denote
  simp

@[simp] theorem literalValue_literal (r : AIG.Fanin) :
    literalValue a g (literal r) = faninValue a g r := by
  unfold literalValue literal faninValue
  cases r.invert
  · simp
  · simp [show (2 * r.gate + 1) / 2 = r.gate by omega]

@[simp] theorem literalValue_negated (l : Nat) :
    literalValue a g (negated l) = !literalValue a g l := by
  have hdiv : (l ^^^ 1) / 2 = l / 2 := by
    simpa [Nat.shiftRight_eq_div_pow] using Nat.shiftRight_xor_distrib (a := l) (b := 1) (i := 1)
  have hmod : (l ^^^ 1) % 2 = 1 - l % 2 := by
    have := @Nat.xor_mod_two_eq_one l 1; omega
  unfold literalValue negated
  rw [hdiv, hmod]
  rcases Nat.mod_two_eq_zero_or_one l with h | h <;> cases gateValue a g (l / 2) <;> simp [h]

@[simp] theorem literalValue_even (k : Nat) : literalValue a g (2 * k) = gateValue a g k := by
  simp [literalValue]

@[simp] theorem literalValue_odd (k : Nat) : literalValue a g (2 * k + 1) = !gateValue a g k := by
  simp [literalValue, show (2 * k + 1) / 2 = k by omega]

@[simp] theorem faninValue_flip (r : AIG.Fanin) : faninValue a g (r.flip true) = !faninValue a g r := by
  simp [faninValue]

/-- What a shape says about the value of a gate. -/
def Shape.Holds (a : BVBit → Bool) (g : Gates) (v : Bool) : Shape → Prop
  | false => v = Bool.false
  | input => True
  | both x y => v = (faninValue a g x && faninValue a g y)
  | choice c x y => v = if faninValue a g c then faninValue a g x else faninValue a g y

theorem gateValue_gate {k : Nat} {l r : AIG.Fanin} (h : g.decls[k]? = some (.gate l r)) :
    gateValue a g k = (faninValue a g l && faninValue a g r) := by
  obtain ⟨hk, h⟩ := Array.getElem?_eq_some_iff.1 h
  rw [gateValue, dite_eq_left hk, AIG.denote_idx_gate h, denote_ref, denote_ref]
  simp [faninValue]

theorem shape_holds (k : Nat) : (shape g k).Holds a g (gateValue a g k) := by
  unfold shape
  split
  · trivial
  · trivial
  · next h =>
    obtain ⟨hk, h⟩ := Array.getElem?_eq_some_iff.1 h
    rw [Shape.Holds, gateValue, dite_eq_left hk, AIG.denote_idx_false h]
  · next l r h =>
    have hboth := gateValue_gate (a := a) h
    split
    · next hinvert =>
      simp only [Bool.and_eq_true] at hinvert
      split
      · next x y u v hl hr =>
        have hx : faninValue a g l = !(faninValue a g x && faninValue a g y) := by
          rw [← gateValue_gate hl, faninValue, hinvert.1, Bool.xor_true]
        have hy : faninValue a g r = !(faninValue a g u && faninValue a g v) := by
          rw [← gateValue_gate hr, faninValue, hinvert.2, Bool.xor_true]
        rw [hx, hy] at hboth
        repeat' split
        all_goals
          first
          | exact gateValue_gate h
          | next heq =>
            rw [beq_iff_eq] at heq
            subst heq
            rw [Shape.Holds, hboth]
            simp only [faninValue_flip]
            cases faninValue a g x <;> cases faninValue a g y <;> simp
      · exact hboth
    · exact hboth

theorem clauses_hold {k : Nat} {s : Shape} (h : s.Holds a g (gateValue a g k)) :
    ∀ c ∈ s.clauses k, ClauseHolds a g c := by
  cases s <;> simp only [Shape.Holds] at h
  · simp [Shape.clauses, ClauseHolds, h]
  · simp [Shape.clauses]
  · next x y =>
    simp only [Shape.clauses, ClauseHolds, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq]
    simp only [Array.mem_def, List.mem_cons, exists_eq_or_imp, List.not_mem_nil, or_false,
      exists_eq_left, literalValue_even, literalValue_odd, literalValue_negated,
      literalValue_literal, h]
    cases faninValue a g x <;> cases faninValue a g y <;> simp
  · next c x y =>
    have hsame : x.flip true = y → faninValue a g y = !faninValue a g x := by
      rintro rfl; simp
    unfold Shape.clauses
    dsimp only
    split <;>
    · simp only [ClauseHolds, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      simp only [Array.mem_def, List.mem_cons, exists_eq_or_imp, List.not_mem_nil, or_false,
        exists_eq_left, literalValue_even, literalValue_odd, literalValue_negated,
        literalValue_literal, h]
      cases faninValue a g c <;> cases faninValue a g x <;> cases faninValue a g y <;> simp

theorem clausesBelow_hold : ∀ (k : Nat) (used : ByteArray) (done : Array Clause),
    (∀ c ∈ done, ClauseHolds a g c) → ∀ c ∈ clausesBelow g k used done, ClauseHolds a g c
  | 0, _, _, h => h
  | k + 1, used, done, h => by
    unfold clausesBelow
    split
    · exact clausesBelow_hold k used done h
    · refine clausesBelow_hold k _ _ ?_
      have hk := clauses_hold (shape_holds (a := a) (g := g) k)
      generalize (shape g k).clauses k = l at hk
      induction l generalizing done with
      | nil => exact h
      | cons c l ih =>
        simp only [List.mem_cons, forall_eq_or_imp] at hk
        refine ih (done.push c) (fun d hd => ?_) hk.2
        rcases Array.mem_push.1 hd with hd | rfl
        · exact h d hd
        · exact hk.1

/-- The clauses hold for the inputs of a build whose wires read the values. -/
theorem all_hold {value : Nat → SmtValue} {b : Build} (hb : b.Reads a value)
    {known : Array (Option Bool)} (hknown : Holds value known) :
    ∀ c ∈ clauses b known, ClauseHolds a b.gates c := by
  refine clausesBelow_hold _ _ _ fun c hc => ?_
  unfold outputs at hc
  obtain ⟨i, -, hi⟩ := Array.mem_filterMap.1 hc
  split at hi
  · next v r hv hr =>
    cases hi
    have := hb i _ hr
    rw [Wires.Reads, hknown i v hv, denote_ref] at this
    refine ⟨_, Array.mem_singleton.2 rfl, ?_⟩
    rw [literalValue_literal]
    simp only [SmtValue.Boolean.injEq] at this
    rw [faninValue, AIG.Fanin.gate_mk, AIG.Fanin.invert_mk, this]
    cases gateValue a b.gates r.gate <;> cases r.invert <;> rfl
  · cases hi

/-! ## Refutations -/

/-- A clause of `Std` is true if a literal is. -/
theorem eval_clause {f : Nat → Bool} : ∀ (ls : List Nat) (c : CNF.Clause Nat),
    (c.eval f = true ∨ ∃ l ∈ ls, (f (l / 2) == (l % 2 == 0)) = true) →
      (ls.foldl (init := c) fun c l => c.add (l / 2) (l % 2 == 0)).eval f = true
  | [], _, h => by simpa using h
  | l :: ls, c, h => by
    refine eval_clause ls _ ?_
    rw [CNF.Clause.eval_add, Bool.or_eq_true]
    simp only [List.mem_cons, exists_eq_or_imp] at h
    tauto

theorem eval_formula {f : Nat → Bool} {cs : Array Clause}
    (h : ∀ c ∈ cs, ∃ l ∈ c, (f (l / 2) == (l % 2 == 0)) = true) : (formula cs).eval f = true := by
  unfold formula
  refine Array.foldl_induction (motive := fun _ e => CNF.eval f e = true) (CNF.eval_empty f)
    fun i e he => ?_
  rw [CNF.eval_add, Bool.and_eq_true, ← Array.foldl_toList]
  refine ⟨eval_clause _ _ (.inr ?_), he⟩
  simpa using h cs[i] (Array.getElem_mem _)

/-- If the checker accepts a refutation, then some clause does not hold. -/
theorem refutes_sound {cs : Array Clause} {indices : Array Nat} {steps : Array LRAT.IntAction}
    (h : refutes cs indices steps = true) : ¬ ∀ c ∈ cs, ClauseHolds a g c := by
  intro hall
  have := LRAT.check_sound _ _ h (gateValue a g)
  rw [eval_formula] at this
  · cases this
  · intro c hc
    obtain ⟨i, -, hi⟩ := Array.mem_filterMap.1 hc
    exact hall c (Array.mem_of_getElem? hi)

end

end Eremos.Circuit

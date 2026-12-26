import Eremos.Circuit.Clauses
import EremosProofs.Circuit.Steps
import EremosProofs.Cover.Check
import Std.Tactic.BVDecide.LRAT

/-!
# The clauses for a circuit hold

Whatever the inputs are, the values of the gates satisfy the clauses that say what the gates compute.
The other clauses say what is known about a term, or that functions have equal values for equal
arguments, so they hold for the inputs of a model of the problem. If there are none, there is no model.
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

end

/-! ## What is known -/

section

variable {a : BVBit → Bool} {value : Nat → SmtValue} {b : Build}

theorem value_of_bool (hb : b.Reads a value) {i : Nat} {r : AIG.Ref b.gates}
    (h : b.wires i = some (.bool r)) :
    value i = .Boolean (gateValue a b.gates r.gate ^^ r.invert) := by
  have := hb i _ h
  rwa [Wires.Reads, denote_ref] at this

theorem literalOf_spec (hb : b.Reads a value) {i : Nat} {v : Bool} {l : Nat}
    (h : literalOf b i v = some l) : value i = .Boolean (literalValue a b.gates l ^^ !v) := by
  unfold literalOf at h
  split at h
  · next r hr =>
    cases h
    rw [value_of_bool hb hr, literalValue_literal, faninValue, AIG.Fanin.gate_mk, AIG.Fanin.invert_mk]
    cases gateValue a b.gates r.gate <;> cases r.invert <;> cases v <;> rfl
  · cases h

theorem outputs_hold (hb : b.Reads a value) {known : Array (Option Bool)}
    (hknown : Holds value known) : ∀ c ∈ outputs b known, ClauseHolds a b.gates c := by
  intro c hc
  unfold outputs at hc
  obtain ⟨i, -, hi⟩ := Array.mem_filterMap.1 hc
  split at hi
  · next v r hv hr =>
    cases hi
    have := (hknown i v hv).symm.trans
      (literalOf_spec (v := v) hb (by unfold literalOf; rw [hr]))
    rw [SmtValue.Boolean.injEq] at this
    refine ⟨_, Array.mem_singleton.2 rfl, ?_⟩
    generalize literalValue a b.gates _ = x at this ⊢
    revert this
    cases x <;> cases v <;> simp
  · cases hi

end

/-! ## Facts about equality -/

section

variable {p : Problem} (hp : p.wellFormed = true) {M : SmtModel} (hM : model_wf M)
include hp hM

theorem areEqualIf_sound : ∀ {xs ys : List Nat} {es : List (Option Nat)},
    areEqualIf (Context.of p) xs ys es = true →
    (∀ e ∈ es.filterMap id, p.den M e = .Boolean true) → xs.map (p.den M) = ys.map (p.den M)
  | [], [], [], _, _ => rfl
  | x :: xs, y :: ys, e :: es, h, he => by
    unfold areEqualIf at h
    rw [Bool.and_eq_true] at h
    have htail : ∀ e ∈ es.filterMap id, p.den M e = .Boolean true := fun d hd =>
      he d (by cases e <;> simp_all)
    rw [List.map_cons, List.map_cons, areEqualIf_sound h.2 htail]
    congr 1
    cases e with
    | none => exact areEqual_sound hp hM h.1
    | some e =>
      obtain ⟨c, hc, hiff⟩ := isEquation_sound hp hM h.1
      have := (he e (by simp)).symm.trans hc
      rw [SmtValue.Boolean.injEq] at this
      exact hiff.1 this.symm
  | [], [], _ :: _, h, _ | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ | _ :: _, _ :: _, [], h, _ => by
    simp [areEqualIf] at h

variable {a : BVBit → Bool} {b : Build} (hb : b.Reads a (p.den M))
include hb

omit hp hM in
/-- One of the equations is false, and has a true literal that says so, or all are true. -/
theorem all_true {es rest : List Nat} (h : es.mapM (literalOf b · false) = some rest) :
    (∃ l ∈ rest, literalValue a b.gates l = true) ∨ ∀ e ∈ es, p.den M e = .Boolean true := by
  by_cases hrest : ∃ l ∈ rest, literalValue a b.gates l = true
  · exact .inl hrest
  · refine .inr fun e he => ?_
    obtain ⟨l, hl, hle⟩ := Problem.exists_of_mem (forall₂_of_mapM h).flip e he
    rw [literalOf_spec hb hle]
    have : literalValue a b.gates l = false := by
      by_contra hne
      exact hrest ⟨l, hl, by simpa using hne⟩
    simp [this]

omit hp hM hb in
theorem otherSide_sound {e x y : Nat} (h : otherSide (Context.of p) e x = some y) :
    (Context.of p).isEquation e x y = true := by
  unfold otherSide at h
  unfold Context.isEquation
  split at h
  · next u v he =>
    rw [he]
    split at h
    · next hu =>
      cases h
      rw [beq_iff_eq] at hu
      simp [hu]
    · split at h
      · next hv =>
        cases h
        rw [beq_iff_eq] at hv
        simp [hv]
      · cases h
  · cases h

omit hb in
theorem follow_sound : ∀ {path : List Nat} {x y : Nat}, follow (Context.of p) x path = some y →
    (∀ e ∈ path, p.den M e = .Boolean true) → p.den M x = p.den M y
  | [], _, _, h, _ => by cases h; rfl
  | e :: path, x, y, h, hall => by
    rw [follow, Option.bind_eq_some_iff] at h
    obtain ⟨z, hz, h⟩ := h
    simp only [List.mem_cons, forall_eq_or_imp] at hall
    obtain ⟨c, hc, hiff⟩ := isEquation_sound hp hM (otherSide_sound hz)
    have := hall.1.symm.trans hc
    rw [SmtValue.Boolean.injEq] at this
    exact (hiff.1 this.symm).trans (follow_sound h hall.2)

/-- What an equation says, as a literal. -/
theorem equation_literal {e x y l : Nat} (he : (Context.of p).isEquation e x y = true)
    (hl : literalOf b e true = some l) :
    literalValue a b.gates l = true ↔ p.den M x = p.den M y := by
  obtain ⟨c, hc, hiff⟩ := isEquation_sound hp hM he
  have := (literalOf_spec hb hl).symm.trans hc
  rw [SmtValue.Boolean.injEq] at this
  rw [← hiff, ← this]
  simp

/-- The same for a literal that says that it is false. -/
theorem equation_literal_false {e x y l : Nat} (he : (Context.of p).isEquation e x y = true)
    (hl : literalOf b e false = some l) :
    literalValue a b.gates l = true ↔ p.den M x ≠ p.den M y := by
  obtain ⟨c, hc, hiff⟩ := isEquation_sound hp hM he
  have := (literalOf_spec hb hl).symm.trans hc
  rw [SmtValue.Boolean.injEq] at this
  rw [ne_eq, ← hiff, ← this]
  simp

/-- Two calls are equal, or one of the equations between their arguments is false. -/
theorem congruence_sound {m n : Nat} {f g : Op} {xs ys : List Nat} {es : List (Option Nat)}
    {rest : List Nat} (hm : p.nodes[m]? = some ⟨f, xs⟩) (hn : p.nodes[n]? = some ⟨g, ys⟩)
    (hop : f = g) (hcall : isCall f = true)
    (hargs : areEqualIf (Context.of p) xs ys es = true)
    (hrest : (es.filterMap id).mapM (literalOf b · false) = some rest) :
    (∃ l ∈ rest, literalValue a b.gates l = true) ∨ p.den M m = p.den M n := by
  rcases all_true hb hrest with h | hall
  · exact .inl h
  right
  obtain ⟨hm', hm⟩ := Array.getElem?_eq_some_iff.1 hm
  obtain ⟨hn', hn⟩ := Array.getElem?_eq_some_iff.1 hn
  refine den_congr hp (Similar.refl M) hm' hn' (by rw [hm, hn, hop]) ?_ (.inl rfl) ?_
  · rw [hm]
    cases f <;> first | rfl | cases hcall
  · rw [hm, hn]
    exact areEqualIf_sound hp hM hargs hall

omit hp hM hb in
theorem clause_of_rest {g : Gates} {x y : Nat} {rest : List Nat}
    (h : ∃ l ∈ rest, literalValue a g l = true) : ClauseHolds a g (x :: y :: rest).toArray := by
  obtain ⟨l, hl, h⟩ := h
  exact ⟨l, by simp [hl], h⟩

omit hp hM hb in
/-- If two wires have the same value, then so do the clauses that say so. -/
theorem same_clauses {g : Gates} {r s : AIG.Fanin} {rest : List Nat}
    (h : (∃ l ∈ rest, literalValue a g l = true) ∨ faninValue a g r = faninValue a g s) :
    ClauseHolds a g (literal r :: negated (literal s) :: rest).toArray ∧
      ClauseHolds a g (negated (literal r) :: literal s :: rest).toArray := by
  rcases h with h | h
  · exact ⟨clause_of_rest h, clause_of_rest h⟩
  · simp only [ClauseHolds, List.mem_toArray, List.mem_cons, exists_eq_or_imp, literalValue_negated,
      literalValue_literal, h]
    cases faninValue a g s <;> simp

theorem Fact.clauses_hold (f : Fact) : ∀ c ∈ f.clauses (Context.of p) b, ClauseHolds a b.gates c := by
  cases f with
  | congruence m n es result =>
    unfold Fact.clauses
    dsimp only
    split
    · next f xs g ys hm hn =>
      split
      · next h =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨hop, hcall⟩, hargs⟩ := h
        split
        · simp
        · next rest hrest =>
          have key := congruence_sound hp hM hb hm hn hop hcall hargs hrest
          split
          · next e =>
            split
            · next l hl =>
              split
              · next he =>
                intro c hc
                rw [List.mem_singleton] at hc
                subst hc
                rcases key with ⟨l', hl', h⟩ | key
                · exact ⟨l', by simp [hl'], h⟩
                · exact ⟨l, by simp, (equation_literal hp hM hb he hl).2 key⟩
              · simp
            · simp
          · next q r =>
            split
            · next k l c hk hl hc =>
              split
              · next hq =>
                have h₁ := equation_literal hp hM hb (otherSide_sound hc) hk
                have h₂ := equation_literal hp hM hb hq hl
                intro d hd
                rw [List.mem_singleton] at hd
                subst hd
                rcases key with h | key
                · exact clause_of_rest h
                · rw [key, ← h₂] at h₁
                  simp only [ClauseHolds, List.mem_toArray, List.mem_cons, exists_eq_or_imp,
                    literalValue_negated]
                  cases hv : literalValue a b.gates k <;> simp_all
              · simp
            · simp
          · split
            · next r s hr hs =>
              intro c hc
              have := same_clauses (a := a) (g := b.gates) (r := .mk r.gate r.invert)
                (s := .mk s.gate s.invert) (rest := rest) (key.imp_right fun h => by
                  rw [value_of_bool hb hr, value_of_bool hb hs, SmtValue.Boolean.injEq] at h
                  simpa [faninValue] using h)
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
              rcases hc with rfl | rfl
              · exact this.1
              · exact this.2
            · next u r v s hr hs =>
              split
              · next huv =>
                subst huv
                intro c hc
                unfold sameBits at hc
                obtain ⟨k, -, hc⟩ := List.mem_flatMap.1 hc
                have := same_clauses (a := a) (g := b.gates)
                  (r := .mk (r.get k.1 k.2).gate (r.get k.1 k.2).invert)
                  (s := .mk (s.get k.1 k.2).gate (s.get k.1 k.2).invert) (rest := rest)
                  (key.imp_right fun h => by
                    obtain ⟨x, hx, hrx⟩ := hb m _ hr
                    obtain ⟨y, hy, hsy⟩ := hb n _ hs
                    rw [hx, hy] at h
                    have hxy : x = y := BitVec.eq_of_toNat_eq (wordValue_inj h).2
                    have hr := hrx k.1 k.2
                    have hs := hsy k.1 k.2
                    rw [denote_ref] at hr hs
                    simp only [faninValue, AIG.Fanin.gate_mk, AIG.Fanin.invert_mk]
                    rw [hr, hs, hxy])
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
                rcases hc with rfl | rfl
                · exact this.1
                · exact this.2
              · simp
            · simp
      · simp
    · simp
  | difference e q =>
    unfold Fact.clauses
    dsimp only
    split
    · next x y r s he hq =>
      split
      · next h =>
        split
        · next l m hl hm =>
          intro c hc
          rw [List.mem_singleton] at hc
          subst hc
          have h₁ := equation_literal hp hM hb (x := x) (y := y)
            (by unfold Context.isEquation; rw [he]; simp) hl
          have h₂ := equation_literal_false hp hM hb (x := r) (y := s)
            (by unfold Context.isEquation; rw [hq]; simp) hm
          by_cases hxy : p.den M x = p.den M y
          · exact ⟨l, by simp, h₁.2 hxy⟩
          · exact ⟨m, by simp, h₂.2 (Cover.isDifference_sound hp hM h hxy)⟩
        · simp
      · simp
    · simp
  | chain x path result =>
    unfold Fact.clauses
    dsimp only
    split
    · next y hy =>
      split
      · next he =>
        split
        · next l rest hl hrest =>
          intro c hc
          rw [List.mem_singleton] at hc
          subst hc
          rcases all_true hb hrest with ⟨l', hl', h⟩ | hall
          · exact ⟨l', by simp [hl'], h⟩
          · exact ⟨l, by simp, (equation_literal hp hM hb he hl).2 (follow_sound hp hM hy hall)⟩
        · simp
      · simp
    · simp
  | apart d e =>
    unfold Fact.clauses
    dsimp only
    split
    · next all x y hd he =>
      split
      · next h =>
        simp only [Bool.and_eq_true, bne_iff_ne, List.contains_iff_mem] at h
        obtain ⟨⟨hxy, hx⟩, hy⟩ := h
        split
        · next l m hl hm =>
          intro c hc
          rw [List.mem_singleton] at hc
          subst hc
          have h₂ := equation_literal_false hp hM hb (x := x) (y := y)
            (by unfold Context.isEquation; rw [he]; simp) hm
          have hspec := spec_node hp hM hd
          dsimp only at hspec
          generalize hv : p.den M d = v at hspec
          cases hspec with
          | @distinct _ v hiff =>
            have h₁ := (literalOf_spec hb hl).symm.trans hv
            rw [SmtValue.Boolean.injEq] at h₁
            cases v with
            | false => exact ⟨l, by simp, by simpa using h₁⟩
            | true =>
              refine ⟨m, by simp, h₂.2 ?_⟩
              have : Std.Symm fun x y => p.den M x ≠ p.den M y := ⟨fun _ _ h => h.symm⟩
              exact (List.pairwise_map.1 (hiff.1 rfl)).forall hx hy hxy
        · simp
      · simp
    · simp
  | repeated d =>
    unfold Fact.clauses
    dsimp only
    split
    · next all hd =>
      split
      · simp
      · next hrepeated =>
        split
        · next l hl =>
          intro c hc
          rw [List.mem_singleton] at hc
          subst hc
          have hspec := spec_node hp hM hd
          dsimp only at hspec
          generalize hv : p.den M d = v at hspec
          cases hspec with
          | @distinct _ v hiff =>
            have h₁ := (literalOf_spec hb hl).symm.trans hv
            rw [SmtValue.Boolean.injEq] at h₁
            cases v with
            | false => exact ⟨l, by simp, by simpa using h₁⟩
            | true => exact absurd (List.Pairwise.of_map _ (fun _ _ h h' => h (by rw [h'])) (hiff.1 rfl)) hrepeated
        · simp
    · simp
  | choice i e isFirst =>
    unfold Fact.clauses
    dsimp only
    split
    · next c x y hi =>
      have hspec := spec_node hp hM hi
      simp only [List.map_cons, List.map_nil] at hspec
      -- What the node is, for a condition with this value.
      have key : ∀ d : Bool, p.den M c = .Boolean d →
          p.den M i = if d = true then p.den M x else p.den M y := by
        intro d hd
        rw [hd] at hspec
        generalize p.den M i = v at hspec
        cases hspec
        rfl
      cases isFirst <;> simp only [Bool.false_eq_true, ite_false, ite_true, Bool.not_true,
        Bool.not_false]
      all_goals
        split
        · next he =>
          split
          · next l m hl hm =>
            intro d hd
            rw [List.mem_singleton] at hd
            subst hd
            have h₁ := key _ (literalOf_spec hb hl)
            have h₂ := equation_literal hp hM hb he hm
            cases hv : literalValue a b.gates l with
            | true => exact ⟨l, by simp, hv⟩
            | false => exact ⟨m, by simp, h₂.2 (by simpa [hv] using h₁)⟩
          · simp
        · simp
    · simp
  | cell parts reasons =>
    unfold Fact.clauses
    dsimp only
    split
    · next hempty =>
      split
      · next all hall =>
        intro d hd
        rw [List.mem_singleton] at hd
        subst hd
        by_contra hno
        have hroot : Cover.Cell.Has ⟨(Context.of p).root.get, {}, (Context.of p).root.get.empty⟩
            (p.den M) := (Cover.sorts_has hM).cell
        rw [← List.foldl_map (f := fun q : Nat × Bool => (q.1, Dom.bool q.2))
          (g := fun (c : Cover.Cell) (q : Nat × Dom) => c.meet q.1 q.2)] at hempty
        refine absurd hempty ?_
        rw [Bool.not_eq_true]
        refine (Cover.replay_has hp hM (by simp) reasons (hroot.foldl _ ?_)).1
        intro q hq
        obtain ⟨⟨i, v⟩, hi, rfl⟩ := List.mem_map.1 hq
        obtain ⟨l, hl, hle⟩ := Problem.exists_of_mem (forall₂_of_mapM hall).flip _ hi
        have hvalue := literalOf_spec hb hle
        have hfalse : literalValue a b.gates l = false := by
          by_contra hne
          exact hno ⟨l, by simpa using hl, by simpa using hne⟩
        rw [hfalse] at hvalue
        simpa [hvalue] using Dom.mem_bool.2 rfl
      · simp
    · simp
  | law i parts =>
    unfold Fact.clauses
    dsimp only
    split
    · next n hn =>
      split
      · next hmem =>
        split
        · next all hall =>
          intro d hd
          rw [List.mem_singleton] at hd
          subst hd
          obtain ⟨hi, hin⟩ := Array.getElem?_eq_some_iff.1 hn
          subst hin
          obtain ⟨q, hq, hv⟩ := Cover.axiomsOf_sound hp hM hi _ (List.contains_iff_mem.1 hmem)
          obtain ⟨⟨k, v⟩, hk, rfl⟩ := List.mem_map.1 hq
          obtain ⟨l, hl, hle⟩ := Problem.exists_of_mem (forall₂_of_mapM hall).flip _ hk
          refine ⟨l, by simpa using hl, ?_⟩
          have hvalue := literalOf_spec hb hle
          dsimp only at hv
          rw [hvalue, Dom.mem_bool] at hv
          cases v <;> simpa using hv
        · simp
      · simp
    · simp

end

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

/-- If the checker accepts a refutation, then no model makes the assertions true. -/
theorem refutes_sound {p : Problem} (hp : p.wellFormed = true) {M : SmtModel} (hM : model_wf M)
    (htrue : p.True M) {steps : Array Step} {facts : Array Fact} {clauses : Array Clause}
    {proof : Array LRAT.IntAction} :
    refutes (Context.of p) (build (Context.of p) steps) facts clauses proof ≠ true := by
  intro h
  have hknown := facts_hold hp hM htrue
  obtain ⟨a, hb⟩ := build_reads hp hM hknown steps
  generalize build (Context.of p) steps = b at h hb
  rw [refutes, Bool.and_eq_true] at h
  have hothers : ∀ c, (clausesOf (Context.of p) b facts).contains c = true →
      ClauseHolds a b.gates c := by
    -- Every clause that is inserted holds.
    have insert : ∀ (l : List Clause) (s : Std.HashSet Clause),
        (∀ c, s.contains c = true → ClauseHolds a b.gates c) →
        (∀ c ∈ l, ClauseHolds a b.gates c) →
        ∀ c, (l.foldl (init := s) (·.insert ·)).contains c = true → ClauseHolds a b.gates c := by
      intro l
      induction l with
      | nil => exact fun _ hs _ => hs
      | cons d l ih =>
        intro s hs hl
        simp only [List.mem_cons, forall_eq_or_imp] at hl
        refine ih _ (fun c hc => ?_) hl.2
        rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq] at hc
        rcases hc with rfl | hc
        · exact hl.1
        · exact hs c hc
    unfold clausesOf
    dsimp only
    refine Array.foldl_induction
      (motive := fun _ (s : Std.HashSet Clause) => ∀ c, s.contains c = true → ClauseHolds a b.gates c)
      ?_ fun i s hs => insert _ s hs (Fact.clauses_hold hp hM hb _)
    rw [← Array.foldl_toList]
    exact insert _ _ (by simp) fun c hc =>
      outputs_hold hb hknown.2 c (Array.mem_toList_iff.1 hc)
  have hall : ∀ c ∈ clauses, ClauseHolds a b.gates c := by
    intro c hc
    have := Array.all_eq_true'.1 h.1 c hc
    rw [isRight, Bool.or_eq_true] at this
    rcases this with hc | hc
    · exact clauses_hold (shape_holds _) c (by simpa using hc)
    · exact hothers c hc
  have := LRAT.check_sound _ _ h.2 (gateValue a b.gates)
  rw [eval_formula] at this
  · cases this
  · exact hall

end Eremos.Circuit

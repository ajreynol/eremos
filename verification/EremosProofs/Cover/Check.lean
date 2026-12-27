import Eremos.Cover.Check
import EremosProofs.Bridge
import EremosProofs.Cover.Axioms
import EremosProofs.Equality
import EremosProofs.LinearReal
import EremosProofs.Products
import EremosProofs.Rules

/-!
# The checker accepts only refutations

Every step keeps two facts about a model in which the assertions are true: the
model is in the root cell, and it meets every learned cover. A root cell with an
empty domain has no model, so there is no such model.

`Certificate.check_sound` is about the models that agree with one that Eremos found. If none of them
makes an assertion false, then the problem is satisfiable.
-/

namespace Eremos.Cover

open Smtm

/-! ## Cells -/

def Root.Has (c : Root) (v : Nat → SmtValue) : Prop :=
  c.empty = false ∧ ∀ i, v i ∈ c.get i

theorem Root.Has.meet {c : Root} {v : Nat → SmtValue} (h : c.Has v) {i : Nat} {d : Dom}
    (hd : v i ∈ d) : (c.meet i d).Has v := by
  have hnew : v i ∈ (c.get i).meet d := Dom.mem_meet (h.2 i) hd
  refine ⟨?_, fun j => ?_⟩
  · have : ((c.get i).meet d).isEmpty = false := by
      by_contra he
      exact Dom.not_mem_of_isEmpty (by simpa using he) hnew
    simp [Root.meet, h.1, this]
  · have hj := h.2 j
    simp only [Root.meet, Root.get, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
      at hj hnew ⊢
    split
    · next hij =>
      subst hij
      split
      · exact hnew
      · exact Dom.mem_any _
    · exact hj

theorem Root.Has.foldl {v : Nat → SmtValue} (l : List (Nat × Dom)) : ∀ {c : Root}, c.Has v →
    (∀ z ∈ l, v z.1 ∈ z.2) → (l.foldl (fun c (t, d) => c.meet t d) c).Has v := by
  induction l with
  | nil => exact fun h _ => h
  | cons z l ih =>
    intro c h hl
    exact ih (h.meet (hl z (by simp))) fun y hy => hl y (by simp [hy])

def Cell.Has (c : Cell) (v : Nat → SmtValue) : Prop :=
  c.empty = false ∧ ∀ i, v i ∈ c.get i

theorem Cell.Has.meet {c : Cell} {v : Nat → SmtValue} (h : c.Has v) {i : Nat} {d : Dom}
    (hd : v i ∈ d) : (c.meet i d).Has v := by
  have hnew : v i ∈ (c.get i).meet d := Dom.mem_meet (h.2 i) hd
  refine ⟨?_, fun j => ?_⟩
  · have : ((c.get i).meet d).isEmpty = false := by
      by_contra he
      exact Dom.not_mem_of_isEmpty (by simpa using he) hnew
    simp [Cell.meet, h.1, this]
  · have hj := h.2 j
    simp only [Cell.meet, Cell.get, Std.HashMap.getElem?_insert] at hj hnew ⊢
    by_cases hij : i = j
    · subst hij; simpa using hnew
    · simpa [hij] using hj

theorem Cell.Has.foldl {v : Nat → SmtValue} (l : List (Nat × Dom)) : ∀ {c : Cell}, c.Has v →
    (∀ z ∈ l, v z.1 ∈ z.2) → (l.foldl (fun c (t, d) => c.meet t d) c).Has v := by
  induction l with
  | nil => exact fun h _ => h
  | cons z l ih =>
    intro c h hl
    exact ih (h.meet (hl z (by simp))) fun y hy => hl y (by simp [hy])

theorem Root.Has.cell {root : Root} {v : Nat → SmtValue} (h : root.Has v) :
    Cell.Has { root, empty := root.empty } v :=
  ⟨h.1, fun i => by simpa [Cell.get] using h.2 i⟩

/-- A model that does not meet a cover is in the cell that assumes so. -/
theorem assume_has {root : Root} {v : Nat → SmtValue} (h : root.Has v) {c : Cover}
    (hc : ∀ l ∈ c, v l.1 ∉ l.2) : (assume root c).Has v := by
  have hroot := h.cell
  unfold assume
  generalize ({ root, empty := root.empty } : Cell) = cell at hroot
  induction c generalizing cell with
  | nil => exact hroot
  | cons l c ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hc
    exact ih hc.2 _ (hroot.meet (Dom.mem_complement (hroot.2 _) hc.1))

/-! ## Reasons -/

theorem impliedByCover_sound {get : Nat → Dom} {v : Nat → SmtValue} (hv : ∀ i, v i ∈ get i)
    {c : Cover} (hc : Holds c v) : ∀ z ∈ impliedByCover get c, v z.1 ∈ z.2 := by
  obtain ⟨l, hl, hmem⟩ := hc
  have hkeep : l ∈ c.filter fun (t, d) => !((get t).meet d).isEmpty := by
    refine List.mem_filter.2 ⟨hl, ?_⟩
    by_contra he
    exact Dom.not_mem_of_isEmpty (by simpa using he) (Dom.mem_meet (hv l.1) hmem)
  unfold impliedByCover
  split
  · next h => simp [h] at hkeep
  · next h =>
    simp only [h, List.mem_cons, List.not_mem_nil, or_false] at hkeep
    simp [← hkeep, hmem]
  · simp

section

variable {p : Problem} (hp : p.wellFormed = true) {M : SmtModel} (hM : model_wf M)
include hp hM

theorem deduce_sound {covers : Array Cover} (hcovers : ∀ c ∈ covers, Holds c (p.den M))
    {get : Nat → Dom} (hv : ∀ i, p.den M i ∈ get i) (r : Reason) :
    ∀ z ∈ deduce p p.tables covers get r, p.den M z.1 ∈ z.2 := by
  cases r with
  | node i =>
    simp only [deduce]
    split
    · next n h =>
      obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.1 h
      exact implied_sound hv (p.spec hp hM hi)
    · simp
  | cover j =>
    simp only [deduce]
    split
    · next c h => exact impliedByCover_sound hv (hcovers c (Array.mem_of_getElem? h))
    · simp
  | linear weights =>
    exact combine_implied_sound (fun i hi => p.spec hp hM hi) hv (links_sound hp hM hv) weights
  | real weights =>
    simp only [deduce]
    split
    · next h =>
      exact absurd (combineReal_sound (p.num_of_sorts hM) (fun i hi => p.spec hp hM hi) hv
        (links_sound hp hM hv) weights) (Positive.not_holds h)
    · simp
  | product weights =>
    simp only [deduce]
    have hall := fun i hi => p.spec hp hM (i := i) hi
    split
    · next h =>
      exact absurd (combineSigns_sound (p.num_of_sorts hM)
        (fractions_sound (p.num_of_sorts hM) hall)
        (realInequality_sound (p.num_of_sorts hM) hall hv (links_sound hp hM hv)) weights)
        (Sign.not_holds h)
    · simp
  | equal ls goal => exact goal.implied_sound hp hM hv ls

theorem replay_has {covers : Array Cover} (hcovers : ∀ c ∈ covers, Holds c (p.den M))
    (hints : List Reason) : ∀ {c : Cell}, c.Has (p.den M) →
      (replay p p.tables covers hints c).Has (p.den M) := by
  induction hints with
  | nil => exact fun h => h
  | cons r rs ih =>
    intro c h
    unfold replay
    split
    · exact h
    · exact ih (h.foldl _ (deduce_sound hp hM hcovers h.2 r))

/-- What the checker knows of a model in which the assertions are true. -/
def State.Has (s : State) (v : Nat → SmtValue) : Prop :=
  s.root.Has v ∧ ∀ c ∈ s.covers, Holds c v

theorem step_has {index : Index} {known : Option Known}
    (hknown : ∀ k, known = some k → k.Right p M) {s s' : State} (h : s.Has (p.den M)) {t : Step}
    (ht : step p p.tables index known s t = some s') :
    s'.Has (p.den M) := by
  cases t with
  | shrink r =>
    simp only [step, Option.some.injEq] at ht
    subst ht
    exact ⟨h.1.foldl _ (deduce_sound hp hM h.2 h.1.2 r), h.2⟩
  | learn c hints =>
    simp only [step] at ht
    split at ht
    · next he =>
      simp only [Option.some.injEq] at ht
      subst ht
      refine ⟨h.1, fun d hd => ?_⟩
      rcases Array.mem_push.1 hd with hd | rfl
      · exact h.2 d hd
      · -- If the cover does not hold, then the model is in the cell that was refuted.
        by_contra hc
        have hassume := assume_has h.1 (c := d) fun l hl hmem => hc ⟨l, hl, hmem⟩
        exact absurd he (by rw [Bool.not_eq_true]; exact (replay_has hp hM h.2 hints hassume).1)
    · simp at ht
  | assume c a =>
    simp only [step] at ht
    split at ht
    · next hc =>
      simp only [Option.some.injEq] at ht
      subst ht
      refine ⟨h.1, fun d hd => ?_⟩
      rcases Array.mem_push.1 hd with hd | rfl
      · exact h.2 d hd
      · exact a.covers_sound hp hM hknown d hc
    · simp at ht

omit hp in
/-- Each term has a value of its sort. -/
theorem sorts_has : Root.Has { doms := p.sorts.map domOfSort } (p.den M) := by
  refine ⟨rfl, fun i => ?_⟩
  simp only [Root.get, Array.getD_eq_getD_getElem?, Array.getElem?_map]
  cases hs : p.sorts[i]? with
  | none => exact Dom.mem_any _
  | some o =>
    simp only [Option.map_some, Option.getD_some]
    cases o with
    | none => exact Dom.mem_any _
    | some s =>
      have ht := p.typeof_den hM (i := i) (s := s) (by simp [Problem.sortOf, hs])
      cases s with
      | bool =>
        obtain ⟨b, hb⟩ := eq_boolean_of_typeof ht
        rw [hb]
        exact Dom.mem_num_of (num?_boolean b) (by cases b <;> simp)
      | int =>
        obtain ⟨n, hn⟩ := eq_numeral_of_typeof ht
        rw [hn]
        exact Dom.mem_num_of (num?_numeral n) (Itv.mem_top n)
      | real =>
        obtain ⟨x, hx⟩ := eq_real_of_typeof ht
        rw [hx]
        exact Dom.mem_real_of (Span.mem_top x)
      | string =>
        obtain ⟨t, _, ht⟩ := eq_text_of_typeof ht
        rw [ht]
        exact Dom.mem_text_of (TextSet.has_top t)
      | declared _ | array _ _ | set _ => exact Dom.mem_any _
      | datatype d =>
        obtain ⟨c, us, ss, hf, _, hv⟩ := d.exists_built ht
        rw [hv]
        exact Dom.mem_oneOf.2 ⟨c, d.built?_built c us, by simpa using d.lt_size hf⟩
      | word w =>
        obtain ⟨n, hlt, hn⟩ := eq_wordValue_of_typeof ht
        rw [hn]
        refine Dom.mem_of_allows (num?_wordValue hlt) (Dom.allows_natCast.2
          ⟨Itv.mem_mk.2 ⟨by simp, ?_⟩, Bits.has_zeros.2 (Nat.testBit_lt_two_pow hlt)⟩)
        simp only [Option.some.injEq, forall_eq']
        omega

omit hp in
theorem initial_has (h : p.True M) : (initial p).Has (p.den M) := by
  have hsorts := sorts_has (p := p) hM
  unfold initial
  rw [← Array.foldl_toList]
  have h : ∀ a ∈ p.asserts.toList, p.den M a = .Boolean true :=
    fun a ha => h a (Array.mem_toList_iff.1 ha)
  generalize ({ doms := p.sorts.map domOfSort } : Root) = root at hsorts
  generalize p.asserts.toList = l at h
  induction l generalizing root with
  | nil => exact hsorts
  | cons a l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    exact ih _ (hsorts.meet (by rw [h.1]; exact Dom.mem_bool.2 rfl)) h.2

/-- When the checker accepts, no model makes the assertions true that agrees with the given one. -/
theorem check_sound {index : Index} {steps : Array Step} {model : Option Model}
    (hmodel : ∀ m, model = some m → Agree M m) (h : check p index steps model = true) :
    ¬ p.True M := by
  intro htrue
  have hknown : ∀ k, (model.map fun m => ({ model := m, values := p.values m } : Known)) = some k →
      k.Right p M := by
    intro k hk
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 hk
    exact ⟨hmodel m hm, rfl⟩
  have hinit : State.Has { root := initial p } (p.den M) := ⟨initial_has hM htrue, by simp⟩
  unfold check at h
  dsimp only at h
  generalize (model.map fun m => ({ model := m, values := p.values m } : Known)) = known
    at hknown h
  rw [← Array.foldlM_toList] at h
  generalize ({ root := initial p } : State) = s at hinit h
  generalize steps.toList = l at h
  induction l generalizing s with
  | nil =>
    simp only [List.foldlM_nil, Option.pure_def] at h
    simp [hinit.1.1] at h
  | cons t l ih =>
    simp only [List.foldlM_cons, Option.bind_eq_bind] at h
    cases ht : step p p.tables index known s t with
    | none => simp [ht] at h
    | some s' => exact ih s' (step_has hp hM hknown hinit ht) (by simpa [ht] using h)

/-- What the node says that denies some assertions. -/
theorem denies_sound : ∀ {l : List Nat} {i : Nat}, denies p l i = true →
    (∃ a ∈ l, p.den M a ≠ .Boolean true) → p.den M i = .Boolean true
  | [], _, _, h => by simp at h
  | a :: l, i, h, hex => by
    unfold denies at h
    split at h
    · next x y hi =>
      rw [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨b, c, hargs, hr⟩ := spec_or (spec_node hp hM hi)
      obtain ⟨d, ha, hx⟩ := spec_not (spec_node hp hM h.1)
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs ha
      rw [hr]
      obtain ⟨a', ha', hne⟩ := hex
      rcases List.mem_cons.1 ha' with rfl | ha'
      · have : d = false := by
          by_contra hd
          exact hne (by rw [ha, Bool.eq_true_of_not_eq_false hd])
        rw [hx, this] at hargs
        simp only [Bool.not_false, SmtValue.Boolean.injEq] at hargs
        simp [← hargs.1]
      · have := denies_sound h.2 ⟨a', ha', hne⟩
        rw [this, SmtValue.Boolean.injEq] at hargs
        simp [← hargs.2]
    · simp at h

end

/-- When a certificate is accepted, the assertions hold in some model. -/
theorem Certificate.check_sound {p : Problem} (hp : p.wellFormed = true) {c : Certificate}
    {m : Model} (h : c.check p m = true) : ∃ M, model_wf M ∧ p.True M := by
  simp only [Certificate.check, Bool.and_eq_true, Array.all_eq_true', Bool.or_eq_true, beq_iff_eq,
    List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨hm, hq⟩, hdenies⟩, hasserts⟩, hcheck⟩ := h
  obtain ⟨M, hM, hagree⟩ := exists_agree hm
  refine ⟨M, hM, fun a ha => ?_⟩
  rcases hasserts a ha with hvalue | hopen
  · exact den_of_valueOf hagree a _ hvalue
  · by_contra hne
    refine Cover.check_sound hq hM (fun m' hm' => by cases hm'; exact hagree) hcheck fun i hi => ?_
    obtain rfl : i = c.root := by simpa using hi
    refine denies_sound hq hM hdenies ⟨a, hopen, ?_⟩
    obtain ⟨hlt, _⟩ := p.sortOf_node (p.sortOf_assert hp ha)
    exact fun h => hne ((den_extend p c.nodes M hlt).symm.trans h)

end Eremos.Cover

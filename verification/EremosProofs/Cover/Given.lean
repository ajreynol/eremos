import Eremos.Cover.Axioms
import EremosProofs.Bridge
import EremosProofs.Cover.Position
import EremosProofs.Equality
import EremosProofs.Quantifier

/-!
# What is known of a model that is given

`Known.covers_sound`: the covers about a model that Eremos found hold in every model of Logos
that agrees with it.
-/

namespace Eremos.Cover

open Smtm

theorem spec_and {us : List SmtValue} {w : SmtValue} (h : Op.Spec .and us w) :
    ∃ b c, us = [.Boolean b, .Boolean c] ∧ w = .Boolean (b && c) := by
  cases h; exact ⟨_, _, rfl, rfl⟩

theorem spec_or {us : List SmtValue} {w : SmtValue} (h : Op.Spec .or us w) :
    ∃ b c, us = [.Boolean b, .Boolean c] ∧ w = .Boolean (b || c) := by
  cases h; exact ⟨_, _, rfl, rfl⟩

theorem spec_not {us : List SmtValue} {w : SmtValue} (h : Op.Spec .not us w) :
    ∃ b, us = [.Boolean b] ∧ w = .Boolean !b := by
  cases h; exact ⟨_, rfl, rfl⟩

/-- What is known is right about a model of Logos. -/
structure Known.Right (k : Known) (p : Problem) (M : SmtModel) : Prop where
  agree : Agree M k.model
  values : k.values = p.values k.model

section

variable {p : Problem} (hp : p.wellFormed = true) {M : SmtModel} (hM : model_wf M)
  {k : Known} (hk : k.Right p M)
include hk

theorem den_of_value {i : Nat} {v : Val} (h : k.value i = some v) : p.den M i = v.toSmt := by
  refine den_of_valueOf hk.agree i v ?_
  rw [Known.value, hk.values] at h
  exact h

include hp hM

/-- What an equation with a value says. -/
theorem isValue_iff {a e : Nat} {v : Val} (h : k.isValue p a v e = true) :
    ∃ b, p.den M e = .Boolean b ∧ (b = true ↔ p.den M a = v.toSmt) := by
  unfold Known.isValue at h
  split at h
  · next a' y he =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, hy⟩ := h
    obtain ⟨x, z, b, hargs, hr, hb⟩ := spec_eq (spec_node hp hM he)
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs
    refine ⟨b, hr, ?_⟩
    rw [hb, ← hargs.1, ← hargs.2, den_of_value hk hy]
  · simp at h

theorem areValues_iff : ∀ {l : List (Nat × Val)} {r : Nat}, k.areValues p l r = true →
    ∃ b, p.den M r = .Boolean b ∧ (b = true ↔ ∀ z ∈ l, p.den M z.1 = z.2.toSmt)
  | [], _, h => by simp [Known.areValues] at h
  | [(a, v)], r, h => by
    simpa using isValue_iff hp hM hk (by simpa [Known.areValues] using h)
  | (a, v) :: z :: rest, r, h => by
    simp only [Known.areValues] at h
    split at h
    · next x y hr =>
      rw [Bool.and_eq_true] at h
      obtain ⟨b, hx, hb⟩ := isValue_iff hp hM hk h.1
      obtain ⟨c, hy, hc⟩ := areValues_iff h.2
      obtain ⟨b', c', hargs, hr⟩ := spec_and (spec_node hp hM hr)
      simp only [List.map_cons, List.map_nil, hx, hy, List.cons.injEq, SmtValue.Boolean.injEq,
        and_true] at hargs
      obtain ⟨rfl, rfl⟩ := hargs
      refine ⟨_, hr, ?_⟩
      rw [Bool.and_eq_true, hb, hc, List.forall_mem_cons (a := (a, v))]
    · simp at h

/-- The node says whether the arguments have the values of the row. -/
theorem row_iff {args : List Nat} {key : List Val} {r : Nat} (hlen : args.length = key.length)
    (h : k.areValues p (k.open_ args key) r = true) :
    ∃ b, p.den M r = .Boolean b ∧ (b = true ↔ args.map (p.den M) = key.map Val.toSmt) := by
  obtain ⟨b, hr, hb⟩ := areValues_iff hp hM hk h
  refine ⟨b, hr, hb.trans ?_⟩
  have hopen : (∀ z ∈ k.open_ args key, p.den M z.1 = z.2.toSmt) ↔
      ∀ z ∈ args.zip key, p.den M z.1 = z.2.toSmt := by
    refine ⟨fun h z hz => ?_, fun h z hz => h z (List.mem_filter.1 hz).1⟩
    by_cases hv : k.value z.1 = some z.2
    · exact den_of_value hk hv
    · exact h z (List.mem_filter.2 ⟨hz, by simpa using hv⟩)
  rw [hopen]
  clear hopen hb hr h
  induction args generalizing key with
  | nil => cases key <;> simp_all
  | cons a args ih =>
    cases key with
    | nil => simp at hlen
    | cons v key =>
      rw [List.zip_cons_cons, List.forall_mem_cons, List.map_cons, List.map_cons, List.cons.injEq]
      exact and_congr_right' (ih (by simpa using hlen))

omit hk in
theorem not_notValue {i : Nat} (hi : i < p.nodes.size) : p.den M i ≠ .NotValue := by
  obtain ⟨s, hs⟩ := p.exists_sortOf hp hi
  intro h
  have := p.typeof_den hM hs
  rw [h] at this
  exact s.toSmt_ne_none (this.symm.trans (by simp [__smtx_typeof_value]))

/-- What an equation about an application says. -/
theorem call_iff {e : Nat} {f : Symbol} {args : List Nat} {v : Val}
    (h : k.call p e = some (f, args, v)) :
    args.length = f.params.length ∧ (∀ u ∈ args.map (p.den M), u ≠ .NotValue) ∧
      ∃ b, p.den M e = .Boolean b ∧ (b = true ↔ f.den M (args.map (p.den M)) = v.toSmt) := by
  unfold Known.call at h
  split at h
  · next i y he =>
    split at h
    · next f' ps s args' v' hi hy =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨hlt, hnode⟩ := Array.getElem?_eq_some_iff.1 hi
      obtain ⟨t, ht⟩ := p.exists_sortOf hp hlt
      obtain ⟨_, ss, hop, hargs⟩ := p.sortOf_node ht
      rw [hnode] at hop hargs
      simp only [Op.sort] at hop
      split at hop
      · next hss =>
        refine ⟨by rw [hargs.length_eq, hss.2], ?_, ?_⟩
        · intro u hu
          obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hu
          obtain ⟨_, _, ha'⟩ := Problem.exists_of_mem hargs a ha
          exact not_notValue hp hM (ha'.1.trans hlt)
        · obtain ⟨x, z, b, hxz, hr, hb⟩ := spec_eq (spec_node hp hM he)
          simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hxz
          refine ⟨b, hr, ?_⟩
          rw [hb, ← hxz.1, ← hxz.2, den_of_value hk hy, den_node hp hlt, hnode]
          rw [Op.toSmt, eval_foldl_apply (by simp) (by simp), List.map_map]
          simp only [__smtx_model_eval, Symbol.den]
          rfl
      · simp at hop
    · simp at h
  · simp at h

/-- What an equation about an element of an array says. -/
theorem entry_iff {e j : Nat} {u v : Val} (h : k.entry p e = some (u, j, v)) :
    ∃ b, p.den M e = .Boolean b ∧ (u.toSmt = .Map (mapOf u.toSmt) →
      (b = true ↔ __smtx_map_lookup (mapOf u.toSmt) (p.den M j) = v.toSmt)) := by
  unfold Known.entry at h
  split at h
  · next i y he =>
    split at h
    · next a j' v' hi hy =>
      obtain ⟨u', hu, h⟩ := Option.map_eq_some_iff.1 h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨x, z, b, hxz, hr, hb⟩ := spec_eq (spec_node hp hM he)
      obtain ⟨m, l, hm, hread⟩ := spec_read (spec_node hp hM hi)
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hxz hm
      refine ⟨b, hr, fun hmap => ?_⟩
      rw [den_of_value hk hu, hmap, SmtValue.Map.injEq] at hm
      rw [hb, ← hxz.1, ← hxz.2, den_of_value hk hy, hread, ← hm.1, ← hm.2]
    · next a j' v' hi hy =>
      split at h
      · next u' hu =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨x, z, b, hxz, hr, hb⟩ := spec_eq (spec_node hp hM he)
        obtain ⟨m, l, c, hm, hread, hc⟩ := spec_member (spec_node hp hM hi)
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hxz hm
        refine ⟨b, hr, fun _ => ?_⟩
        rw [den_of_value hk hu, Val.toSmt, SmtValue.Set.injEq] at hm
        rw [hb, ← hxz.1, ← hxz.2, den_of_value hk hy, hread, hm.1, hm.2, hc]
      · simp at h
    · simp at h
  · simp at h

theorem Known.covers_sound (a : Axiom) : ∀ c ∈ k.covers p p.sorts a, Holds c (p.den M) := by
  intro c hc
  cases a with
  | value i =>
    simp only [Known.covers] at hc
    split at hc
    · next d hd =>
      obtain ⟨v, hv, hd⟩ := Option.bind_eq_some_iff.1 hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      refine ⟨(i, d), by simp, ?_⟩
      rw [den_of_value hk hv]
      cases v <;> simp only [Val.dom, Option.some.injEq, reduceCtorEq] at hd <;> subst hd
      · exact Dom.mem_bool.2 rfl
      · next n => exact Dom.mem_num_of (num?_numeral n) (Itv.mem_point.2 rfl)
      · next q => exact Dom.mem_real_of (Span.mem_point q)
      · next s => exact Dom.mem_text_of (TextSet.has_only.2 rfl)
      · next w x => exact Dom.mem_num_of (num?_wordValue x.isLt) (Itv.mem_point.2 rfl)
      · next d c us =>
        exact Dom.mem_oneOf.2 ⟨c, d.built?_built c _, by simp [Nat.testBit_two_pow_self]⟩
    · simp at hc
  | row e r key =>
    simp only [Known.covers] at hc
    split at hc
    · next f args v hcall =>
      split at hc
      · next h =>
        obtain ⟨hlen, hr, hv⟩ := h
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        subst hc
        obtain ⟨hparams, _, b, he, hb⟩ := call_iff hp hM hk hcall
        obtain ⟨c, hr, hc⟩ := row_iff hp hM hk hlen hr
        cases c with
        | false => exact ⟨(r, .bool false), by simp, by rw [hr]; exact Dom.mem_bool.2 rfl⟩
        | true =>
          refine ⟨(e, .bool true), by simp, ?_⟩
          obtain ⟨t, ht, hrow⟩ := Option.bind_eq_some_iff.1 hv
          have := hk.agree.values f key v (by omega) (by simp [Model.apply, ht, hrow])
          rw [he, hb.2 (by rw [hc.1 rfl, this])]
          exact Dom.mem_bool.2 rfl
      · simp at hc
    · simp at hc
  | default e rows =>
    simp only [Known.covers] at hc
    split at hc
    · next f args v hcall =>
      split at hc
      · next t ht =>
        split at hc
        · next h =>
          obtain ⟨rfl, hrows, hall⟩ := h
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          subst hc
          obtain ⟨hparams, hne, b, he, hb⟩ := call_iff hp hM hk hcall
          simp only [List.all_eq_true, decide_eq_true_eq] at hrows hall
          by_cases hrow : ∃ z ∈ rows, p.den M z.1 = .Boolean true
          · obtain ⟨z, hz, hden⟩ := hrow
            refine ⟨(z.1, .bool true), List.mem_append_left _ (List.mem_map.2 ⟨z, hz, rfl⟩), ?_⟩
            rw [hden]
            exact Dom.mem_bool.2 rfl
          · refine ⟨(e, .bool true), by simp, ?_⟩
            rw [he, hb.2 ?_]
            · exact Dom.mem_bool.2 rfl
            by_cases hvs : ∃ vs : List Val, vs.map Val.toSmt = args.map (p.den M)
            · obtain ⟨vs, hvs⟩ := hvs
              have hlen : vs.length = args.length := by simpa using congrArg List.length hvs
              rw [← hvs]
              refine hk.agree.values f vs _ (by omega) ?_
              simp only [Model.apply, ht, Option.some.injEq]
              cases hu : t.rows[vs]? with
              | none => rfl
              | some u =>
                rcases hall (vs, u) (Std.HashMap.mem_toList_iff_getElem?_eq_some.2 hu) with
                  h | h | h | h
                · exact h
                · exact absurd hlen h
                · -- An argument has another value than the row.
                  exfalso
                  obtain ⟨z, hz, hdiffer⟩ := List.any_eq_true.1 h
                  obtain ⟨w, hw, hne⟩ : ∃ w, k.value z.1 = some w ∧ w ≠ z.2 := by
                    cases hw : k.value z.1 with
                    | none => simp [hw] at hdiffer
                    | some w => exact ⟨w, rfl, by simpa [hw] using hdiffer⟩
                  have hden := den_of_value hk hw
                  obtain ⟨j, hj, hz⟩ := List.getElem_of_mem hz
                  have hj' : j < vs.length := by simp at hj; omega
                  have hj'' : j < args.length := by omega
                  have hat : (vs.map Val.toSmt)[j]? = (args.map (p.den M))[j]? := by rw [hvs]
                  simp only [List.getElem?_map, List.getElem?_eq_getElem hj',
                    List.getElem?_eq_getElem hj'', Option.map_some, Option.some.injEq] at hat
                  rw [List.getElem_zip] at hz
                  subst hz
                  simp only at hden hne
                  rw [hden] at hat
                  exact absurd (Val.toSmt_inj hat).symm hne
                · exfalso
                  obtain ⟨z, hz, hkey⟩ := List.any_eq_true.1 h
                  obtain ⟨hlen', hr⟩ := hrows z hz
                  obtain ⟨b, hden, hb⟩ := row_iff hp hM hk hlen' hr
                  refine hrow ⟨z, hz, ?_⟩
                  rw [hden, hb.2 (by rw [← hvs, of_decide_eq_true hkey])]
            · exact hk.agree.others f t _ ht (by simpa using hparams) hne
                fun vs h => hvs ⟨vs, h⟩
        · simp at hc
      · simp at hc
    · simp at hc
  | entry e r index =>
    simp only [Known.covers] at hc
    split at hc
    · next u j v hentry =>
      split at hc
      · next h =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        subst hc
        obtain ⟨b, he, hb⟩ := entry_iff hp hM hk hentry
        obtain ⟨c, hr, hc⟩ := isValue_iff hp hM hk h.1
        obtain ⟨hmap, hread⟩ := Val.read_sound h.2
        cases c with
        | false => exact ⟨(r, .bool false), by simp, by rw [hr]; exact Dom.mem_bool.2 rfl⟩
        | true =>
          refine ⟨(e, .bool true), by simp, ?_⟩
          rw [he, (hb hmap).2 (by rw [hc.1 rfl, hread])]
          exact Dom.mem_bool.2 rfl
      · simp at hc
    · simp at hc
  | elsewhere e rows =>
    simp only [Known.covers] at hc
    split at hc
    · next u j v hentry =>
      split at hc
      · next h =>
        obtain ⟨hbase, hrows, hall⟩ := h
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        subst hc
        obtain ⟨b, he, hb⟩ := entry_iff hp hM hk hentry
        simp only [List.all_eq_true, decide_eq_true_eq] at hrows hall
        by_cases hrow : ∃ z ∈ rows, p.den M z.1 = .Boolean true
        · obtain ⟨z, hz, hden⟩ := hrow
          refine ⟨(z.1, .bool true), List.mem_append_left _ (List.mem_map.2 ⟨z, hz, rfl⟩), ?_⟩
          rw [hden]
          exact Dom.mem_bool.2 rfl
        · refine ⟨(e, .bool true), by simp, ?_⟩
          rw [he, (hb (Val.base_sound hbase).1).2 ?_]
          · exact Dom.mem_bool.2 rfl
          refine Val.lookup_of_entries hbase fun z hz hindex => ?_
          rcases hall z hz with h | h | h
          · exact h
          · exfalso
            cases hw : k.value j with
            | none => simp [hw] at h
            | some w =>
              have := den_of_value hk hw
              rw [← hindex] at this
              simp [hw, Val.toSmt_inj this] at h
          · exfalso
            obtain ⟨y, hy, hkey⟩ := List.any_eq_true.1 h
            obtain ⟨b, hden, hb⟩ := isValue_iff hp hM hk (hrows y hy)
            exact hrow ⟨y, hy, by rw [hden, hb.2 (by rw [← hindex, of_decide_eq_true hkey])]⟩
      · simp at hc
    · simp at hc
  | finite i equations =>
    simp only [Known.covers] at hc
    split at hc
    · next s hs =>
      split at hc
      · next n hn =>
        split at hc
        · next h =>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          subst hc
          have hranges := p.den_ranges hM (i := i) (s := .declared s) hs
          obtain ⟨x, hx⟩ := eq_uvalue_of_typeof hranges.1
          have hcanon := hranges.2
          rw [hx, hk.agree.sorts] at hcanon
          have hmem : x ∈ k.model.sorts s := by
            simpa [__smtx_value_canonical, native_usort_mem] using hcanon
          unfold Model.sorts at hmem
          rw [hn] at hmem
          obtain ⟨j, hj, rfl⟩ := hmem
          simp only [List.all_eq_true, List.mem_range] at h
          obtain ⟨e, he, hvalue⟩ := List.any_eq_true.1 (h j hj)
          obtain ⟨b, hden, hb⟩ := isValue_iff hp hM hk hvalue
          refine ⟨(e, .bool true), List.mem_map_of_mem he, ?_⟩
          rw [hden, hb.2 (by rw [hx, Val.toSmt])]
          exact Dom.mem_bool.2 rfl
        · simp at hc
      · simp at hc
    · simp at hc
  | _ => simp [Known.covers] at hc

end

end Eremos.Cover

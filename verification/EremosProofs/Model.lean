import EremosProofs.Interpretation

/-!
# Models that Eremos finds

`Agree` relates a model that Eremos found to one of Logos, in which each symbol gives the
same values. There is a well-formed one for each (`exists_agree`).
-/

namespace Eremos

open Smtm SmtEval

/-- The values of the declared sorts: as many as the model says, or one for each real number. -/
def Model.sorts (m : Model) : SmtUSortDom := fun s =>
  match m.sizes[s]? with
  | some n => (fun k : ℕ => (k : ModelId)) '' Set.Iio n
  | none => Set.univ

theorem Model.sorts_wf {m : Model} (hm : m.proper = true) : usort_dom_wf m.sorts := by
  intro s
  unfold Model.sorts
  split
  · next n hn =>
    simp only [proper, Bool.and_eq_true, List.all_eq_true] at hm
    have := hm.1 (s, n) (Std.HashMap.mem_toList_iff_getElem?_eq_some.2 hn)
    refine ⟨⟨0, Nat.pos_of_ne_zero (by simpa using this), Nat.cast_zero⟩, fun h => ?_⟩
    exact absurd ((Set.finite_Iio n).image _) h
  · exact ⟨Set.mem_univ _, fun _ n => ⟨(n : ModelId), Set.mem_univ _, le_abs_self _⟩⟩

/-! ## Values -/

/-- The list of an array. For what is not an array, no array of a sort has this list. -/
def mapOf : SmtValue → SmtMap
  | .Map m => m
  | v => .default .None v

theorem mapOf_map (m : SmtMap) : mapOf (.Map m) = m := rfl

mutual

noncomputable def Val.toSmt : Val → SmtValue
  | .bool b => .Boolean b
  | .int n => .Numeral n
  | .real q => .Real q
  | .text s => .Seq (native_pack_string s)
  | .word w x => wordValue w x.toNat
  | .element s n => .UValue s (n : ℝ)
  | .built d c us => d.built c (Val.allToSmt us)
  | .array s e => .Map (.default s.toSmt e.toSmt)
  | .updated i e r => .Map (.cons i.toSmt e.toSmt (mapOf r.toSmt))

noncomputable def Val.allToSmt : List Val → List SmtValue
  | [] => []
  | u :: us => u.toSmt :: allToSmt us

end

theorem Val.allToSmt_eq : ∀ us : List Val, allToSmt us = us.map toSmt
  | [] => rfl
  | u :: us => by rw [allToSmt, allToSmt_eq us, List.map_cons]

theorem Datatype.built_cases (d : Datatype) (c : Nat) (us : List SmtValue) :
    (∃ s dd n, d.built c us = .DtCons s dd n) ∨ ∃ f x, d.built c us = .Apply f x := by
  rcases List.eq_nil_or_concat us with rfl | ⟨us, u, rfl⟩
  · exact .inl ⟨_, _, _, rfl⟩
  · exact .inr ⟨d.built c us, u, by simp only [List.concat_eq_append, built, List.foldl_append]; rfl⟩

theorem Datatype.built_inj' {d e : Datatype} {c k : Nat} {us vs : List SmtValue}
    (h : d.built c us = e.built k vs) : d = e ∧ c = k ∧ us = vs := by
  have hhead := congrArg __smtx_apply_head_value h
  rw [d.head_built, e.head_built, SmtValue.DtCons.injEq] at hhead
  obtain rfl : d = e := by
    obtain ⟨n, b, _⟩ := d
    obtain ⟨m, b', _⟩ := e
    obtain rfl := native_string_lit_inj hhead.1
    obtain rfl := Block.toSmt_inj hhead.2.1
    rfl
  exact ⟨rfl, d.built_inj h⟩

theorem Val.mapOf_ne {v w : Val} {m : SmtMap} (h : w.toSmt = .Map m) : m ≠ .default .None v.toSmt := by
  rintro rfl
  cases w with
  | array s e =>
    simp only [toSmt, SmtValue.Map.injEq, SmtMap.default.injEq] at h
    exact s.toSmt_ne_none h.1
  | built d c us =>
    rcases d.built_cases c (allToSmt us) with ⟨_, _, _, h'⟩ | ⟨_, _, h'⟩ <;> simp [toSmt, h'] at h
  | _ => simp [toSmt] at h

theorem Val.mapOf_inj {v w : Val} (h : mapOf v.toSmt = mapOf w.toSmt) : v.toSmt = w.toSmt := by
  unfold mapOf at h
  split at h <;> split at h
  · next hv _ _ hw => rw [hv, hw, h]
  · next hv _ _ => exact absurd h (Val.mapOf_ne hv)
  · next hw => exact absurd h.symm (Val.mapOf_ne hw)
  · exact (SmtMap.default.inj h).2

mutual

theorem Val.toSmt_inj : ∀ {u v : Val}, u.toSmt = v.toSmt → u = v
  | .bool _, v, h | .int _, v, h | .real _, v, h | .element _ _, v, h => by
    cases v with
    | built d c us =>
      rcases d.built_cases c (allToSmt us) with ⟨_, _, _, h'⟩ | ⟨_, _, h'⟩ <;> simp [toSmt, h'] at h
    | _ => simp_all [toSmt]
  | .text s, v, h => by
    cases v with
    | text t => rw [textValue_inj h]
    | built d c us =>
      rcases d.built_cases c (allToSmt us) with ⟨_, _, _, h'⟩ | ⟨_, _, h'⟩ <;>
        simp [toSmt, h'] at h
    | _ => simp [toSmt] at h
  | .word w x, v, h => by
    cases v with
    | word w' y =>
      simp only [toSmt, SmtValue.Binary.injEq, Nat.cast_inj] at h
      obtain ⟨rfl, h⟩ := h
      rw [BitVec.eq_of_toNat_eq h]
    | built d c us =>
      rcases d.built_cases c (allToSmt us) with ⟨_, _, _, h'⟩ | ⟨_, _, h'⟩ <;> simp [toSmt, h'] at h
    | _ => simp [toSmt] at h
  | .built d c us, v, h => by
    cases v with
    | built e k vs =>
      simp only [toSmt] at h
      obtain ⟨rfl, rfl, hus⟩ := Datatype.built_inj' h
      rw [Val.allToSmt_inj hus]
    | _ =>
      rcases d.built_cases c (allToSmt us) with ⟨_, _, _, h'⟩ | ⟨_, _, h'⟩ <;> simp [toSmt, h'] at h
  | .array s e, v, h => by
    cases v with
    | array t u =>
      simp only [toSmt, SmtValue.Map.injEq, SmtMap.default.injEq] at h
      rw [Srt.toSmt_inj h.1, Val.toSmt_inj h.2]
    | built d c us =>
      rcases d.built_cases c (allToSmt us) with ⟨_, _, _, h'⟩ | ⟨_, _, h'⟩ <;> simp [toSmt, h'] at h
    | _ => simp [toSmt] at h
  | .updated i e r, v, h => by
    cases v with
    | updated j u q =>
      simp only [toSmt, SmtValue.Map.injEq, SmtMap.cons.injEq] at h
      rw [Val.toSmt_inj h.1, Val.toSmt_inj h.2.1, Val.toSmt_inj (r.mapOf_inj h.2.2)]
    | built d c us =>
      rcases d.built_cases c (allToSmt us) with ⟨_, _, _, h'⟩ | ⟨_, _, h'⟩ <;> simp [toSmt, h'] at h
    | _ => simp [toSmt] at h

theorem Val.allToSmt_inj : ∀ {us vs : List Val}, allToSmt us = allToSmt vs → us = vs
  | [], vs, h => by cases vs <;> simp_all [allToSmt]
  | u :: us, vs, h => by
    cases vs with
    | nil => simp [allToSmt] at h
    | cons v vs =>
      simp only [allToSmt, List.cons.injEq] at h
      rw [Val.toSmt_inj h.1, Val.allToSmt_inj h.2]

end

theorem Val.toSmt_ne_notValue (v : Val) : v.toSmt ≠ .NotValue := by
  cases v with
  | built d c us =>
    rcases d.built_cases c (allToSmt us) with ⟨_, _, _, h⟩ | ⟨_, _, h⟩ <;> simp [toSmt, h]
  | _ => simp [toSmt]

theorem Val.toSmt_ne_regLan (v : Val) (r : SmtRegLan) : v.toSmt ≠ .RegLan r := by
  cases v with
  | built d c us =>
    rcases d.built_cases c (allToSmt us) with ⟨_, _, _, h⟩ | ⟨_, _, h⟩ <;> simp [toSmt, h]
  | _ => simp [toSmt]

/-! ### Arrays -/

theorem Val.textBefore_sound : ∀ {s t : Text}, textBefore s t = true →
    SmtValueOrder.Key.lt (SmtValueOrder.seqKey (native_pack_string s))
      (SmtValueOrder.seqKey (native_pack_string t)) = true
  | c :: s, d :: t, h => by
    simp only [textBefore, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at h
    simp only [native_pack_string, List.map_cons, native_pack_seq, SmtValueOrder.seqKey, SmtValueOrder.node,
      SmtValueOrder.fields, SmtValueOrder.Key.lt, SmtValueOrder.valueKey, SmtValueOrder.charKey]
    rcases h with h | ⟨rfl, h⟩
    · simp [h, h.ne]
    · have hlt := textBefore_sound h
      simp only [native_pack_string] at hlt
      simp [hlt, SmtValueOrder.Key.lt_ne hlt]
  | _ :: _, [], _ => by
    simp [native_pack_string, native_pack_seq, SmtValueOrder.seqKey, SmtValueOrder.node, SmtValueOrder.Key.lt]
  | [], _, h => by simp [textBefore] at h

theorem Val.before_sound {u v : Val} (h : u.before v = true) :
    native_vcmp u.toSmt v.toSmt = true := by
  have key : ∀ m n : Int, (if 0 ≤ m then n < 0 ∨ m < n else n < 0 ∧ n < m) →
      SmtValueOrder.Key.lt (SmtValueOrder.intKey m) (SmtValueOrder.intKey n) = true := by
    intro m n h
    rcases m with m | m <;> rcases n with n | n <;>
      simp_all [SmtValueOrder.intKey, SmtValueOrder.node, SmtValueOrder.fields, SmtValueOrder.Key.lt,
        SmtValueOrder.natKey] <;> omega
  cases u <;> cases v <;> simp only [before, Bool.false_eq_true] at h
  · next a b =>
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    simp [h, toSmt, native_vcmp, SmtValueOrder.lt, SmtValueOrder.valueKey, SmtValueOrder.node,
      SmtValueOrder.fields, SmtValueOrder.Key.lt, SmtValueOrder.boolKey]
  · next m n =>
    have hne : SmtValueOrder.intKey m ≠ SmtValueOrder.intKey n :=
      SmtValueOrder.Key.lt_ne (key m n (by split at h <;> simp_all))
    simp [toSmt, native_vcmp, SmtValueOrder.lt, SmtValueOrder.valueKey, SmtValueOrder.node,
      SmtValueOrder.fields, SmtValueOrder.Key.lt, hne, key m n (by split at h <;> simp_all)]
  · next p q =>
    have hlt : (p : ℝ) < q := by simpa using h
    simp [toSmt, native_vcmp, SmtValueOrder.lt, SmtValueOrder.valueKey, SmtValueOrder.node,
      SmtValueOrder.fields, SmtValueOrder.Key.lt, SmtValueOrder.realKey, hlt, hlt.ne]
  · next s t =>
    have hlt := textBefore_sound h
    simp [toSmt, native_vcmp, SmtValueOrder.lt, SmtValueOrder.valueKey, SmtValueOrder.node,
      SmtValueOrder.fields, SmtValueOrder.Key.lt, SmtValueOrder.Key.lt_ne hlt, hlt]
  · next u x v y =>
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨rfl, h⟩ := h
    have hlt := key x.toNat y.toNat (by simp [h])
    simp [toSmt, wordValue, native_vcmp, SmtValueOrder.lt, SmtValueOrder.valueKey,
      SmtValueOrder.node, SmtValueOrder.fields, SmtValueOrder.Key.lt, SmtValueOrder.Key.lt_ne hlt, hlt]
  · next s m t n =>
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨rfl, h⟩ := h
    have hlt : (m : ℝ) < n := by exact_mod_cast h
    simp [toSmt, native_vcmp, SmtValueOrder.lt, SmtValueOrder.valueKey, SmtValueOrder.node,
      SmtValueOrder.fields, SmtValueOrder.Key.lt, SmtValueOrder.modelIdKey, SmtValueOrder.realKey,
      hlt, hlt.ne]

theorem Val.base_sound {d : Val} : ∀ {v : Val}, v.base = some d →
    v.toSmt = .Map (mapOf v.toSmt) ∧ __smtx_map_get_default (mapOf v.toSmt) = d.toSmt
  | .array _ _, h => by cases h; simp [toSmt, mapOf, __smtx_map_get_default]
  | .updated _ _ r, h => by
    simp only [toSmt, mapOf, __smtx_map_get_default, true_and]
    exact (base_sound (v := r) h).2
  | .bool _, h | .int _, h | .real _, h | .text _, h | .word _ _, h | .element _ _, h
  | .built _ _ _, h => by
    simp [base] at h

theorem Val.read_sound {i e : Val} : ∀ {a : Val}, a.read i = some e →
    a.toSmt = .Map (mapOf a.toSmt) ∧ __smtx_map_lookup (mapOf a.toSmt) i.toSmt = e.toSmt
  | .array _ _, h => by cases h; simp [toSmt, mapOf, __smtx_map_lookup]
  | .updated j x r, h => by
    simp only [read] at h
    simp only [toSmt, mapOf, __smtx_map_lookup, ite_veq, true_and]
    split at h
    · next hj => cases h; simp [hj]
    · next hj =>
      rw [ite_eq_right fun h => hj (Val.toSmt_inj h)]
      exact (read_sound (a := r) h).2
  | .bool _, h | .int _, h | .real _, h | .text _, h | .word _ _, h | .element _ _, h
  | .built _ _ _, h => by
    simp [read] at h

/-- An index that is not listed has the element of the others. -/
theorem Val.lookup_of_entries {d : Val} {x : SmtValue} : ∀ {v : Val}, v.base = some d →
    (∀ z ∈ v.entries, z.1.toSmt = x → z.2 = d) → __smtx_map_lookup (mapOf v.toSmt) x = d.toSmt
  | .array _ _, h, _ => by cases h; simp [toSmt, mapOf, __smtx_map_lookup]
  | .updated i e r, h, hall => by
    simp only [entries, List.forall_mem_cons] at hall
    simp only [toSmt, mapOf, __smtx_map_lookup, ite_veq]
    split
    · next hi => rw [hall.1 hi]
    · exact lookup_of_entries (v := r) h hall.2
  | .bool _, h, _ | .int _, h, _ | .real _, h, _ | .text _, h, _ | .word _ _, h, _
  | .element _ _, h, _ | .built _ _ _, h, _ => by simp [base] at h

theorem Val.writeWith_sound {d i e : Val} : ∀ {a b : Val}, a.base = some d →
    a.writeWith d i e = some b →
      b.toSmt = .Map (__smtx_map_update_aux d.toSmt (mapOf a.toSmt) i.toSmt e.toSmt)
  | .array s x, b, _, h => by
    simp only [writeWith, Option.some.injEq] at h
    subst h
    simp only [toSmt, mapOf_map, __smtx_map_update_aux, __smtx_map_update_aux_no_default, ite_veq]
    by_cases hd : d = e
    · simp [hd, toSmt]
    · have hd' : d.toSmt ≠ e.toSmt := fun h => hd (Val.toSmt_inj h)
      simp [hd, hd', toSmt, mapOf_map]
  | .updated j x r, b, ha, h => by
    have hr := (base_sound (v := r) ha).1
    simp only [writeWith] at h
    simp only [toSmt, mapOf_map, __smtx_map_update_aux, __smtx_map_update_aux_no_default, ite_veq,
      ite_vcmp]
    split at h
    · next hj =>
      cases h
      simp only [hj, ite_true]
      by_cases hd : d = e
      · simpa [hd] using hr
      · have hd' : d.toSmt ≠ e.toSmt := fun h => hd (Val.toSmt_inj h)
        simp [hd, hd', toSmt]
    · next hj =>
      rw [ite_eq_right fun h => hj (Val.toSmt_inj h)]
      split at h
      · next hlt =>
        cases h
        rw [ite_eq_left (Val.before_sound hlt)]
        by_cases hd : d = e
        · simp [hd, toSmt]
        · have hd' : d.toSmt ≠ e.toSmt := fun h => hd (Val.toSmt_inj h)
          simp [hd, hd', toSmt, mapOf_map]
      · split at h
        · next hlt =>
          have hlt := Val.before_sound hlt
          have hflip : ¬native_vcmp j.toSmt i.toSmt = true := fun h =>
            vcmp_ne (vcmp_trans h hlt) rfl
          rw [ite_eq_right hflip]
          obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 h
          rw [toSmt, writeWith_sound (a := r) ha hb]
          rfl
        · simp at h
  | .bool _, _, h, _ | .int _, _, h, _ | .real _, _, h, _ | .text _, _, h, _ | .word _ _, _, h, _
  | .element _ _, _, h, _ | .built _ _ _, _, h, _ => by simp [base] at h

theorem Val.write_sound {a i e b : Val} (h : a.write i e = some b) :
    a.toSmt = .Map (mapOf a.toSmt) ∧ b.toSmt = .Map (__smtx_map_update_aux
      (__smtx_map_get_default (mapOf a.toSmt)) (mapOf a.toSmt) i.toSmt e.toSmt) := by
  obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨ha, hbase⟩ := Val.base_sound hd
  exact ⟨ha, by rw [hbase]; exact Val.writeWith_sound hd h⟩

theorem Srt.default_toSmt : ∀ {s : Srt} {v : Val}, s.default = some v →
    v.toSmt = __smtx_type_default s.toSmt
  | .array s t, v, h => by
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 h
    have hu := default_toSmt (s := t) hu
    simp only [toSmt, Val.toSmt, __smtx_type_default, ← hu, ite_veq]
    rw [ite_eq_right u.toSmt_ne_notValue]
  | .bool, _, h | .int, _, h | .real, _, h | .declared _, _, h => by
    cases h
    simp [toSmt, Val.toSmt, __smtx_type_default, native_mk_real, native_id_zero]
  | .string, _, h => by
    cases h
    simp only [toSmt, Val.toSmt, __smtx_type_default]
    rfl
  | .word _, _, h => by
    cases h
    simp [toSmt, Val.toSmt, __smtx_type_default, wordValue, native_nat_to_int]
  | .datatype _, _, h => by simp [default] at h

theorem Srt.infinite_sound {m : Model} {s : Srt} (h : s.infinite m.sizes = true) :
    __smtx_is_finite_type m.sorts s.toSmt = false := by
  cases s <;> simp only [infinite, Bool.false_eq_true] at h
  · simp [toSmt, __smtx_is_finite_type, __smtx_type_bounded]
  · simp [toSmt, __smtx_is_finite_type, __smtx_type_bounded]
  · simp [toSmt, __smtx_is_finite_type, __smtx_type_bounded]
  · next s =>
    have : m.sorts s = Set.univ := by
      unfold Model.sorts
      split
      · next hn => simp [hn] at h
      · rfl
    simpa [toSmt, __smtx_is_finite_type, __smtx_type_bounded, native_ite, native_usort_finite, this]
      using Set.infinite_univ

theorem Val.base_of_srt {s t : Srt} : ∀ {v : Val}, v.srt = .array s t → ∃ d, v.base = some d
  | .array _ e, _ => ⟨e, rfl⟩
  | .updated _ _ r, h => base_of_srt (v := r) h
  | .bool _, h | .int _, h | .real _, h | .text _, h | .word _ _, h | .element _ _, h
  | .built _ _ _, h => by
    simp [srt] at h

mutual

theorem Val.isValueOf {m : Model} : ∀ v : Val, v.proper m.sizes = true →
    IsValueOf m.sorts v.srt.toSmt v.toSmt
  | .bool _, _ | .int _, _ | .real _, _ => by
    simp [IsValueOf, srt, toSmt, Srt.toSmt, __smtx_typeof_value, __smtx_value_canonical]
  | .element s k, h => by
    have : (k : ModelId) ∈ m.sorts s := by
      unfold Model.sorts
      split
      · next n hn => exact ⟨k, by simpa [proper, hn] using h, rfl⟩
      · exact Set.mem_univ _
    simp [IsValueOf, srt, toSmt, Srt.toSmt, __smtx_typeof_value, __smtx_value_canonical,
      native_usort_mem, this]
  | .text _, h => ⟨typeof_text h, canonical_text _ h⟩
  | .word w x, _ => by
    refine ⟨typeof_wordValue x.isLt, ?_⟩
    have := Nat.mod_eq_of_lt x.isLt
    simp only [toSmt, __smtx_value_canonical, native_ite, native_zleq, native_zeq, native_mod_total,
      pow2_natCast, ← Int.natCast_mod, this]
    simp
  | .built d c us, h => by
    simp only [proper, Bool.and_eq_true, beq_iff_eq] at h
    have hus := Val.all_isValueOf us h.2
    refine ⟨d.typeof_built h.1 (hus.imp fun _ _ h => h.1), (d.canonical_built _).2 ?_⟩
    intro u hu
    obtain ⟨_, _, h⟩ := Problem.exists_of_mem hus u hu
    exact h.2

  | .array s e, h => by
    simp only [proper, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨ht, hc⟩ := Val.isValueOf e h.2
    refine ⟨by simp [toSmt, __smtx_typeof_value, __smtx_typeof_map_value, ht, srt, Srt.toSmt], ?_⟩
    simp only [toSmt, __smtx_value_canonical, __smtx_map_canonical, __smtx_map_default_canonical,
      SmtEval.native_and, Bool.and_eq_true, hc, and_true]
    rcases h.1 with h | h
    · simp [Srt.infinite_sound h, native_ite]
    · simp [native_ite, native_veq, ht, ← Srt.default_toSmt h]
  | .updated i e r, h => by
    simp only [proper, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
    obtain ⟨⟨⟨⟨⟨hi, he⟩, hr⟩, hs⟩, hfits⟩, hne⟩ := h
    have hi := Val.isValueOf i hi
    have he := Val.isValueOf e he
    have hr := Val.isValueOf r hr
    rw [hs] at hr
    obtain ⟨d, hd⟩ := Val.base_of_srt hs
    obtain ⟨hmap, hbase⟩ := Val.base_sound hd
    have hr' := hr
    rw [hmap] at hr'
    simp only [IsValueOf, __smtx_typeof_value, __smtx_value_canonical, Srt.toSmt] at hr'
    refine ⟨?_, ?_⟩
    · simp only [toSmt, __smtx_typeof_value, srt, hs, Srt.toSmt]
      exact typeof_cons.2 ⟨hi.1, he.1, hr'.1⟩
    · simp only [toSmt, __smtx_value_canonical]
      refine canonical_cons.2 ⟨hi.2, he.2, hr'.2, ?_, ?_⟩
      · cases r with
        | updated j x q =>
          simp only [toSmt, mapOf, __smtx_map_entries_ordered_after]
          exact Val.before_sound hfits
        | array _ _ => rfl
        | _ => simp [base] at hd
      · rw [hbase]
        intro h
        exact hne (by rw [hd, Val.toSmt_inj h])

theorem Val.all_isValueOf {m : Model} : ∀ us : List Val, Val.allProper m.sizes us = true →
    List.Forall₂ (fun v s => IsValueOf m.sorts (Srt.toSmt s) v) (allToSmt us) (us.map srt)
  | [], _ => .nil
  | u :: us, h => by
    simp only [allProper, Bool.and_eq_true] at h
    exact .cons (Val.isValueOf u h.1) (Val.all_isValueOf us h.2)

end

/-! ## Symbols -/

theorem functionType_inj {ps qs : List Srt} {s t : Srt} (h : functionType ps s = functionType qs t) :
    ps = qs ∧ s = t := by
  induction ps generalizing qs with
  | nil => cases qs with
    | nil => exact ⟨rfl, Srt.toSmt_inj h⟩
    | cons => cases s <;> simp [functionType, Srt.toSmt] at h
  | cons p ps ih => cases qs with
    | nil => cases t <;> simp [functionType, Srt.toSmt] at h
    | cons q qs =>
      simp only [functionType, List.foldr_cons, SmtType.FunType.injEq] at h
      obtain ⟨rfl, rfl⟩ := ih h.2
      rw [Srt.toSmt_inj h.1]
      exact ⟨rfl, rfl⟩

/-- What a symbol gives in Logos for some values. -/
noncomputable def Symbol.den (M : SmtModel) (f : Symbol) (us : List SmtValue) : SmtValue :=
  us.foldl (__smtx_model_eval_apply M)
    (native_model_lookup M (native_string_lit f.name) (functionType f.params f.result))

/-- `M` gives each symbol the values that `m` gives it. -/
structure Agree (M : SmtModel) (m : Model) : Prop where
  values : ∀ (f : Symbol) (vs : List Val) (v : Val), vs.length = f.params.length →
    m.apply f vs = some v → f.den M (vs.map Val.toSmt) = v.toSmt
  /-- Most values cannot be computed with, so a table has no rows for them. -/
  others : ∀ (f : Symbol) (t : Table) (us : List SmtValue), m.tables[f]? = some t →
    us.length = f.params.length → (∀ u ∈ us, u ≠ .NotValue) →
    (∀ vs : List Val, vs.map Val.toSmt ≠ us) → f.den M us = t.default.toSmt
  sorts : M.usortDom = m.sorts

theorem Srt.default_spec {m : Model} (hm : m.proper = true) : ∀ {s : Srt} {v : Val},
    s.default = some v → v.srt = s ∧ v.proper m.sizes = true
  | .array s t, v, h => by
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨hsort, hproper⟩ := default_spec hm (s := t) hu
    simp [Val.srt, Val.proper, hsort, hu, hproper]
  | .declared s, v, h => by
    cases h
    refine ⟨rfl, ?_⟩
    cases hn : m.sizes[s]? with
    | none => simp [Val.proper, hn]
    | some n =>
      simp only [Model.proper, Bool.and_eq_true, List.all_eq_true] at hm
      have := hm.1 (s, n) (Std.HashMap.mem_toList_iff_getElem?_eq_some.2 hn)
      simpa [Val.proper, hn] using Nat.pos_of_ne_zero (by simpa using this)
  | .bool, _, h | .int, _, h | .real, _, h | .string, _, h | .word _, _, h => by
    cases h
    simp [Val.srt, Val.proper, Text.valid]
  | .datatype _, _, h => by simp [default] at h

theorem Model.table_spec {m : Model} (hm : m.proper = true) {f : Symbol} {t : Table}
    (ht : m.tables[f]? = some t) : (t.default.srt = f.result ∧ t.default.proper m.sizes = true) ∧
      ∀ (vs : List Val) (v : Val), t.rows[vs]? = some v → v.srt = f.result ∧ v.proper m.sizes = true := by
  simp only [proper, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hm
  obtain ⟨hdefault, hrows⟩ := hm.2 (f, t) (Std.HashMap.mem_toList_iff_getElem?_eq_some.2 ht)
  exact ⟨hdefault, fun vs v hv =>
    hrows (vs, v) (Std.HashMap.mem_toList_iff_getElem?_eq_some.2 hv)⟩

theorem Model.apply_spec {m : Model} (hm : m.proper = true) {f : Symbol} {vs : List Val} {v : Val}
    (h : m.apply f vs = some v) : v.srt = f.result ∧ v.proper m.sizes = true := by
  unfold apply at h
  split at h
  · next t ht =>
    obtain ⟨hdefault, hrows⟩ := table_spec hm ht
    cases hv : t.rows[vs]? with
    | none => simp only [hv, Option.getD_none, Option.some.injEq] at h; exact h ▸ hdefault
    | some u =>
      simp only [hv, Option.getD_some, Option.some.injEq] at h
      exact h ▸ hrows vs u hv
  · exact Srt.default_spec hm h

/-- What a model gives a symbol for any values of Logos. -/
def Model.Gives (m : Model) (f : Symbol) (us : List SmtValue) (v : Val) : Prop :=
  (∃ vs : List Val, vs.map Val.toSmt = us ∧ m.apply f vs = some v) ∨
    (∀ vs : List Val, vs.map Val.toSmt ≠ us) ∧ ∃ t, m.tables[f]? = some t ∧ t.default = v

theorem Model.Gives.unique {m : Model} {f : Symbol} {us : List SmtValue} {v w : Val}
    (hv : m.Gives f us v) (hw : m.Gives f us w) : v = w := by
  rcases hv with ⟨vs, hvs, hv⟩ | ⟨hv, t, ht, rfl⟩ <;> rcases hw with ⟨ws, hws, hw⟩ | ⟨hw, t', ht', rfl⟩
  · obtain rfl : vs = ws :=
      List.map_injective_iff.2 (fun _ _ => Val.toSmt_inj) (hvs.trans hws.symm)
    exact Option.some.inj (hv.symm.trans hw)
  · exact absurd hvs (hw vs)
  · exact absurd hws (hv ws)
  · rw [ht, Option.some.injEq] at ht'
    rw [ht']

theorem exists_agree {m : Model} (hm : m.proper = true) : ∃ M, model_wf M ∧ Agree M m := by
  classical
  let given (c : Call) (v : Val) : Prop := ∃ f : Symbol,
    native_string_lit f.name = c.name ∧ functionType f.params f.result = c.type ∧
      m.Gives f c.args v
  let F : Meaning := fun c => if h : ∃ v, given c v then h.choose.toSmt else .NotValue
  have key : ∀ (f : Symbol) (us : List SmtValue) (v : Val), us.length = f.params.length →
      (∀ u ∈ us, u ≠ .NotValue) → m.Gives f us v → f.den (F.model m.sorts) us = v.toSmt := by
    intro f us v hlen hus hv
    have hF : F ⟨native_string_lit f.name, functionType f.params f.result, us⟩ = v.toSmt := by
      have h : ∃ v, given ⟨native_string_lit f.name, functionType f.params f.result, us⟩ v :=
        ⟨v, f, rfl, rfl, hv⟩
      obtain ⟨⟨name, ps, s⟩, hname, htype, hv'⟩ := h.choose_spec
      obtain ⟨rfl, rfl⟩ := functionType_inj htype
      obtain rfl := native_string_lit_inj hname
      simp only [F, dite_eq_left h]
      rw [hv.unique hv']
    have hspec : v.srt = f.result ∧ v.proper m.sizes = true := by
      rcases hv with ⟨vs, _, hv⟩ | ⟨_, t, ht, rfl⟩
      · exact Model.apply_spec hm hv
      · exact (Model.table_spec hm ht).1
    have := F.apply_eq m.sorts f.result f.params
      ⟨native_string_lit f.name, functionType f.params f.result, []⟩ us hlen hus
      (by rw [List.nil_append, hF, ← hspec.1]; exact v.isValueOf hspec.2)
    rw [List.nil_append, hF] at this
    exact this
  refine ⟨F.model m.sorts, F.model_wf _ (Model.sorts_wf hm), fun f vs v hlen hv => ?_,
    fun f t us ht hlen hus hno => ?_, rfl⟩
  · exact key f _ v (by simpa using hlen) (by simp [Val.toSmt_ne_notValue]) (.inl ⟨vs, rfl, hv⟩)
  · exact key f us _ hlen hus (.inr ⟨hno, t, ht, rfl⟩)

end Eremos

import EremosProofs.Interpretation

/-!
# Models that Eremos finds

`Agree` relates a model that Eremos found to one of Logos, in which each symbol gives the
same values. There is a well-formed one for each (`exists_agree`).
-/

namespace Eremos

open Smtm SmtEval

/-- Every uninterpreted sort has the size of the reals. -/
def realUSorts : SmtUSortDom := fun _ => Set.univ

theorem realUSorts_wf : usort_dom_wf realUSorts := fun _ =>
  ⟨Set.mem_univ _, fun _ n => ⟨(n : ModelId), Set.mem_univ _, le_abs_self _⟩⟩

/-! ## Values -/

mutual

noncomputable def Val.toSmt : Val → SmtValue
  | .bool b => .Boolean b
  | .int n => .Numeral n
  | .word w x => wordValue w x.toNat
  | .element s n => .UValue s (n : ℝ)
  | .built d c us => d.built c (Val.allToSmt us)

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

mutual

theorem Val.toSmt_inj : ∀ {u v : Val}, u.toSmt = v.toSmt → u = v
  | .bool _, v, h | .int _, v, h | .element _ _, v, h => by
    cases v with
    | built d c us =>
      rcases d.built_cases c (allToSmt us) with ⟨_, _, _, h'⟩ | ⟨_, _, h'⟩ <;> simp [toSmt, h'] at h
    | _ => simp_all [toSmt]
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

mutual

theorem Val.isValueOf : ∀ v : Val, v.proper = true → IsValueOf realUSorts v.srt.toSmt v.toSmt
  | .bool _, _ | .int _, _ => by
    simp [IsValueOf, srt, toSmt, Srt.toSmt, __smtx_typeof_value, __smtx_value_canonical]
  | .element _ _, _ => by
    simp [IsValueOf, srt, toSmt, Srt.toSmt, __smtx_typeof_value, __smtx_value_canonical,
      native_usort_mem, realUSorts]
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

theorem Val.all_isValueOf : ∀ us : List Val, Val.allProper us = true →
    List.Forall₂ (fun v s => IsValueOf realUSorts (Srt.toSmt s) v) (allToSmt us) (us.map srt)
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

/-- Where `m` gives a value for a symbol, `M` gives the same one. -/
def Agree (M : SmtModel) (m : Model) : Prop :=
  ∀ (f : Symbol) (vs : List Val) (v : Val), vs.length = f.params.length → m.apply f vs = some v →
    f.den M (vs.map Val.toSmt) = v.toSmt

theorem Srt.default_spec {s : Srt} {v : Val} (h : s.default = some v) :
    v.srt = s ∧ v.proper = true := by
  cases s <;> simp [Srt.default] at h <;> subst h <;> simp [Val.srt, Val.proper]

theorem Model.apply_spec {m : Model} (hm : m.proper = true) {f : Symbol} {vs : List Val} {v : Val}
    (h : m.apply f vs = some v) : v.srt = f.result ∧ v.proper = true := by
  unfold apply at h
  split at h
  · next t ht =>
    simp only [proper, List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at hm
    obtain ⟨hdefault, hrows⟩ := hm (f, t) (Std.HashMap.mem_toList_iff_getElem?_eq_some.2 ht)
    cases hv : t.rows[vs]? with
    | none => simp only [hv, Option.getD_none, Option.some.injEq] at h; exact h ▸ hdefault
    | some u =>
      simp only [hv, Option.getD_some, Option.some.injEq] at h
      exact h ▸ hrows (vs, u) (Std.HashMap.mem_toList_iff_getElem?_eq_some.2 hv)
  · exact Srt.default_spec h

theorem exists_agree {m : Model} (hm : m.proper = true) : ∃ M, model_wf M ∧ Agree M m := by
  classical
  let given (c : Call) (v : Val) : Prop := ∃ (f : Symbol) (vs : List Val),
    native_string_lit f.name = c.name ∧ functionType f.params f.result = c.type ∧
      vs.map Val.toSmt = c.args ∧ m.apply f vs = some v
  let F : Meaning := fun c => if h : ∃ v, given c v then h.choose.toSmt else .NotValue
  refine ⟨F.model realUSorts, F.model_wf _ realUSorts_wf, fun f vs v hlen hv => ?_⟩
  have hF : F ⟨native_string_lit f.name, functionType f.params f.result, vs.map Val.toSmt⟩ =
      v.toSmt := by
    have h : ∃ v, given ⟨native_string_lit f.name, functionType f.params f.result,
      vs.map Val.toSmt⟩ v := ⟨v, f, vs, rfl, rfl, rfl, hv⟩
    obtain ⟨⟨name, ps, s⟩, vs', hname, htype, hargs, hv'⟩ := h.choose_spec
    have hvs : vs' = vs := List.map_injective_iff.2 (fun _ _ => Val.toSmt_inj) hargs
    obtain ⟨rfl, rfl⟩ := functionType_inj htype
    obtain rfl := native_string_lit_inj hname
    rw [hvs, hv, Option.some.injEq] at hv'
    simp only [F, dite_eq_left h, ← hv']
  obtain ⟨hsrt, hproper⟩ := Model.apply_spec hm hv
  have := F.apply_eq realUSorts f.result f.params
    ⟨native_string_lit f.name, functionType f.params f.result, []⟩ (vs.map Val.toSmt)
    (by simpa using hlen) (by simp [Val.toSmt_ne_notValue])
    (by rw [List.nil_append, hF, ← hsrt]; exact v.isValueOf hproper)
  rw [List.nil_append, hF] at this
  exact this

end Eremos

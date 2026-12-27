import EremosProofs.Meaning

/-!
# Sorts and Logos's types

* `Srt.toSmt_inj`: different sorts are different types.
* `Srt.type_wf`: Logos accepts the type of every sort, which includes that it has values.
* `Datatype.typeof_constructor`, `Datatype.typeof_selector`: `Datatype.fields` are the
  types that Logos gives the arguments of a constructor and the results of selectors.
-/

namespace Eremos

open Smtm SmtEval

theorem native_string_lit_inj {s t : String} (h : native_string_lit s = native_string_lit t) :
    s = t := by
  have : s.toList = t.toList :=
    (List.map_inj_right fun _ _ h => Char.toNat_inj.1 h).1 h
  exact String.toList_inj.1 this

theorem native_string_lit_ne {s t : String} (h : s ≠ t) :
    native_string_lit s ≠ native_string_lit t := fun h' => h (native_string_lit_inj h')

/-! ## Different sorts are different types -/

mutual

theorem Field.toSmt_inj : ∀ {f g : Field}, f.toSmt = g.toSmt → f = g
  | .bool, g, h | .int, g, h | .real, g, h | .string, g, h | .word _, g, h | .declared _, g, h => by
    cases g <;> simp_all [Field.toSmt]
  | .inner n, g, h => by
    cases g <;> simp only [Field.toSmt, SmtType.TypeRef.injEq, reduceCtorEq] at h
    rw [native_string_lit_inj h]
  | .outer n b, g, h => by
    cases g <;> simp only [Field.toSmt, SmtType.Datatype.injEq, reduceCtorEq] at h
    rw [native_string_lit_inj h.1, Block.toSmt_inj h.2]
  | .array f f', g, h => by
    cases g <;> simp only [Field.toSmt, SmtType.Map.injEq, reduceCtorEq] at h
    rw [Field.toSmt_inj h.1, Field.toSmt_inj h.2]
  | .set f, g, h => by
    cases g <;> simp only [Field.toSmt, SmtType.Set.injEq, reduceCtorEq] at h
    rw [Field.toSmt_inj h]

theorem Fields.toSmt_inj : ∀ {fs gs : Fields}, fs.toSmt = gs.toSmt → fs = gs
  | .nil, gs, h => by cases gs <;> simp_all [Fields.toSmt]
  | .cons f fs, gs, h => by
    cases gs <;> simp only [Fields.toSmt, SmtDatatypeCons.cons.injEq, reduceCtorEq] at h
    rw [Field.toSmt_inj h.1, Fields.toSmt_inj h.2]

theorem Constructors.toSmt_inj : ∀ {cs ds : Constructors}, cs.toSmt = ds.toSmt → cs = ds
  | .nil, ds, h => by cases ds <;> simp_all [Constructors.toSmt]
  | .cons fs cs, ds, h => by
    cases ds <;> simp only [Constructors.toSmt, SmtDatatype.sum.injEq, reduceCtorEq] at h
    rw [Fields.toSmt_inj h.1, Constructors.toSmt_inj h.2]

theorem Block.toSmt_inj : ∀ {b c : Block}, b.toSmt = c.toSmt → b = c
  | .nil, c, h => by cases c <;> simp_all [Block.toSmt]
  | .cons n cs b, c, h => by
    cases c <;> simp only [Block.toSmt, SmtDatatypeDecl.cons.injEq, reduceCtorEq] at h
    rw [native_string_lit_inj h.1, Constructors.toSmt_inj h.2.1, Block.toSmt_inj h.2.2]

end

theorem Srt.toSmt_inj {s t : Srt} (h : s.toSmt = t.toSmt) : s = t := by
  induction s generalizing t with
  | datatype d =>
    cases t <;> simp only [toSmt, SmtType.Datatype.injEq, reduceCtorEq] at h
    next e =>
      obtain ⟨n, b, _⟩ := d
      obtain ⟨m, c, _⟩ := e
      obtain rfl := native_string_lit_inj h.1
      obtain rfl := Block.toSmt_inj h.2
      rfl
  | array s t hs ht =>
    cases t <;> simp only [toSmt, SmtType.Map.injEq, reduceCtorEq] at h
    rw [hs h.1, ht h.2]
  | set s hs =>
    cases t <;> simp only [toSmt, SmtType.Set.injEq, reduceCtorEq] at h
    rw [hs h]
  | _ => cases t <;> simp_all [toSmt]

/-! ## Logos accepts every sort -/

theorem Block.toSmt_find (n : String) : ∀ b : Block, __smtx_dd_lookup (native_string_lit n) b.toSmt =
    ((b.find n).map Constructors.toSmt).getD .null
  | .nil => rfl
  | .cons m cs b => by
    simp only [Block.toSmt, __smtx_dd_lookup, native_ite, native_streq, Block.find, decide_eq_true_eq]
    by_cases h : n = m
    · simp [h]
    · simp [h, native_string_lit_ne h, toSmt_find n b]

theorem Block.toSmt_has (n : String) :
    ∀ b : Block, __smtx_dd_has_dt (native_string_lit n) b.toSmt = b.has n
  | .nil => rfl
  | .cons m cs b => by
    have ih := toSmt_has n b
    simp only [Block.has] at ih
    simp only [Block.toSmt, __smtx_dd_has_dt, SmtEval.native_or, native_streq, Block.has, Block.find,
      ih]
    by_cases h : n = m
    · simp [h]
    · simp [h, native_string_lit_ne h]

theorem Field.ne_inner {f : Field} (h : f.closed = true) (n : String) : f ≠ .inner n := by
  rintro rfl
  simp [Field.closed] at h

mutual

theorem Field.inhabited : ∀ (f : Field) (all : Block), f.valid all = true → (∀ n, f ≠ .inner n) →
    __smtx_inhabited_type f.toSmt = true
  | .bool, _, _, _ | .int, _, _, _ | .real, _, _, _ | .string, _, _, _ | .word _, _, _, _
  | .declared _, _, _, _ => by
    simp [Field.toSmt, __smtx_inhabited_type]
  | .inner n, _, _, h => absurd rfl (h n)
  | .outer n b, _, h, _ => by
    simp only [Field.valid, Bool.and_eq_true] at h
    rw [Field.toSmt, __smtx_inhabited_type]
    exact Block.inhabited b b h.2 n h.1
  | .array f g, all, h, _ => by
    simp only [Field.valid, Bool.and_eq_true] at h
    rw [Field.toSmt, __smtx_inhabited_type]
    exact Field.inhabited g all h.2 (Field.ne_inner h.1.1.2)
  | .set f, _, _, _ => by simp [Field.toSmt, __smtx_inhabited_type]

theorem Fields.inhabited : ∀ (fs : Fields) (all rest : Block), fs.valid all = true →
    fs.grounded rest = true →
    (∀ n, rest.has n = true → __smtx_decl_inhabited (native_string_lit n) rest.toSmt = true) →
    __smtx_dt_cons_inhabited fs.toSmt rest.toSmt = true
  | .nil, _, _, _, _, _ => by simp [Fields.toSmt, __smtx_dt_cons_inhabited]
  | .cons f fs, all, rest, hv, hg, hrest => by
    simp only [Fields.valid, Bool.and_eq_true] at hv
    by_cases hf : ∃ n, f = .inner n
    · obtain ⟨n, rfl⟩ := hf
      simp only [Fields.grounded, Bool.and_eq_true] at hg
      simp only [Fields.toSmt, Field.toSmt, __smtx_dt_cons_inhabited, SmtEval.native_and,
        Bool.and_eq_true]
      exact ⟨hrest n hg.1, Fields.inhabited fs all rest hv.2 hg.2 hrest⟩
    · simp only [not_exists] at hf
      have h := Field.inhabited f all hv.1 hf
      have hg : fs.grounded rest = true := by
        cases f <;> first | exact absurd rfl (hf _) | simpa [Fields.grounded] using hg
      have hs := Fields.inhabited fs all rest hv.2 hg hrest
      cases f <;> first
        | exact absurd rfl (hf _)
        | (simp only [Fields.toSmt, Field.toSmt] at h ⊢
           simp [__smtx_dt_cons_inhabited, SmtEval.native_and, h, hs])

theorem Constructors.inhabited : ∀ (cs : Constructors) (all rest : Block), cs.valid all = true →
    cs.grounded rest = true →
    (∀ n, rest.has n = true → __smtx_decl_inhabited (native_string_lit n) rest.toSmt = true) →
    __smtx_dt_inhabited cs.toSmt rest.toSmt = true
  | .nil, _, _, _, hg, _ => by simp [Constructors.grounded] at hg
  | .cons fs cs, all, rest, hv, hg, hrest => by
    simp only [Constructors.valid, Bool.and_eq_true] at hv
    simp only [Constructors.grounded, Bool.or_eq_true] at hg
    simp only [Constructors.toSmt, __smtx_dt_inhabited, SmtEval.native_or, Bool.or_eq_true]
    exact hg.imp (Fields.inhabited fs all rest hv.1 · hrest)
      (Constructors.inhabited cs all rest hv.2 · hrest)

theorem Block.inhabited : ∀ (b all : Block), b.validIn all = true → ∀ n, b.has n = true →
    __smtx_decl_inhabited (native_string_lit n) b.toSmt = true
  | .nil, _, _, n, h => by simp [Block.has, Block.find] at h
  | .cons m cs b, all, hv, n, h => by
    simp only [Block.validIn, Bool.and_eq_true] at hv
    have hb := Block.inhabited b all hv.2
    simp only [Block.toSmt, __smtx_decl_inhabited, native_ite, native_streq, decide_eq_true_eq]
    split
    · exact Constructors.inhabited cs all b hv.1.1.1 hv.1.1.2 hb
    · next hn =>
      refine hb n ?_
      simp only [Block.has, Block.find] at h
      split at h
      · next h' => exact absurd (congrArg native_string_lit h') hn
      · exact h

end

mutual

theorem Field.type_wf_rec : ∀ (f : Field) (all : Block), f.valid all = true → (∀ n, f ≠ .inner n) →
    __smtx_type_wf_rec f.toSmt = true
  | .bool, _, _, _ | .int, _, _, _ | .real, _, _, _ | .string, _, _, _ | .word _, _, _, _
  | .declared _, _, _, _ => by
    simp [Field.toSmt, __smtx_type_wf_rec, __smtx_inhabited_type, SmtEval.native_and]
  | .inner n, _, _, h => absurd rfl (h n)
  | .outer n b, _, h, _ => by
    simp only [Field.valid, Bool.and_eq_true] at h
    simp only [Field.toSmt, __smtx_type_wf_rec, SmtEval.native_and, Block.toSmt_has, h.1,
      Bool.true_and]
    exact Block.decl_wf_rec b b h.2 (Block.inhabited b b h.2)
  | .array f g, all, h, _ => by
    simp only [Field.valid, Bool.and_eq_true] at h
    obtain ⟨⟨⟨hf, hg⟩, hf'⟩, hg'⟩ := h
    simp [Field.toSmt, __smtx_type_wf_rec, SmtEval.native_and,
      Field.inhabited f all hf' (Field.ne_inner hf), Field.inhabited g all hg' (Field.ne_inner hg),
      Field.type_wf_rec f all hf' (Field.ne_inner hf),
      Field.type_wf_rec g all hg' (Field.ne_inner hg)]
  | .set f, all, h, _ => by
    simp only [Field.valid, Bool.and_eq_true] at h
    simp [Field.toSmt, __smtx_type_wf_rec, SmtEval.native_and,
      Field.inhabited f all h.2 (Field.ne_inner h.1), Field.type_wf_rec f all h.2 (Field.ne_inner h.1)]

theorem Fields.cons_wf_rec : ∀ (fs : Fields) (all : Block), fs.valid all = true →
    __smtx_dt_cons_wf_rec all.toSmt fs.toSmt = true
  | .nil, _, _ => by simp [Fields.toSmt, __smtx_dt_cons_wf_rec]
  | .cons f fs, all, hv => by
    simp only [Fields.valid, Bool.and_eq_true] at hv
    have hs := Fields.cons_wf_rec fs all hv.2
    by_cases hf : ∃ n, f = .inner n
    · obtain ⟨n, rfl⟩ := hf
      simp only [Field.valid] at hv
      simp [Fields.toSmt, Field.toSmt, __smtx_dt_cons_wf_rec, SmtEval.native_and, Block.toSmt_has, hv.1,
        hs]
    · simp only [not_exists] at hf
      have h := Field.inhabited f all hv.1 hf
      have h' := Field.type_wf_rec f all hv.1 hf
      cases f <;> first
        | exact absurd rfl (hf _)
        | (simp only [Fields.toSmt, Field.toSmt] at h h' ⊢
           simp [__smtx_dt_cons_wf_rec, SmtEval.native_and, h, h', hs])

theorem Constructors.dt_wf_rec : ∀ (cs : Constructors) (all : Block), cs.valid all = true →
    __smtx_dt_wf_rec all.toSmt cs.toSmt = true
  | .nil, _, _ => by simp [Constructors.toSmt, __smtx_dt_wf_rec]
  | .cons fs cs, all, hv => by
    simp only [Constructors.valid, Bool.and_eq_true] at hv
    simp [Constructors.toSmt, __smtx_dt_wf_rec, SmtEval.native_and, Fields.cons_wf_rec fs all hv.1,
      Constructors.dt_wf_rec cs all hv.2]

theorem Block.decl_wf_rec : ∀ (b all : Block), b.validIn all = true →
    (∀ n, b.has n = true → __smtx_decl_inhabited (native_string_lit n) all.toSmt = true) →
    __smtx_decl_wf_rec all.toSmt b.toSmt = true
  | .nil, _, _, _ => by simp [Block.toSmt, __smtx_decl_wf_rec]
  | .cons m cs b, all, hv, hall => by
    simp only [Block.validIn, Bool.and_eq_true, Bool.not_eq_true'] at hv
    have h := hall m (by simp [Block.has, Block.find])
    have hb := Block.decl_wf_rec b all hv.2 fun n hn => hall n <| by
      simp only [Block.has, Block.find] at hn ⊢
      split <;> simp_all
    simp [Block.toSmt, __smtx_decl_wf_rec, SmtEval.native_and, SmtEval.native_not, Block.toSmt_has,
      Constructors.dt_wf_rec cs all hv.1.1.1, __smtx_inhabited_type, h, hb, hv.1.2]

end

theorem Datatype.type_wf_component (d : Datatype) :
    __smtx_type_wf_component (Srt.datatype d).toSmt = true := by
  obtain ⟨n, b, h⟩ := d
  have h : (Field.outer n b).valid b = true := by simpa [Field.valid] using h
  exact Bool.and_eq_true_iff.2 ⟨Field.inhabited (.outer n b) b h (by simp),
    Field.type_wf_rec (.outer n b) b h (by simp)⟩

/-- A sort of Eremos can be the type of a parameter. -/
theorem Srt.type_wf_component (s : Srt) : __smtx_type_wf_component s.toSmt = true := by
  induction s with
  | datatype d => exact d.type_wf_component
  | array s t hs ht =>
    simp only [__smtx_type_wf_component, SmtEval.native_and, Bool.and_eq_true] at hs ht
    simp [toSmt, __smtx_type_wf_component, SmtEval.native_and, __smtx_type_wf_rec,
      __smtx_inhabited_type, hs, ht]
  | set s hs =>
    simp only [__smtx_type_wf_component, SmtEval.native_and, Bool.and_eq_true] at hs
    simp [toSmt, __smtx_type_wf_component, SmtEval.native_and, __smtx_type_wf_rec,
      __smtx_inhabited_type, hs]
  | _ => simp [toSmt, __smtx_type_wf_component, SmtEval.native_and, __smtx_type_wf_rec,
      __smtx_inhabited_type]

/-- A constant of any sort of Eremos has a value of that sort. -/
theorem Srt.type_wf (s : Srt) : __smtx_type_wf s.toSmt = true := by
  have h := s.type_wf_component
  cases s <;> simpa only [toSmt, __smtx_type_wf] using h

theorem functionType_wf (ps : List Srt) (s : Srt) : __smtx_type_wf (functionType ps s) = true := by
  induction ps with
  | nil => exact s.type_wf
  | cons p ps ih =>
    simp only [functionType, List.foldr_cons, __smtx_type_wf, SmtEval.native_and, Bool.and_eq_true]
    exact ⟨p.type_wf_component, ih⟩

/-- No sort of Eremos is the type of regular expressions, on which Logos defines
equality differently. -/
theorem Srt.toSmt_ne_regLan (s : Srt) : s.toSmt ≠ .RegLan := by cases s <;> simp [toSmt]

theorem Srt.toSmt_ne_none (s : Srt) : s.toSmt ≠ .None := by cases s <;> simp [toSmt]

/-! ## Constructors and selectors -/

/-- The type of a constructor that still expects arguments of these sorts. -/
def constructorType (T : SmtType) (ss : List Srt) : SmtType :=
  ss.foldr (fun s U => .DtcAppType s.toSmt U) T

theorem Field.toSmt_srt {all : Block} (hall : all.validIn all = true) :
    ∀ {f : Field} (h : f.valid all = true), f.closed = true → (f.srt all hall h).toSmt = f.toSmt
  | .inner _, _, h => by simp [Field.closed] at h
  | .array f g, h, _ => by
    have h' := h
    simp only [Field.valid, Bool.and_eq_true] at h'
    simp only [Field.srt, Field.toSmt, Srt.toSmt, toSmt_srt hall h'.1.2 h'.1.1.1,
      toSmt_srt hall h'.2 h'.1.1.2]
  | .set f, h, _ => by
    have h' := h
    simp only [Field.valid, Bool.and_eq_true] at h'
    simp only [Field.srt, Field.toSmt, Srt.toSmt, toSmt_srt hall h'.2 h'.1]
  | .bool, _, _ | .int, _, _ | .real, _, _ | .string, _, _ | .word _, _, _ | .declared _, _, _
  | .outer _ _, _, _ => by
    simp [Field.srt, Field.toSmt, Srt.toSmt]

theorem Field.resolve {all : Block} (hall : all.validIn all = true) {f : Field}
    (h : f.valid all = true) (fs : SmtDatatypeCons) :
    __smtx_dtc_resolve (.cons f.toSmt fs) all.toSmt =
      .cons (f.srt all hall h).toSmt (__smtx_dtc_resolve fs all.toSmt) := by
  by_cases hf : f.closed = true
  · rw [Field.toSmt_srt hall h hf]
    cases f <;> simp_all [Field.toSmt, Field.closed, __smtx_dtc_resolve]
  · cases f <;> simp_all [Field.toSmt, Field.closed, Field.srt, Srt.toSmt, __smtx_dtc_resolve]

section

variable {all : Block} (hall : all.validIn all = true)

theorem Fields.typeof_constructor (T : SmtType) (cs : SmtDatatype) :
    ∀ {fs : Fields} (h : fs.valid all = true),
      __smtx_typeof_dt_cons_value_rec T (.sum (__smtx_dtc_resolve fs.toSmt all.toSmt) cs) 0 =
        constructorType T (fs.srts all hall h)
  | .nil, _ => by
    simp [Fields.toSmt, __smtx_dtc_resolve, __smtx_typeof_dt_cons_value_rec, Fields.srts,
      constructorType]
  | .cons f fs, h => by
    rw [Fields.toSmt, Field.resolve hall (by simp_all [Fields.valid]),
      __smtx_typeof_dt_cons_value_rec, typeof_constructor T cs (by simp_all [Fields.valid])]
    rfl

theorem Fields.typeof_selector (cs : SmtDatatype) :
    ∀ {fs : Fields} (h : fs.valid all = true) (k : Nat),
      __smtx_ret_typeof_sel_rec (.sum (__smtx_dtc_resolve fs.toSmt all.toSmt) cs) 0 k =
        (((fs.srts all hall h)[k]?).map Srt.toSmt).getD .None
  | .nil, _, _ => by
    simp [Fields.toSmt, __smtx_dtc_resolve, __smtx_ret_typeof_sel_rec, Fields.srts]
  | .cons f fs, h, k => by
    rw [Fields.toSmt, Field.resolve hall (by simp_all [Fields.valid])]
    cases k with
    | zero => simp [__smtx_ret_typeof_sel_rec, Fields.srts]
    | succ k =>
      rw [__smtx_ret_typeof_sel_rec, typeof_selector cs (by simp_all [Fields.valid]) k]
      simp [Fields.srts]

theorem Fields.num_sels : ∀ {fs : Fields} (h : fs.valid all = true),
    __smtx_dtc_num_sels fs.toSmt = (fs.srts all hall h).length
  | .nil, _ => by simp [Fields.toSmt, __smtx_dtc_num_sels, Fields.srts]
  | .cons f fs, h => by
    simp [Fields.toSmt, __smtx_dtc_num_sels, Fields.srts, num_sels (by simp_all [Fields.valid] : fs.valid all = true)]

end

/-- What Logos looks up for the constructor with index `c`. -/
theorem Constructors.resolve_get? (all : Block) {fs : Fields} :
    ∀ {cs : Constructors} {c : Nat}, cs.get? c = some fs → ∃ ds,
      (∀ T, __smtx_typeof_dt_cons_value_rec T (__smtx_dt_resolve cs.toSmt all.toSmt) c =
        __smtx_typeof_dt_cons_value_rec T (.sum (__smtx_dtc_resolve fs.toSmt all.toSmt) ds) 0) ∧
      (∀ k, __smtx_ret_typeof_sel_rec (__smtx_dt_resolve cs.toSmt all.toSmt) c k =
        __smtx_ret_typeof_sel_rec (.sum (__smtx_dtc_resolve fs.toSmt all.toSmt) ds) 0 k) ∧
      __smtx_dt_num_sels cs.toSmt c = __smtx_dtc_num_sels fs.toSmt
  | .cons gs cs, 0, h => by
    cases h
    exact ⟨__smtx_dt_resolve cs.toSmt all.toSmt, by simp [Constructors.toSmt, __smtx_dt_resolve],
      by simp [Constructors.toSmt, __smtx_dt_resolve],
      by simp [Constructors.toSmt, __smtx_dt_num_sels]⟩
  | .cons gs cs, c + 1, h => by
    obtain ⟨ds, h1, h2, h3⟩ := resolve_get? all (cs := cs) (c := c) h
    refine ⟨ds, fun T => ?_, fun k => ?_, ?_⟩
    · rw [← h1, Constructors.toSmt, __smtx_dt_resolve, __smtx_typeof_dt_cons_value_rec]
    · rw [← h2, Constructors.toSmt, __smtx_dt_resolve]
      simp [__smtx_ret_typeof_sel_rec]
    · rw [← h3, Constructors.toSmt, __smtx_dt_num_sels]

theorem Constructors.typeof_of_get?_none (all : Block) (T : SmtType) :
    ∀ {cs : Constructors} {c : Nat}, cs.get? c = none →
      __smtx_typeof_dt_cons_value_rec T (__smtx_dt_resolve cs.toSmt all.toSmt) c = .None
  | .nil, _, _ => by simp [Constructors.toSmt, __smtx_dt_resolve, __smtx_typeof_dt_cons_value_rec]
  | .cons gs cs, c + 1, h => by
    rw [Constructors.toSmt, __smtx_dt_resolve, __smtx_typeof_dt_cons_value_rec]
    exact typeof_of_get?_none all T (cs := cs) h

theorem Constructors.lt_length {fs : Fields} :
    ∀ {cs : Constructors} {c : Nat}, cs.get? c = some fs → c < cs.length
  | .cons _ _, 0, _ => by simp [Constructors.length]
  | .cons _ cs, c + 1, h => by
    have := lt_length (cs := cs) (c := c) h
    simpa [Constructors.length] using this

namespace Datatype

variable (d : Datatype) {c : Nat}

theorem lookup : __smtx_dd_lookup (native_string_lit d.name) d.block.toSmt = d.constructors.toSmt := by
  rw [Block.toSmt_find, constructors]
  cases d.block.find d.name <;> rfl

theorem exists_fields {ss : List Srt} (h : d.fields c = some ss) :
    ∃ fs, d.constructors.get? c = some fs ∧ ∃ hfs, ss = fs.srts d.block d.block_valid hfs := by
  unfold fields at h
  split at h
  · simp at h
  · next fs hfs => exact ⟨fs, hfs, _, (Option.some.inj h).symm⟩

theorem fields_eq_none (h : d.fields c = none) : d.constructors.get? c = none := by
  unfold fields at h
  split at h
  · assumption
  · simp at h

/-- The type of a constructor of a datatype. -/
theorem typeof_constructor {ss : List Srt} (h : d.fields c = some ss) :
    __smtx_typeof_value (.DtCons (native_string_lit d.name) d.block.toSmt c) =
      constructorType (Srt.datatype d).toSmt ss := by
  obtain ⟨fs, hc, hfs, rfl⟩ := d.exists_fields h
  obtain ⟨ds, h, _⟩ := Constructors.resolve_get? d.block hc
  rw [__smtx_typeof_value, lookup, h, Fields.typeof_constructor d.block_valid _ _ hfs]
  rfl

/-- There is no constructor other than those that have fields. -/
theorem typeof_no_constructor (h : d.fields c = none) :
    __smtx_typeof_value (.DtCons (native_string_lit d.name) d.block.toSmt c) = .None := by
  rw [__smtx_typeof_value, lookup, Constructors.typeof_of_get?_none _ _ (d.fields_eq_none h)]

/-- The type of a selector's result. -/
theorem typeof_selector {ss : List Srt} (h : d.fields c = some ss) (k : Nat) :
    __smtx_ret_typeof_sel (native_string_lit d.name) d.block.toSmt c k =
      ((ss[k]?).map Srt.toSmt).getD .None := by
  obtain ⟨fs, hc, hfs, rfl⟩ := d.exists_fields h
  obtain ⟨ds, _, h, _⟩ := Constructors.resolve_get? d.block hc
  rw [__smtx_ret_typeof_sel, lookup, h, Fields.typeof_selector d.block_valid _ hfs]

theorem num_sels {ss : List Srt} (h : d.fields c = some ss) :
    __smtx_dt_num_sels (__smtx_dd_lookup (native_string_lit d.name) d.block.toSmt) c = ss.length := by
  obtain ⟨fs, hc, hfs, rfl⟩ := d.exists_fields h
  obtain ⟨ds, _, _, h⟩ := Constructors.resolve_get? d.block hc
  rw [lookup, h, Fields.num_sels d.block_valid hfs]

theorem lt_size {ss : List Srt} (h : d.fields c = some ss) : c < d.size := by
  obtain ⟨fs, hc, _⟩ := d.exists_fields h
  exact Constructors.lt_length hc

end Datatype

end Eremos

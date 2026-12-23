import Cpc.Proofs.ModelEval
import EremosProofs.Meaning
import EremosProofs.Model
import EremosProofs.Problem

/-!
# Eremos's semantics agrees with Logos's

A well-formed problem is satisfiable in Logos exactly when some assignment makes
its assertions true (`sat_of_holds`, `unsat_of_not_holds`). Proofs about engines
therefore use `Problem.holds`, and need nothing from Logos.
-/

namespace Eremos

open Smtm SmtEval

def Val.toSmt : Val → SmtValue
  | .bool b => .Boolean b
  | .int n => .Numeral n

/-- `M` gives every constant the value that `ρ` does. -/
def Agree (M : SmtModel) (ρ : Assignment) : Prop :=
  ∀ s, native_model_lookup M (native_string_lit s) .Bool = .Boolean (ρ.bool s) ∧
    native_model_lookup M (native_string_lit s) .Int = .Numeral (ρ.int s)

theorem native_string_lit_inj {s t : String} (h : native_string_lit s = native_string_lit t) :
    s = t := by
  have : s.toList = t.toList :=
    (List.map_inj_right fun _ _ h => Char.toNat_inj.1 h).1 h
  exact String.toList_inj.1 this

theorem exists_agree_assignment {M : SmtModel} (hM : model_wf M) : ∃ ρ, Agree M ρ := by
  choose b hb using lookup_bool hM
  choose n hn using lookup_int hM
  exact ⟨⟨fun s => b (native_string_lit s), fun s => n (native_string_lit s)⟩,
    fun s => ⟨hb _, hn _⟩⟩

theorem exists_agree_model (ρ : Assignment) : ∃ M, model_wf M ∧ Agree M ρ := by
  classical
  let name (s : native_String) : String :=
    if h : ∃ t, native_string_lit t = s then h.choose else ""
  have hname (t : String) : name (native_string_lit t) = t := by
    have h : ∃ u, native_string_lit u = native_string_lit t := ⟨t, rfl⟩
    simp only [name, h, ↓reduceDIte]
    exact native_string_lit_inj h.choose_spec
  obtain ⟨M, hM, h⟩ := exists_model (fun s => ρ.bool (name s)) (fun s => ρ.int (name s))
  exact ⟨M, hM, fun s => by simpa [hname] using h (native_string_lit s)⟩

/-! ## Values of terms -/

theorem Node.toSmt_congr {n : Node} {f g : Nat → SmtTerm} (h : n.Agree f g) :
    n.toSmt f = n.toSmt g := by
  cases n <;> simp_all [Node.Agree, Node.children, Node.toSmt]

theorem eq_bool_of_srt {v : Val} (h : v.srt = .bool) : ∃ b, v = .bool b := by
  cases v <;> simp_all [Val.srt]

theorem eq_int_of_srt {v : Val} (h : v.srt = .int) : ∃ n, v = .int n := by
  cases v <;> simp_all [Val.srt]

variable {p : Problem} (hp : p.wellFormed = true) {M : SmtModel} {ρ : Assignment} (hM : Agree M ρ)
include hp hM

/-- The value of a node is the value of its term in Logos. -/
theorem eval_term (i : Nat) (hi : i < p.nodes.size) :
    __smtx_model_eval M (p.term i) = (p.value ρ i).toSmt := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have hlt := p.child_lt hp hi
    have hsort := p.isSome_sortOf hp hi
    rw [p.sortOf_eq hp hi] at hsort
    have hterm : p.term i = p.nodes[i].toSmt p.term := by
      rw [Problem.term, Problem.terms, p.fold_getD _ _ hi]
      exact Node.toSmt_congr fun a ha => by simp [hlt a ha, Problem.term, Problem.terms]
    rw [hterm, p.value_eq hp ρ hi]
    have ih : ∀ a ∈ p.nodes[i].children,
        __smtx_model_eval M (p.term a) = (p.value ρ a).toSmt :=
      fun a ha => ih a (hlt a ha) (Nat.lt_trans (hlt a ha) hi)
    have hbool : ∀ a, p.sortOf a = some .bool → ∃ b, p.value ρ a = .bool b :=
      fun a h => eq_bool_of_srt (p.srt_value ρ h)
    have hint : ∀ a, p.sortOf a = some .int → ∃ n, p.value ρ a = .int n :=
      fun a h => eq_int_of_srt (p.srt_value ρ h)
    clear hterm hlt
    generalize p.nodes[i] = n at *
    cases n with
    | const s x =>
      cases s <;> simp [Node.toSmt, Srt.toSmt, Node.value, Val.toSmt, __smtx_model_eval, hM x]
    | bool b => simp [Node.toSmt, Node.value, Val.toSmt, __smtx_model_eval]
    | int n => simp [Node.toSmt, Node.value, Val.toSmt, __smtx_model_eval]
    | not a =>
      simp only [Node.sort, Option.isSome_ite] at hsort
      obtain ⟨x, hx⟩ := hbool a hsort
      simp [Node.toSmt, Node.value, Val.toSmt, Val.asBool, __smtx_model_eval,
        ih a (by simp [Node.children]), hx, __smtx_model_eval_not, native_not]
    | and a b =>
      simp only [Node.sort, Option.isSome_ite] at hsort
      obtain ⟨x, hx⟩ := hbool a hsort.1
      obtain ⟨y, hy⟩ := hbool b hsort.2
      simp [Node.toSmt, Node.value, Val.toSmt, Val.asBool, __smtx_model_eval,
        ih a (by simp [Node.children]), ih b (by simp [Node.children]), hx, hy,
        __smtx_model_eval_and, SmtEval.native_and]
    | or a b =>
      simp only [Node.sort, Option.isSome_ite] at hsort
      obtain ⟨x, hx⟩ := hbool a hsort.1
      obtain ⟨y, hy⟩ := hbool b hsort.2
      simp [Node.toSmt, Node.value, Val.toSmt, Val.asBool, __smtx_model_eval,
        ih a (by simp [Node.children]), ih b (by simp [Node.children]), hx, hy,
        __smtx_model_eval_or, SmtEval.native_or]
    | eq a b =>
      simp only [Node.toSmt, Node.value, __smtx_model_eval,
        ih a (by simp [Node.children]), ih b (by simp [Node.children])]
      cases p.value ρ a <;> cases p.value ρ b <;>
        simp [Val.toSmt, __smtx_model_eval_eq, native_veq, beq_eq_decide]
    | ite c a b =>
      simp only [Node.sort] at hsort
      split at hsort
      · next h =>
        obtain ⟨x, hx⟩ := hbool c h.1
        cases x <;>
          simp [Node.toSmt, Node.value, Val.toSmt, Val.asBool, __smtx_model_eval,
            ih a (by simp [Node.children]), ih b (by simp [Node.children]),
            ih c (by simp [Node.children]), hx, __smtx_model_eval_ite]
      · simp at hsort
    | add a b =>
      simp only [Node.sort, Option.isSome_ite] at hsort
      obtain ⟨x, hx⟩ := hint a hsort.1
      obtain ⟨y, hy⟩ := hint b hsort.2
      simp [Node.toSmt, Node.value, Val.toSmt, Val.asInt, __smtx_model_eval,
        ih a (by simp [Node.children]), ih b (by simp [Node.children]), hx, hy,
        __smtx_model_eval_plus, native_zplus]
    | mul a b =>
      simp only [Node.sort, Option.isSome_ite] at hsort
      obtain ⟨x, hx⟩ := hint a hsort.1
      obtain ⟨y, hy⟩ := hint b hsort.2
      simp [Node.toSmt, Node.value, Val.toSmt, Val.asInt, __smtx_model_eval,
        ih a (by simp [Node.children]), ih b (by simp [Node.children]), hx, hy,
        __smtx_model_eval_mult, native_zmult]
    | le a b =>
      simp only [Node.sort, Option.isSome_ite] at hsort
      obtain ⟨x, hx⟩ := hint a hsort.1
      obtain ⟨y, hy⟩ := hint b hsort.2
      simp [Node.toSmt, Node.value, Val.toSmt, Val.asInt, __smtx_model_eval,
        ih a (by simp [Node.children]), ih b (by simp [Node.children]), hx, hy,
        __smtx_model_eval_leq, native_zleq]
    | div a k =>
      simp only [Node.sort, Option.isSome_ite] at hsort
      obtain ⟨x, hx⟩ := hint a hsort.1
      simp [Node.toSmt, Node.value, Val.toSmt, Val.asInt, __smtx_model_eval,
        ih a (by simp [Node.children]), hx, __smtx_model_eval_eq, native_veq, hsort.2,
        __smtx_model_eval_ite, __smtx_model_eval_div_total, native_div_total]
    | mod a k =>
      simp only [Node.sort, Option.isSome_ite] at hsort
      obtain ⟨x, hx⟩ := hint a hsort.1
      simp [Node.toSmt, Node.value, Val.toSmt, Val.asInt, __smtx_model_eval,
        ih a (by simp [Node.children]), hx, __smtx_model_eval_eq, native_veq, hsort.2,
        __smtx_model_eval_ite, __smtx_model_eval_mod_total, native_mod_total]

/-- The value of a problem in Logos says whether its assertions hold. -/
theorem eval_toSmt : __smtx_model_eval M p.toSmt = .Boolean (p.holds ρ) := by
  have hassert : ∀ a ∈ p.asserts.toList,
      __smtx_model_eval M (p.term a) = .Boolean (p.value ρ a).asBool := by
    intro a ha
    have hsort := p.sortOf_assert hp (Array.mem_toList_iff.1 ha)
    obtain ⟨b, hb⟩ := eq_bool_of_srt (p.srt_value ρ hsort)
    rw [eval_term hp hM a (p.lt_size_of_sortOf hsort), hb]
    rfl
  have hholds : p.holds ρ = p.asserts.toList.all fun a => (p.value ρ a).asBool := by
    simp [Problem.holds, Problem.value]
  rw [hholds, Problem.toSmt]
  generalize p.asserts.toList = l at hassert
  induction l with
  | nil => simp [__smtx_model_eval]
  | cons a l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hassert
    simp [__smtx_model_eval, hassert.1, ih hassert.2, __smtx_model_eval_and, SmtEval.native_and]

omit hM in
/-- A problem that some assignment satisfies is satisfiable in Logos. -/
theorem sat_of_holds (h : p.holds ρ = true) : smt_satisfiability p.toSmt true := by
  obtain ⟨M, hwf, hM⟩ := exists_agree_model ρ
  exact .intro_true _ ⟨M, hwf, by rw [eval_toSmt hp hM, h]⟩

omit hM ρ in
/-- A problem that no assignment satisfies is unsatisfiable in Logos. -/
theorem unsat_of_not_holds (h : ∀ ρ, p.holds ρ = false) : smt_satisfiability p.toSmt false := by
  refine .intro_false _ fun M hwf => ?_
  obtain ⟨ρ, hM⟩ := exists_agree_assignment hwf
  rw [eval_toSmt hp hM, h ρ]

end Eremos

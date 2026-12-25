import Eremos.TextSet

/-!
# Sets of strings are sound

`S.has s` says that the set `S` has the string `s`.
-/

namespace Eremos.TextSet

theorem has_only {s t : Text} : (only t).has s = true ↔ s = t := by simp [has]

theorem has_except {S : List Text} {s : Text} : (except S).has s = true ↔ s ∉ S := by simp [has]

theorem has_top (s : Text) : top.has s = true := by simp [top, has]

theorem has_inter {S T : TextSet} {s : Text} (hS : S.has s = true) (hT : T.has s = true) :
    ∃ U, S.inter T = some U ∧ U.has s = true := by
  cases S with
  | only t =>
    obtain rfl := has_only.1 hS
    exact ⟨only s, by simp [inter, hT], hS⟩
  | except S => cases T with
    | only t =>
      obtain rfl := has_only.1 hT
      exact ⟨only s, by simp [inter, hS], hT⟩
    | except T =>
      refine ⟨_, rfl, has_except.2 ?_⟩
      rw [has_except] at hS hT
      simp [hS, hT]

theorem has_join {S T : TextSet} {s : Text} (h : S.has s = true ∨ T.has s = true) :
    (S.join T).has s = true := by
  cases S <;> cases T <;> simp only [has_only, has_except, join] at h ⊢
  · split
    · next h' => subst h'; exact has_only.2 (by simpa using h)
    · exact has_top s
  all_goals
    simp only [List.mem_filter, bne_iff_ne, List.contains_iff_mem, not_and, ne_eq]
    rcases h with h | h <;> simp_all

end Eremos.TextSet

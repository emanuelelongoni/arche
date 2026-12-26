import Init

namespace Arche.Lessons.Astra.PagesFieldsAndRemainders.Quantifiers

/-- Each sequential choice succeeds, but two choices with independent inputs cannot. -/
theorem separateChoices :
    ∃ W : Fin 3 → Fin 3 → Fin 2 → Fin 2 → Prop,
      (¬ ∃ g h : Fin 3 → Fin 2, ∀ y z, W y z (g y) (h z)) ∧
      (∀ y, ∃ x, ∀ z, ∃ w, W y z x w) ∧
      (∀ z, ∃ w, ∀ y, ∃ x, W y z x w) := by
  refine ⟨fun y z x w => x = w ↔ y = z, ?_, ?_, ?_⟩
  · rintro ⟨g, h, H⟩
    have diag (i) : g i = h i := (H i i).mpr rfl
    have inj (i j) (e : g i = g j) : i = j := (H i j).mp (e.trans (diag j))
    have repeatValue : ∀ a b c : Fin 2, a = b ∨ a = c ∨ b = c := by decide
    rcases repeatValue (g 0) (g 1) (g 2) with e | e | e
    · exact (by decide : (0 : Fin 3) ≠ 1) (inj 0 1 e)
    · exact (by decide : (0 : Fin 3) ≠ 2) (inj 0 2 e)
    · exact (by decide : (1 : Fin 3) ≠ 2) (inj 1 2 e)
  · intro y
    refine ⟨0, fun z => ⟨if y = z then 0 else 1, ?_⟩⟩
    by_cases e : y = z <;> simp [e]
  · intro z
    refine ⟨0, fun y => ⟨if y = z then 0 else 1, ?_⟩⟩
    by_cases e : y = z <;> simp [e]

end Arche.Lessons.Astra.PagesFieldsAndRemainders.Quantifiers

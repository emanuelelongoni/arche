import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevGrpActionsRegularTwoTranslations1.Rows

variable {G : Type*} [Group G]

lemma sameLabel (a b : G) (h : ∀ x, a * x = x * b) : a = b := by
  simpa using h 1

lemma central (a : G) : (∀ x, a * x = x * a) ↔ a ∈ Subgroup.center G := by
  rw [Subgroup.mem_center_iff]
  exact ⟨fun h x => (h x).symm, fun h x => (h x).symm⟩

lemma samePermutation (a b : G) :
    Equiv.mulLeft a = Equiv.mulRight b ↔ a = b ∧ a ∈ Subgroup.center G := by
  constructor
  · intro h
    have e : ∀ x, a * x = x * b := fun x => DFunLike.congr_fun h x
    have label := sameLabel a b e
    subst b
    exact ⟨rfl, (central a).mp e⟩
  · rintro ⟨rfl, h⟩
    exact Equiv.ext ((central a).mpr h)

theorem certificate (a b : G) :
    ((∀ x, a * x = x * b) → a = b) ∧
    ((∀ x, a * x = x * a) ↔ a ∈ Subgroup.center G) ∧
    (Equiv.mulLeft a = Equiv.mulRight b ↔ a = b ∧ a ∈ Subgroup.center G) ∧
    ((∃ c, Equiv.mulLeft a = Equiv.mulRight c) ↔ a ∈ Subgroup.center G) := by
  refine ⟨sameLabel a b, central a, samePermutation a b, ?_⟩
  exact ⟨fun ⟨c, h⟩ => ((samePermutation a c).mp h).2,
    fun h => ⟨a, (samePermutation a a).mpr ⟨rfl, h⟩⟩⟩

end Arche.Lessons.Astra.ClaimsDevGrpActionsRegularTwoTranslations1.Rows

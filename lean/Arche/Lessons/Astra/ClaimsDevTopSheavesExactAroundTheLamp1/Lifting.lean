import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevTopSheavesExactAroundTheLamp1.Lifting

theorem lift (f : ℝ × ℝ → AddCircle (360 : ℝ)) (hf : Continuous f) :
    ∃ g : ℝ × ℝ → ℝ, Continuous g ∧ ∀ p, (g p : AddCircle (360 : ℝ)) = f p := by
  obtain ⟨x,hx⟩ := QuotientAddGroup.mk_surjective (f 0)
  obtain ⟨g,⟨_,hg⟩,_⟩ := (AddCircle.isCoveringMap_coe (360 : ℝ)).existsUnique_continuousMap_lifts
    (⟨f,hf⟩ : C(ℝ × ℝ, AddCircle (360 : ℝ))) 0 x hx
  exact ⟨g,g.continuous,congrFun hg⟩

end Arche.Lessons.Astra.ClaimsDevTopSheavesExactAroundTheLamp1.Lifting

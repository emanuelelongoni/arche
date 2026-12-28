import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevGeoAffineAverageAskEverybody1.Opening

theorem certificate :
    (∀ x y z : ℚ, (x+y+z=1 ∧ x=y ∧ y=z) ↔ x=1/3 ∧ y=1/3 ∧ z=1/3) ∧
    (¬ ∃ x y z : ℤ, x+y+z=1 ∧ x=y ∧ y=z) ∧
    (∀ x : ℝ, x^2 = 1 ↔ x = 1 ∨ x = -1) ∧
    (fun x : ℝ => -x) 1 = -1 ∧ (fun x : ℝ => -x) (-1) = 1 := by
  refine ⟨?_, ?_, ?_, rfl, neg_neg _⟩
  · intro x y z
    constructor
    · rintro ⟨h, rfl, rfl⟩
      exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨rfl, rfl, rfl⟩; norm_num
  · rintro ⟨x,y,z,h,a,b⟩
    omega
  · intro x
    exact sq_eq_one_iff

end Arche.Lessons.Astra.ClaimsDevGeoAffineAverageAskEverybody1.Opening

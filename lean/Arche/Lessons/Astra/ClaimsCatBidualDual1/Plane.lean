import Mathlib
namespace Arche.Lessons.Astra.ClaimsCatBidualDual1.Plane

theorem slope (a b : ℝ) :
    (a * 1 + b * 1 = 5 ∧ a * 1 + b * (-1) = 1) ↔
    a = 3 ∧ b = 2 ∧ a * 2 + b * (-3) = 0 := by
  constructor
  · rintro ⟨h,k⟩
    exact ⟨by linarith,by linarith,by linarith⟩
  · rintro ⟨rfl,rfl,_⟩
    norm_num

end Arche.Lessons.Astra.ClaimsCatBidualDual1.Plane

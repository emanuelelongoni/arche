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

theorem printRow (a b : ℝ) :
    (∀ x y : ℝ, 6*x + 10*y = a*(2*x) + b*(5*y)) ↔ a = 3 ∧ b = 2 := by
  constructor
  · intro h
    exact ⟨by linarith [h 1 0],by linarith [h 0 1]⟩
  · rintro ⟨rfl,rfl⟩ x y
    ring

end Arche.Lessons.Astra.ClaimsCatBidualDual1.Plane

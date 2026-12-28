import Mathlib

namespace Arche.Lessons.Astra.ClaimsLinSpectralRealSpectral1.Patterns

open Matrix

theorem part_of_each :
    let a : Fin 3 → ℝ := ![1,1,1]
    let b : Fin 3 → ℝ := ![1,0,-1]
    let c : Fin 3 → ℝ := ![1,-2,1]
    let v : Fin 3 → ℝ := ![9,0,3]
    a ⬝ᵥ b = 0 ∧ a ⬝ᵥ c = 0 ∧ b ⬝ᵥ c = 0 ∧
    (v ⬝ᵥ a)/(a ⬝ᵥ a) = 4 ∧ (v ⬝ᵥ b)/(b ⬝ᵥ b) = 3 ∧ (v ⬝ᵥ c)/(c ⬝ᵥ c) = 2 ∧
    ∀ u w t : ℝ, u • a + w • b + t • c = v ↔ u = 4 ∧ w = 3 ∧ t = 2 := by
  norm_num [dotProduct, Fin.sum_univ_succ]
  intro u w t
  constructor
  · rintro ⟨h0,h1,h2⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl,rfl,rfl⟩
    norm_num

/-- Both row equations for the symmetric matrix and an eigenvector at eigenvalue one. -/
theorem rebuild_the_matrix (p q r : ℝ) :
    (p + 2*q = 6 ∧ q + 2*r = 12 ∧
      ∃ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) ∧ p*x+q*y=x ∧ q*x+r*y=y) ↔
    p = 2 ∧ q = 2 ∧ r = 5 := by
  constructor
  · rintro ⟨a,b,x,y,ne,h,k⟩
    have perp : x + 2*y = 0 := by
      linear_combination (h + 2*k - x*a - y*b) / 5
    have hy : y ≠ 0 := by
      rcases ne with hx|hy
      · intro e; apply hx; linarith
      exact hy
    have eq : (2*p-q-2)*y = 0 := by linear_combination (p-1)*perp - h
    have := (mul_eq_zero.mp eq).resolve_right hy
    exact ⟨by linarith,by linarith,by linarith⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact ⟨by norm_num,by norm_num,2,-1,by norm_num,by norm_num,by norm_num⟩

theorem extreme_values :
    let values : Set ℝ := {v | ∃ x y z : ℝ, x^2+y^2+z^2=1 ∧ v=2*x*y+2*y*z+2*x*z}
    IsGreatest values 2 ∧ IsLeast values (-1) := by
  have a := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/3)
  have b := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2)
  refine ⟨⟨⟨Real.sqrt (1/3),Real.sqrt (1/3),Real.sqrt (1/3),by linarith,by linarith⟩,?_⟩,
    ⟨⟨Real.sqrt (1/2),-Real.sqrt (1/2),0,by linarith,by linarith⟩,?_⟩⟩
  · rintro _ ⟨x,y,z,h,rfl⟩
    linarith [sq_nonneg (x-y),sq_nonneg (y-z),sq_nonneg (z-x)]
  · rintro _ ⟨x,y,z,h,rfl⟩
    linarith [sq_nonneg (x+y+z)]

end Arche.Lessons.Astra.ClaimsLinSpectralRealSpectral1.Patterns

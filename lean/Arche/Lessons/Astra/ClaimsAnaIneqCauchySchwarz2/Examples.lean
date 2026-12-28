import Mathlib

namespace Arche.Lessons.Astra.ClaimsAnaIneqCauchySchwarz2.Examples
noncomputable section
open Finset
theorem tastes :
    let a : Fin 4 → ℝ := ![3,1,-2,2]
    let b : Fin 4 → ℝ := ![1,1,-2,0]
    let c : Fin 4 → ℝ := ![6,2,-4,4]
    (∑ i, a i ^ 2) = 18 ∧ (∑ i, b i ^ 2) = 6 ∧ (∑ i, c i ^ 2) = 72 ∧
    (∑ i, a i * b i) = 8 ∧ (∑ i, a i * c i) = 36 ∧
    0.765 < 8 / (Real.sqrt 18 * Real.sqrt 6) ∧ 8 / (Real.sqrt 18 * Real.sqrt 6) < 0.775 := by
  norm_num [Fin.sum_univ_succ]
  rw [← Real.sqrt_mul (by norm_num)]
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 18 * 6 by norm_num)
  rw [lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
  constructor <;> apply lt_of_pow_lt_pow_left₀ 2 (by positivity) <;> rw [mul_pow,h] <;> norm_num

theorem zeroList {n : ℕ} (a b : Fin n → ℝ) (ha : a ≠ 0) (hb : b = 0) :
    (∀ i j, a i * b j = a j * b i) ∧ ¬ ∃ t : ℝ, a = t • b := by
  simp [hb,ha]

theorem complex :
    (let a : Fin 2 → ℂ := ![1,Complex.I]
     let b : Fin 2 → ℂ := ![1,0]
     (∑ i, a i ^ 2) = 0 ∧ (∑ i, b i ^ 2) = 1 ∧ (∑ i, a i * b i) = 1) ∧
    ∀ (n : ℕ) (a b : Fin n → ℂ), ‖∑ i, a i * b i‖ ^ 2 ≤
      (∑ i, ‖a i‖ ^ 2) * (∑ i, ‖b i‖ ^ 2) := by
  constructor
  · simp [Fin.sum_univ_two]
  intro n a b
  have h := norm_sum_le (univ : Finset (Fin n)) (fun i => a i * b i)
  simp_rw [norm_mul] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (sum_mul_sq_le_sq_mul_sq _ _ _)


theorem thirtySix (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (s : x+y+z=1) :
    36 ≤ 1/x+4/y+9/z ∧ (1/x+4/y+9/z = 36 ↔ x=1/6 ∧ y=1/3 ∧ z=1/2) := by
  have id : 1/x+4/y+9/z = 36 + (1-6*x)^2/x + (2-6*y)^2/y + (3-6*z)^2/z := by
    have h : 1/x+4/y+9/z + 36*(x+y+z-1) =
        36 + (1-6*x)^2/x + (2-6*y)^2/y + (3-6*z)^2/z := by field_simp; ring
    simpa [s] using h
  have a : 0 ≤ (1-6*x)^2/x := by positivity
  have b : 0 ≤ (2-6*y)^2/y := by positivity
  have c : 0 ≤ (3-6*z)^2/z := by positivity
  refine ⟨by linarith,?_,?_⟩
  · intro e
    have xx : (1-6*x)^2/x = 0 := by linarith
    have yy : (2-6*y)^2/y = 0 := by linarith
    field_simp at xx yy
    simp at xx yy
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl,rfl,rfl⟩
    norm_num
end
end Arche.Lessons.Astra.ClaimsAnaIneqCauchySchwarz2.Examples

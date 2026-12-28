import Mathlib

namespace Arche.Lessons.Astra.ClaimsAnaIneqCauchySchwarz2.Applications
noncomputable section
open Finset
theorem anotherPower :
    (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x*y ≤ x^3/3 + 2*y^((3:ℝ)/2)/3) ∧
    ∀ (n : ℕ) (a b : Fin n → ℝ), (∀ i, 0 ≤ a i) → (∀ i, 0 ≤ b i) →
      ∑ i, a i*b i ≤ (∑ i, a i^3)^((1:ℝ)/3) * (∑ i, b i^((3:ℝ)/2))^((2:ℝ)/3) := by
  have hc : Real.HolderConjugate 3 (3/2) := by norm_num [Real.holderConjugate_iff]
  have r (x : ℝ) : x ^ (3:ℝ) = x ^ 3 := by simpa using Real.rpow_natCast x 3
  constructor
  · intro x y hx hy
    have h := Real.young_inequality_of_nonneg hx hy hc
    rw [r] at h
    linarith
  intro n a b ha hb
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg univ (f:=a) (g:=b) hc (fun i _ => ha i) (fun i _ => hb i)
  simp_rw [r,show (1:ℝ)/(3/2) = 2/3 by norm_num] at h
  exact h

theorem table {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) :
    ((∑ i, x i)/n)^2 ≤ (∑ i, x i^2)/n ∧
    ((∀ i, 0 < x i) → (n:ℝ)^2 ≤ (∑ i, x i)*(∑ i, 1/x i)) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n from hn)
  constructor
  · have h := sum_mul_sq_le_sq_mul_sq univ x (fun _ => (1:ℝ))
    simp at h
    rw [div_pow,div_le_div_iff₀ (by positivity) hn']
    nlinarith [mul_le_mul_of_nonneg_right h hn'.le]
  intro hx
  have h := sum_mul_sq_le_sq_mul_sq univ (fun i => Real.sqrt (x i)) (fun i => 1/Real.sqrt (x i))
  have e (i : Fin n) : Real.sqrt (x i) * (1/Real.sqrt (x i)) = 1 := by
    have := hx i
    field_simp
  simpa only [e,div_pow,one_pow,Real.sq_sqrt (hx _).le,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one] using h
end
end Arche.Lessons.Astra.ClaimsAnaIneqCauchySchwarz2.Applications

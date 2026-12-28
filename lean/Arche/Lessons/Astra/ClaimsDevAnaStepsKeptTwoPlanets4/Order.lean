import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaStepsKeptTwoPlanets4.Order

open Real Filter Topology

def p₁ (h q p : ℝ) := p - h*q
def q₁ (h q p : ℝ) := q + h*p₁ h q p

private theorem bound (h q p : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    |q₁ h q p - (q*cos h + p*sin h)| + |p₁ h q p - (p*cos h - q*sin h)| ≤
      2*h^2*(|q|+|p|) := by
  have hc : 1 - h^2/2 ≤ cos h := one_sub_sq_div_two_le_cos
  have hc₁ : |1 - h^2 - cos h| ≤ h^2 := by
    rw [abs_le]
    constructor <;> nlinarith [cos_le_one h]
  have hc₂ : |1 - cos h| ≤ h^2 := by
    rw [abs_le]
    constructor <;> nlinarith [cos_le_one h]
  have hs : |sin h - h| ≤ h^2 := by
    have ha : |h| ≤ 1 := by rwa [abs_of_nonneg h0]
    calc
      _ ≤ |sin h|^3 := abs_sin_sub_le_abs_sin_pow_three ha
      _ ≤ |h|^3 := pow_le_pow_left₀ (abs_nonneg _) abs_sin_le_abs _
      _ ≤ h^2 := by rw [abs_of_nonneg h0, pow_succ]; exact mul_le_of_le_one_right (sq_nonneg h) h1
  have hs' : |h - sin h| ≤ h^2 := by rwa [abs_sub_comm]
  rw [show q₁ h q p - (q*cos h + p*sin h) = q*(1 - h^2 - cos h) + p*(h - sin h) by
        unfold q₁ p₁; ring,
      show p₁ h q p - (p*cos h - q*sin h) = p*(1 - cos h) + q*(sin h - h) by
        unfold p₁; ring]
  refine (add_le_add (abs_add_le _ _) (abs_add_le _ _)).trans ?_
  simp only [abs_mul]
  linarith [mul_le_mul_of_nonneg_left hc₁ (abs_nonneg q),
    mul_le_mul_of_nonneg_left hs' (abs_nonneg p), mul_le_mul_of_nonneg_left hc₂ (abs_nonneg p),
    mul_le_mul_of_nonneg_left hs (abs_nonneg q)]

theorem certificate :
    (∃ C : ℝ, 0 < C ∧ ∀ h q p : ℝ, 0 ≤ h → h ≤ 1 →
      |q₁ h q p - (q*cos h + p*sin h)| + |p₁ h q p - (p*cos h - q*sin h)| ≤
        C*h^2*(|q|+|p|)) ∧
    Tendsto (fun h : ℝ => (q₁ h 1 0 - cos h)/h^2) (𝓝[≠] 0) (𝓝 (-1/2)) := by
  refine ⟨⟨2, by norm_num, bound⟩, ?_⟩
  have hc : Tendsto (fun h : ℝ => 1 + cos h) (𝓝[≠] 0) (𝓝 (1+1)) := by
    have ht : Tendsto (fun h : ℝ => cos h) (𝓝[≠] 0) (𝓝 1) := by
      rw [← cos_zero]
      exact continuous_cos.continuousWithinAt.tendsto
    exact tendsto_const_nhds.add ht
  have ht := ((tendsto_sin_div_nhdsNE_zero.pow 2).div hc (by norm_num)).sub_const 1
  rw [show (1:ℝ)^2 / (1+1) - 1 = -1/2 by norm_num] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin, hc.eventually_ne (by norm_num : (1:ℝ)+1 ≠ 0)] with h hh hcos
  change h ≠ 0 at hh
  change 1 + cos h ≠ 0 at hcos
  change (sin h / h)^2 / (1 + cos h) - 1 = (q₁ h 1 0 - cos h)/h^2
  unfold q₁ p₁
  field_simp
  nlinarith [sin_sq_add_cos_sq h]

end Arche.Lessons.Astra.ClaimsDevAnaStepsKeptTwoPlanets4.Order

import Mathlib

namespace Arche.Lessons.AnalyticPrimes.FalseDensity
open Real Chebyshev Finset Filter Topology
noncomputable section

def selected (p : ℕ) := p.Prime ∧ ∃ k : ℕ, 4^k ≤ p ∧ p < 2*4^k

open scoped Classical in
/-- nt.analytic.false-density.witness, unchanged count across the gap and scaling of the model integrals. -/
theorem blocks (k : ℕ) (s : ℝ) :
    (range (4^(k+1))).filter selected = (range (2*4^k)).filter selected ∧
    (∫ t in (2:ℝ)*4^k..4^(k+1), t ^ (-s)) =
      (2:ℝ)^(1-s) * ∫ t in (4:ℝ)^k..2*4^k, t ^ (-s) := by
  constructor
  · ext p
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨hp,h⟩
      obtain ⟨j,hj,hp'⟩ := h.2
      have hj' : j ≤ k := by
        by_contra! hlt
        exact hp.not_ge ((Nat.pow_le_pow_right (by decide : 0 < 4) hlt).trans hj)
      exact ⟨hp'.trans_le (Nat.mul_le_mul_left 2
        (Nat.pow_le_pow_right (by decide) hj')),h⟩
    · rintro ⟨hp,h⟩
      rw [pow_succ]
      exact ⟨by omega,h⟩
  · have h := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
      (a := (4:ℝ)^k) (b := 2*4^k) (f := fun t => 2*t) (f' := fun _ => 2)
      (g := fun t => t ^ (-s)) (by fun_prop)
      (fun t _ => by simpa using (hasDerivAt_id' t).const_mul (2:ℝ))
      (fun _ _ => by norm_num)
    rw [show (4:ℝ)^(k+1) = 2*(2*4^k) by ring, ← intervalIntegral.integral_const_mul,
      ← h]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by linarith [show (0:ℝ) < 4^k by positivity])] at ht
    have ht' : 0 ≤ t := le_trans (by positivity) ht.1
    simp only [Function.comp_apply, mul_rpow (by norm_num : (0:ℝ) ≤ 2) ht',
      sub_eq_add_neg, rpow_add (by norm_num : (0:ℝ) < 2), rpow_one]
    ring

end
end Arche.Lessons.AnalyticPrimes.FalseDensity

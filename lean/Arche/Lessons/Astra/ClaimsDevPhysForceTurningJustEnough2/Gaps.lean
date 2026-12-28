import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevPhysForceTurningJustEnough2.Gaps

open Real MeasureTheory Set

def FiniteTime (a p : ℝ) : Prop :=
  IntegrableOn (fun u : ℝ => 1 / √(2 * u ^ p)) (Ioo 0 a)

theorem criterion {a : ℝ} (ha : 0 < a) (p : ℝ) : FiniteTime a p ↔ p < 2 := by
  have eqn : EqOn (fun u : ℝ => 1 / √(2 * u ^ p))
      (fun u : ℝ => (√2)⁻¹ * u ^ (-(p/2))) (Ioo 0 a) := by
    intro u hu
    have h := hu.1.le
    dsimp only
    rw [sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), sqrt_eq_rpow (u ^ p), ← rpow_mul h, rpow_neg h, one_div,
      mul_inv, mul_one_div]
  have hi : IntegrableOn (fun u : ℝ => (√2)⁻¹ * u ^ (-(p/2))) (Ioo 0 a) ↔ p < 2 := by
    unfold IntegrableOn
    rw [integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (by positivity)), ← IntegrableOn,
      intervalIntegral.integrableOn_Ioo_rpow_iff ha]
    constructor <;> intro h <;> linarith
  exact ⟨fun h => hi.mp (h.congr_fun eqn measurableSet_Ioo),
    fun h => (hi.mpr h).congr_fun eqn.symm measurableSet_Ioo⟩

noncomputable def hill (E u : ℝ) := E - u ^ (3/2 : ℝ)

private theorem level (E : ℝ) :
    HasDerivAt (hill E) 0 0 ∧ ¬ DifferentiableWithinAt ℝ (deriv (hill E)) (Ici 0) 0 := by
  have hd (x : ℝ) : HasDerivAt (hill E) (-(3/2 * x ^ (1/2 : ℝ))) x := by
    unfold hill
    convert (hasDerivAt_rpow_const (x := x) (p := 3/2) (Or.inr (by norm_num))).const_sub E using 1
    norm_num
  have hz : HasDerivAt (hill E) 0 0 := by
    simpa [zero_rpow (by norm_num : (1/2 : ℝ) ≠ 0)] using hd 0
  refine ⟨hz, fun h => ?_⟩
  have hs := h.hasDerivWithinAt.mul h.hasDerivWithinAt
  rw [hz.deriv, zero_mul, mul_zero, add_zero] at hs
  have ht : HasDerivWithinAt (fun u : ℝ => (9/4) * u) 0 (Ici 0) 0 := by
    apply hs.congr_of_mem _ (by simp)
    intro u hu
    simp only [Pi.mul_apply, (hd u).deriv, ← sqrt_eq_rpow]
    nlinarith [sq_sqrt (show 0 ≤ u from hu)]
  have heq := ht.derivWithin (uniqueDiffOn_Ici 0 0 (by simp))
  rw [(((hasDerivAt_id' (0 : ℝ)).const_mul (9/4)).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Ici 0 0 (by simp)))] at heq
  norm_num at heq

theorem certificate {a : ℝ} (ha : 0 < a) :
    (∀ p : ℝ, FiniteTime a p ↔ p < 2) ∧
    FiniteTime a 1 ∧ FiniteTime a (3/2) ∧ ¬FiniteTime a 2 ∧ ¬FiniteTime a 4 ∧
    ∀ E : ℝ, HasDerivAt (hill E) 0 0 ∧ ¬ DifferentiableWithinAt ℝ (deriv (hill E)) (Ici 0) 0 := by
  refine ⟨criterion ha, ?_, ?_, ?_, ?_, level⟩ <;> norm_num [criterion ha]

end Arche.Lessons.Astra.ClaimsDevPhysForceTurningJustEnough2.Gaps

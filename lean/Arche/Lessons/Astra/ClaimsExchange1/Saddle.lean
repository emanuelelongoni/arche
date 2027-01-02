import Mathlib

open Real MeasureTheory Set Filter Topology Finset
noncomputable section
namespace Arche.Lessons.Astra.ClaimsExchange1.Saddle

def saddle (x y : ℝ) := (x^2-y^2)/(x^2+y^2)^2

private lemma innerArea (x : ℝ) (hx : 0 < x) :
    (∫ y in (0:ℝ)..1, saddle x y) = 1/(1+x^2) := by
  have hd : ∀ y : ℝ, x^2+y^2 ≠ 0 := fun y => by positivity
  have hc : Continuous (saddle x) := by
    unfold saddle
    exact (by fun_prop : Continuous fun y : ℝ => x^2-y^2).div (by fun_prop)
      (fun y => pow_ne_zero 2 (hd y))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun y => y / (x^2+y^2)) _ (hc.intervalIntegrable _ _)]
  · norm_num [add_comm]
  intro y _
  convert (hasDerivAt_id' y).div
    (((hasDerivAt_id' y).pow 2).const_add (x^2)) (hd y) using 1
  unfold saddle
  simp only [Pi.pow_apply]
  ring

theorem certificate :
    (∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, saddle x y) = π/4 ∧
    (∫ y in (0:ℝ)..1, ∫ x in (0:ℝ)..1, saddle x y) = -(π/4) := by
  have h : (∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, saddle x y) = π/4 := by
    calc
      _ = ∫ x in (0:ℝ)..1, 1/(1+x^2) := by
        rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
        exact setIntegral_congr_fun measurableSet_Ioc (fun x hx => innerArea x hx.1)
      _ = _ := by rw [integral_one_div_one_add_sq, arctan_one, arctan_zero, sub_zero]
  refine ⟨h, ?_⟩
  have hs : ∀ x y, saddle x y = -saddle y x := by
    intros
    unfold saddle
    rw [add_comm, ← neg_div, neg_sub]
  conv_lhs => enter [1, y, 1, x]; rw [hs x y]
  simp_rw [intervalIntegral.integral_neg, h]

end Arche.Lessons.Astra.ClaimsExchange1.Saddle

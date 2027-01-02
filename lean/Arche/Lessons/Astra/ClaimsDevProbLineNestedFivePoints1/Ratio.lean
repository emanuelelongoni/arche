import Mathlib

open MeasureTheory Set
open scoped ENNReal

namespace Arche.Lessons.Astra.ClaimsDevProbLineNestedFivePoints1.Ratio

noncomputable def weight (n : ℕ) (r : ℝ) :=
  ENNReal.ofReal (r^(n-1)*Real.exp (-(r^2)/2))

lemma scale {a : ℝ} (ha : 0 < a) (f : ℝ → ℝ≥0∞) :
    (∫⁻ x in Ioi (0 : ℝ), f x) =
    ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal a * f (u*a) := by
  have hi : (fun t => t*a) '' Ioi (0 : ℝ) = Ioi 0 := by
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact mul_pos ht ha
    · intro hx
      exact ⟨x/a,div_pos hx ha,div_mul_cancel₀ _ ha.ne'⟩
  have hd : ∀ t ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun z => z*a) a (Ioi 0) t := by
    intro t _
    simpa using ((hasDerivAt_id' t).mul_const a).hasDerivWithinAt (s := Ioi 0)
  simpa only [hi] using lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn
    (f' := fun _ => a) measurableSet_Ioi hd
    (fun _ _ _ _ h => mul_le_mul_of_nonneg_right h ha.le) f

lemma factor {j k h : ℕ} (hj : 0 < j) (hk : 0 < k) (he : j+k = 2*h)
    {u y : ℝ} (hu : 0 < u) (hy : 0 < y) :
    weight k y * (ENNReal.ofReal y * weight j (u*y)) =
    ENNReal.ofReal (Real.sqrt (1+u^2)) * weight (j+k) (y * Real.sqrt (1+u^2)) *
      ENNReal.ofReal (u^(j-1)/(1+u^2)^h) := by
  let c := Real.sqrt (1+u^2)
  have hc : 0 < c := by unfold c; positivity
  have cs : c^2 = 1+u^2 := Real.sq_sqrt (by positivity)
  have cp : c * c^(j+k-1) = (1+u^2)^h := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega), he, pow_mul, cs]
  have ey : y^(k-1) * y * y^(j-1) = y^(j+k-1) := by
    rw [← pow_succ,← pow_add]
    congr 1
    omega
  have ex : Real.exp (-(y^2)/2) * Real.exp (-((u*y)^2)/2) =
      Real.exp (-((y*c)^2)/2) := by
    rw [← Real.exp_add, mul_pow y, cs]
    congr 1
    ring
  unfold weight
  rw [show Real.sqrt (1+u^2) = c from rfl]
  repeat rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [← ex,mul_pow u y (j-1),mul_pow y c (j+k-1)]
  field_simp
  rw [← cp,← ey]
  ring

theorem ratio (j k h : ℕ) (hj : 0<j) (hk : 0<k) (he : j+k=2*h)
    (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ y in Set.Ioi (0:ℝ), weight k y * ∫⁻ x in Set.Ioi (0:ℝ), weight j x * g (x/y)) =
    (∫⁻ r in Set.Ioi (0:ℝ), weight (j+k) r) *
    ∫⁻ u in Set.Ioi (0:ℝ), ENNReal.ofReal (u^(j-1)/(1+u^2)^h) * g u := by
  let F (y u : ℝ) := weight k y * (ENNReal.ofReal y * weight j (u*y)) * g u
  have hw (n : ℕ) : Measurable (weight n) := by unfold weight; fun_prop
  calc
    _ = ∫⁻ y in Ioi (0:ℝ), ∫⁻ u in Ioi (0:ℝ), F y u := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro y hy
      change 0 < y at hy
      dsimp only
      rw [scale hy, ← lintegral_const_mul _ (by fun_prop)]
      apply lintegral_congr
      intro u
      simp only [F,mul_div_cancel_right₀ _ hy.ne',mul_assoc]
    _ = ∫⁻ u in Ioi (0:ℝ), ∫⁻ y in Ioi (0:ℝ), F y u := by
      apply lintegral_lintegral_swap
      apply Measurable.aemeasurable
      unfold Function.uncurry F
      fun_prop
    _ = _ := by
      rw [← lintegral_const_mul _ (by fun_prop)]
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro u hu
      change 0 < u at hu
      dsimp only
      rw [scale (by positivity : 0 < Real.sqrt (1+u^2)) (weight (j+k)), ← lintegral_mul_const _ (by fun_prop)]
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro y hy
      dsimp only [F]
      rw [factor hj hk he hu hy, mul_assoc _ (ENNReal.ofReal (u^(j-1)/(1+u^2)^h))]

end Arche.Lessons.Astra.ClaimsDevProbLineNestedFivePoints1.Ratio

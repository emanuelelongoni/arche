import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

open Real Set Filter Topology MeasureTheory

namespace Arche.Developments.UnderTheBell.Claim5

/-!
Certificate for the claim `m5` of `dev.ana.integral.gaussian.under-the-bell`: the exercise "A proof
that stays on the line". The proof is the one of the page and does not use Mathlib's value of the
integral of `e^(-x²)`.
-/

/-- The area under the bell from `0` to `X`. -/
noncomputable def a (X : ℝ) : ℝ := ∫ t in (0 : ℝ)..X, exp (-t ^ 2)

theorem cont : Continuous fun x : ℝ => exp (-x ^ 2) := by fun_prop

/-- The new variable `t = X s`. -/
theorem rays (X : ℝ) : a X = ∫ s in (0 : ℝ)..1, X * exp (-(X ^ 2 * s ^ 2)) := by
  have h := intervalIntegral.mul_integral_comp_mul_left (a := 0) (b := 1)
    (f := fun t : ℝ => exp (-t ^ 2)) X
  rw [mul_zero, mul_one] at h
  rw [a, ← h, ← intervalIntegral.integral_const_mul]
  simp only [mul_pow]

/-- Step 1. -/
theorem slope (X : ℝ) :
    HasDerivAt (fun X => a X ^ 2) (∫ s in (0 : ℝ)..1, 2 * X * exp (-(X ^ 2 * (1 + s ^ 2)))) X := by
  have d : HasDerivAt a (exp (-X ^ 2)) X :=
    intervalIntegral.integral_hasDerivAt_right (cont.intervalIntegrable _ _)
      (cont.stronglyMeasurableAtFilter _ _) cont.continuousAt
  convert d.fun_pow 2 using 1
  rw [rays, show 2 - 1 = 1 from rfl, pow_one, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_congr fun s _ => ?_
  norm_num only
  rw [show -(X ^ 2 * (1 + s ^ 2)) = -(X ^ 2 * s ^ 2) + -X ^ 2 by ring, exp_add]
  ring

/-- The inner integral in the other order. -/
theorem inner (R s : ℝ) : ∫ X in (0 : ℝ)..R, 2 * X * exp (-(X ^ 2 * (1 + s ^ 2))) =
    (1 - exp (-(R ^ 2 * (1 + s ^ 2)))) / (1 + s ^ 2) := by
  have ne : 1 + s ^ 2 ≠ 0 := by positivity
  have e : ∀ X : ℝ, HasDerivAt (fun X : ℝ => -(exp (-(X ^ 2 * (1 + s ^ 2))) / (1 + s ^ 2)))
      (2 * X * exp (-(X ^ 2 * (1 + s ^ 2)))) X := by
    intro X
    convert ((((hasDerivAt_pow 2 X).mul_const (1 + s ^ 2)).fun_neg.exp).div_const
      (1 + s ^ 2)).fun_neg using 1
    field_simp
    norm_num
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => e x)
    ((by fun_prop : Continuous fun X : ℝ =>
      2 * X * exp (-(X ^ 2 * (1 + s ^ 2)))).intervalIntegrable _ _)]
  norm_num
  ring

/-- The claim `m5`, step by step as in the solution. -/
theorem certificate :
    -- 1. the slope of `a(X)²`
    (∀ X : ℝ, HasDerivAt (fun X => (∫ t in (0 : ℝ)..X, exp (-t ^ 2)) ^ 2)
      (∫ s in (0 : ℝ)..1, 2 * X * exp (-(X ^ 2 * (1 + s ^ 2)))) X) ∧
    -- 2. so `a(R)²` is the integral of the slope; the two integrations change places; and the
    -- integration over `X` is easy
    (∀ R : ℝ, (∫ t in (0 : ℝ)..R, exp (-t ^ 2)) ^ 2 =
      ∫ X in (0 : ℝ)..R, ∫ s in (0 : ℝ)..1, 2 * X * exp (-(X ^ 2 * (1 + s ^ 2)))) ∧
    (∀ R : ℝ, ∫ X in (0 : ℝ)..R, ∫ s in (0 : ℝ)..1, 2 * X * exp (-(X ^ 2 * (1 + s ^ 2))) =
      ∫ s in (0 : ℝ)..1, ∫ X in (0 : ℝ)..R, 2 * X * exp (-(X ^ 2 * (1 + s ^ 2)))) ∧
    (∀ R : ℝ, (∫ t in (0 : ℝ)..R, exp (-t ^ 2)) ^ 2 =
      ∫ s in (0 : ℝ)..1, (1 - exp (-(R ^ 2 * (1 + s ^ 2)))) / (1 + s ^ 2)) ∧
    -- 3. what is subtracted is at most `e^(-R²)`, and the limit is `arctan 1 = π/4`
    (∀ R s : ℝ, exp (-(R ^ 2 * (1 + s ^ 2))) / (1 + s ^ 2) ≤ exp (-R ^ 2)) ∧
    ∫ s in (0 : ℝ)..1, 1 / (1 + s ^ 2) = arctan 1 ∧
    arctan 1 = π / 4 ∧
    Tendsto (fun R : ℝ => (∫ t in (0 : ℝ)..R, exp (-t ^ 2)) ^ 2) atTop (𝓝 (π / 4)) ∧
    -- so `a(R)` goes to `√π / 2`, and the whole bell has the area `√π`
    Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, exp (-t ^ 2)) atTop (𝓝 (√π / 2)) ∧
    Tendsto (fun R : ℝ => ∫ t in -R..R, exp (-t ^ 2)) atTop (𝓝 √π) := by
  have cF : Continuous (Function.uncurry fun X s : ℝ => 2 * X * exp (-(X ^ 2 * (1 + s ^ 2)))) := by
    unfold Function.uncurry; fun_prop
  have s2 (R : ℝ) : a R ^ 2 =
      ∫ X in (0 : ℝ)..R, ∫ s in (0 : ℝ)..1, 2 * X * exp (-(X ^ 2 * (1 + s ^ 2))) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => slope x)
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' cF 0
        1).intervalIntegrable _ _)]
    simp [a]
  have sw (R : ℝ) : ∫ X in (0 : ℝ)..R, ∫ s in (0 : ℝ)..1, 2 * X * exp (-(X ^ 2 * (1 + s ^ 2))) =
      ∫ s in (0 : ℝ)..1, ∫ X in (0 : ℝ)..R, 2 * X * exp (-(X ^ 2 * (1 + s ^ 2))) :=
    intervalIntegral_intervalIntegral_swap
      ((cF.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
        (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc))
  have s3 (R : ℝ) : a R ^ 2 =
      ∫ s in (0 : ℝ)..1, (1 - exp (-(R ^ 2 * (1 + s ^ 2)))) / (1 + s ^ 2) := by
    rw [s2, sw]
    simp only [inner]
  have le (R s : ℝ) : exp (-(R ^ 2 * (1 + s ^ 2))) / (1 + s ^ 2) ≤ exp (-R ^ 2) :=
    (div_le_self (exp_pos _).le (by nlinarith [sq_nonneg s])).trans
      (exp_le_exp.2 (by nlinarith [mul_nonneg (sq_nonneg R) (sq_nonneg s)]))
  have at1 : ∫ s in (0 : ℝ)..1, 1 / (1 + s ^ 2) = arctan 1 := by
    rw [integral_one_div_one_add_sq, arctan_zero, sub_zero]
  have c1 : Continuous fun s : ℝ => 1 / (1 + s ^ 2) := by
    fun_prop (disch := intro x; positivity)
  have c2 (R : ℝ) : Continuous fun s : ℝ => exp (-(R ^ 2 * (1 + s ^ 2))) / (1 + s ^ 2) := by
    fun_prop (disch := intro x; positivity)
  have split (R : ℝ) : a R ^ 2 =
      π / 4 - ∫ s in (0 : ℝ)..1, exp (-(R ^ 2 * (1 + s ^ 2))) / (1 + s ^ 2) := by
    rw [s3, ← arctan_one, ← at1, ← intervalIntegral.integral_sub (c1.intervalIntegrable _ _)
      ((c2 R).intervalIntegrable _ _)]
    simp only [sub_div]
  have e0 : Tendsto (fun R : ℝ => exp (-R ^ 2)) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_pow_atTop two_ne_zero)
  have rest : Tendsto (fun R : ℝ =>
      ∫ s in (0 : ℝ)..1, exp (-(R ^ 2 * (1 + s ^ 2))) / (1 + s ^ 2)) atTop (𝓝 0) := by
    refine squeeze_zero (fun R => ?_) (fun R => ?_) e0
    · exact intervalIntegral.integral_nonneg zero_le_one fun s _ => by positivity
    · have := intervalIntegral.integral_mono_on zero_le_one ((c2 R).intervalIntegrable 0 1)
        (intervalIntegrable_const (c := exp (-R ^ 2)) (μ := volume)) (fun s _ => le R s)
      simpa using this
  have lim2 : Tendsto (fun R => a R ^ 2) atTop (𝓝 (π / 4)) := by
    simp only [split]
    simpa using tendsto_const_nhds.sub rest
  have lim : Tendsto a atTop (𝓝 (√π / 2)) := by
    have h := lim2.sqrt
    rw [sqrt_div pi_pos.le, show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq two_pos.le] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    exact sqrt_sq (intervalIntegral.integral_nonneg hR fun t _ => (exp_pos _).le)
  have whole (R : ℝ) : ∫ t in -R..R, exp (-t ^ 2) = 2 * a R := by
    have h := intervalIntegral.integral_comp_neg (a := 0) (b := R) fun x : ℝ => exp (-x ^ 2)
    simp only [neg_sq, neg_zero] at h
    rw [a, ← intervalIntegral.integral_add_adjacent_intervals (cont.intervalIntegrable _ 0)
      (cont.intervalIntegrable 0 _), ← h, two_mul]
  refine ⟨slope, s2, sw, s3, le, at1, arctan_one, lim2, lim, ?_⟩
  simp only [whole]
  have h := lim.const_mul 2
  rwa [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] at h

end Arche.Developments.UnderTheBell.Claim5

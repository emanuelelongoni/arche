import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

open Real Set Filter Topology MeasureTheory

namespace Arche.Developments.UnderTheBell.Claim4

/-!
Certificate for the claim `m4` of `dev.ana.integral.gaussian.under-the-bell`: the section "Under the
bell", with the volume of the round hill calculated in slices and in rings. The volume over the plane
is an integral with respect to the area measure of `ℝ × ℝ`; that the rings may be used is the change
to polar coordinates. The value of the area under the bell is not taken from Mathlib.
-/

/-- The area under the bell from `-R` to `R`. -/
noncomputable def J (R : ℝ) : ℝ := ∫ x in -R..R, exp (-x ^ 2)

theorem cont : Continuous fun x : ℝ => exp (-x ^ 2) := by fun_prop

theorem integrable_bell : Integrable fun x : ℝ => exp (-x ^ 2) := by
  simpa using integrable_exp_neg_mul_sq one_pos

theorem J_eq (R : ℝ) : J R = 2 * ∫ x in (0 : ℝ)..R, exp (-x ^ 2) := by
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := R) fun x : ℝ => exp (-x ^ 2)
  simp only [neg_sq, neg_zero] at h
  rw [J, ← intervalIntegral.integral_add_adjacent_intervals (cont.intervalIntegrable _ 0)
    (cont.intervalIntegrable 0 _), ← h, two_mul]

theorem strictMono_J : StrictMono J := by
  intro R S h
  rw [J_eq, J_eq, ← intervalIntegral.integral_add_adjacent_intervals (cont.intervalIntegrable 0 R)
    (cont.intervalIntegrable R S)]
  have := intervalIntegral.intervalIntegral_pos_of_pos (cont.intervalIntegrable R S)
    (fun x => exp_pos _) h
  linarith

/-- The bound of the footnote: `e^(-x²) ≤ e^(-x)` for `x ≥ 1`. -/
theorem J_lt (R : ℝ) : J R < 4 := by
  have big : ∀ R : ℝ, 1 ≤ R → J R < 4 := by
    intro R hR
    have h1 : ∫ x in (0 : ℝ)..1, exp (-x ^ 2) ≤ 1 := by
      have := intervalIntegral.integral_mono_on zero_le_one (cont.intervalIntegrable 0 1)
        (intervalIntegrable_const (c := (1 : ℝ)) (μ := volume)) (fun x _ => by
          rw [exp_le_one_iff]; nlinarith [sq_nonneg x])
      simpa using this
    have h2 : ∫ x in (1 : ℝ)..R, exp (-x ^ 2) < 1 := by
      have a := intervalIntegral.integral_mono_on hR (cont.intervalIntegrable 1 R)
        ((by fun_prop : Continuous fun x : ℝ => exp (-x)).intervalIntegrable (μ := volume) 1 R) (fun x hx => by
          rw [exp_le_exp]; nlinarith [hx.1])
      have b : ∫ x in (1 : ℝ)..R, exp (-x) = exp (-1) - exp (-R) := by
        rw [intervalIntegral.integral_comp_neg (fun x => exp x), integral_exp]
      have c : exp (-1) < 1 := by rw [exp_lt_one_iff]; norm_num
      linarith [exp_pos (-R)]
    rw [J_eq, ← intervalIntegral.integral_add_adjacent_intervals (cont.intervalIntegrable 0 1)
      (cont.intervalIntegrable 1 R)]
    linarith
  exact (strictMono_J.monotone (le_max_left R 1)).trans_lt (big _ (le_max_right R 1))

/-- The rings up to the distance `R`. -/
theorem rings (R : ℝ) :
    ∫ r in (0 : ℝ)..R, 2 * π * r * exp (-r ^ 2) = π * (1 - exp (-R ^ 2)) := by
  have e : ∀ r : ℝ, HasDerivAt (fun r : ℝ => -π * exp (-r ^ 2)) (2 * π * r * exp (-r ^ 2)) r := by
    intro r
    convert ((hasDerivAt_pow 2 r).fun_neg.exp).const_mul (-π) using 1
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => e x)
    ((by fun_prop : Continuous fun r : ℝ => 2 * π * r * exp (-r ^ 2)).intervalIntegrable _ _)]
  norm_num
  ring

theorem rings_tendsto :
    Tendsto (fun R : ℝ => ∫ r in (0 : ℝ)..R, 2 * π * r * exp (-r ^ 2)) atTop (𝓝 π) := by
  simp only [rings]
  have : Tendsto (fun R : ℝ => exp (-R ^ 2)) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_pow_atTop two_ne_zero)
  simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub this).const_mul π

/-- The volume of the hill in rings: the ring at the distance `r` counts `2πr e^(-r²)`. -/
theorem hill_rings :
    ∫ p : ℝ × ℝ, exp (-(p.1 ^ 2 + p.2 ^ 2)) = ∫ r in Ioi (0 : ℝ), 2 * π * r * exp (-r ^ 2) := by
  rw [← integral_comp_polarCoord_symm, polarCoord_target]
  have : ∀ p : ℝ × ℝ, p.1 • exp (-((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2)) =
      (p.1 * exp (-p.1 ^ 2)) * 1 := by
    intro p
    have h : (p.1 * cos p.2) ^ 2 + (p.1 * sin p.2) ^ 2 = p.1 ^ 2 := by
      linear_combination p.1 ^ 2 * sin_sq_add_cos_sq p.2
    simp only [polarCoord_symm_apply, h, smul_eq_mul, mul_one]
  simp only [this]
  rw [Measure.volume_eq_prod, setIntegral_prod_mul (fun r : ℝ => r * exp (-r ^ 2)) (fun _ => (1 : ℝ)),
    ← integral_mul_const]
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
  have : ∫ _ in Ioo (-π) π, (1 : ℝ) = 2 * π := by
    simp [Measure.real, two_mul, pi_pos.le]
  simp only [this]
  ring

/-- The claim `m4`, with the two ways to cut the hill. -/
theorem certificate :
    -- the area from `-R` to `R` rises with `R` and stays below a bound
    StrictMono (fun R : ℝ => ∫ x in -R..R, exp (-x ^ 2)) ∧
    (∀ R : ℝ, ∫ x in -R..R, exp (-x ^ 2) < 4) ∧
    -- the rings up to the distance `R`
    (∀ R : ℝ, ∫ r in (0 : ℝ)..R, 2 * π * r * exp (-r ^ 2) = π * (1 - exp (-R ^ 2))) ∧
    Tendsto (fun R : ℝ => ∫ r in (0 : ℝ)..R, 2 * π * r * exp (-r ^ 2)) atTop (𝓝 π) ∧
    -- so there is a limit `I`
    ∃ I : ℝ, Tendsto (fun R : ℝ => ∫ x in -R..R, exp (-x ^ 2)) atTop (𝓝 I) ∧
      -- in slices: the slice at `x` has the area `e^(-x²) I`, and the hill the volume `I · I`
      (∀ x : ℝ, ∫ y : ℝ, exp (-(x ^ 2 + y ^ 2)) = exp (-x ^ 2) * I) ∧
      ∫ p : ℝ × ℝ, exp (-(p.1 ^ 2 + p.2 ^ 2)) = I * I ∧
      -- in rings: the same hill has the volume `π`
      ∫ p : ℝ × ℝ, exp (-(p.1 ^ 2 + p.2 ^ 2)) = π ∧
      -- so
      I ^ 2 = π ∧ I = √π := by
  refine ⟨strictMono_J, J_lt, rings, rings_tendsto, ?_⟩
  obtain ⟨I, hI⟩ : ∃ I, Tendsto J atTop (𝓝 I) :=
    ⟨_, tendsto_atTop_ciSup strictMono_J.monotone ⟨4, by rintro _ ⟨R, rfl⟩; exact (J_lt R).le⟩⟩
  have whole : ∫ x : ℝ, exp (-x ^ 2) = I :=
    tendsto_nhds_unique
      (intervalIntegral_tendsto_integral integrable_bell tendsto_neg_atTop_atBot tendsto_id) hI
  have slice (x y : ℝ) : exp (-(x ^ 2 + y ^ 2)) = exp (-x ^ 2) * exp (-y ^ 2) := by
    rw [← exp_add]; ring_nf
  have v1 : ∫ p : ℝ × ℝ, exp (-(p.1 ^ 2 + p.2 ^ 2)) = I * I := by
    simp only [slice]
    rw [Measure.volume_eq_prod, integral_prod_mul (fun x : ℝ => exp (-x ^ 2))
      (fun y : ℝ => exp (-y ^ 2)), whole]
  have int : IntegrableOn (fun r : ℝ => 2 * π * r * exp (-r ^ 2)) (Ioi 0) := by
    have := (integrable_mul_exp_neg_mul_sq one_pos).const_mul (2 * π)
    refine Integrable.integrableOn ?_
    convert this using 2
    ring_nf
  have v2 : ∫ p : ℝ × ℝ, exp (-(p.1 ^ 2 + p.2 ^ 2)) = π := by
    rw [hill_rings]
    exact tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi 0 int tendsto_id) rings_tendsto
  have sq : I ^ 2 = π := by rw [sq, ← v1, v2]
  have pos : 0 ≤ I := by
    rw [← whole]; exact integral_nonneg fun x => (exp_pos _).le
  refine ⟨I, hI, fun x => ?_, v1, v2, sq, ?_⟩
  · simp only [slice]
    rw [integral_const_mul, whole]
  · rw [← sq, sqrt_sq pos]

end Arche.Developments.UnderTheBell.Claim4

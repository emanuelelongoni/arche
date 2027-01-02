import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option autoImplicit false

/-!
Certificate for `ana.waves.shift.proof`, by the steps of the prose. The function `f : ℝ → ℂ` is
continuous and has the period `1`.
-/

namespace Arche.Lessons.Next.CxWaves.Shift

open Filter Topology

/-- The pure wave `e_n(x) = e^{2πinx}`. -/
noncomputable def wave (n : ℤ) (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * n * x)

/-- Step 1: a shift multiplies a wave by a number. -/
theorem wave_add (n : ℤ) (x a : ℝ) : wave n (x + a) = wave n a * wave n x := by
  rw [wave, wave, wave, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Step 3: a continuous function that turns sums into products and has the value `1` at `0` has a
slope, and the slope is a multiple of the function. -/
theorem slope {c : ℝ → ℂ} (hc : Continuous c) (h0 : c 0 = 1)
    (hadd : ∀ a b, c (a + b) = c a * c b) : ∃ l : ℂ, ∀ x, HasDerivAt c (l * c x) x := by
  have hG (x : ℝ) : HasDerivAt (fun x => ∫ s in (0 : ℝ)..x, c s) (c x) x :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  -- a short piece with an integral that is not zero
  obtain ⟨d, hA, -⟩ : ∃ d : ℝ, (∫ s in (0 : ℝ)..d, c s) ≠ 0 ∧ 0 < d := by
    have h1 : ∀ᶠ d in 𝓝[>] (0 : ℝ), (∫ s in (0 : ℝ)..d, c s) ≠ 0 :=
      ((hG 0).eventually_ne (by rw [h0]; exact one_ne_zero)).filter_mono
        (nhdsWithin_mono _ fun _ hx => ne_of_gt hx)
    exact (h1.and self_mem_nhdsWithin).exists
  set A := ∫ s in (0 : ℝ)..d, c s
  -- the average over the piece from `x` to `x + d`
  have key (x : ℝ) : c x * A = (∫ s in (0 : ℝ)..(x + d), c s) - ∫ s in (0 : ℝ)..x, c s := by
    rw [intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _), ← intervalIntegral.integral_const_mul]
    simp_rw [← hadd]
    rw [intervalIntegral.integral_comp_add_left (fun s => c s) x, add_zero]
  refine ⟨(c d - 1) / A, fun x => ?_⟩
  have h2 : HasDerivAt (fun x => c x * A) (c (x + d) - c x) x := by
    simp_rw [key]
    exact ((hG (x + d)).comp_add_const x d).sub (hG x)
  have h3 := h2.div_const A
  simp_rw [mul_div_cancel_right₀ _ hA] at h3
  convert h3 using 1
  rw [hadd]
  ring

/-- `ana.waves.shift.proof`: a continuous function with period `1` that is not the zero function is
only multiplied by every shift if and only if it is a multiple of a wave. -/
theorem shift {f : ℝ → ℂ} (hf : Continuous f) (hp : ∀ x, f (x + 1) = f x) (hne : f ≠ 0) :
    (∀ a : ℝ, ∃ c : ℂ, ∀ x, f (x + a) = c * f x) ↔
      ∃ (n : ℤ) (C : ℂ), C ≠ 0 ∧ f = fun x => C * wave n x := by
  constructor
  · intro h
    choose c hc using h
    -- Step 2
    have hfc (a : ℝ) : f a = c a * f 0 := by simpa using hc a 0
    have hf0 : f 0 ≠ 0 := fun h => hne (funext fun a => by rw [hfc, h, mul_zero, Pi.zero_apply])
    have hceq : c = fun a => f a / f 0 := funext fun a => by rw [hfc a, mul_div_cancel_right₀ _ hf0]
    have hcont : Continuous c := hceq ▸ hf.div_const _
    have h0 : c 0 = 1 := by rw [hceq]; exact div_self hf0
    have h1 : c 1 = 1 := by
      rw [hceq]
      change f 1 / f 0 = 1
      rw [← zero_add (1 : ℝ), hp, div_self hf0]
    have hadd (a b : ℝ) : c (a + b) = c a * c b := by
      apply mul_right_cancel₀ hf0
      rw [← hfc, hc b a, hfc a]
      ring
    -- Steps 3 and 4
    obtain ⟨l, hl⟩ := slope hcont h0 hadd
    have hexp (x : ℝ) : HasDerivAt (fun x : ℝ => Complex.exp (-(l * x))) (Complex.exp (-(l * x)) *
        (-(l * 1))) x := (((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul l).neg).cexp
    have hconst (x : ℝ) : c x * Complex.exp (-(l * x)) = 1 := by
      have hd (x : ℝ) : HasDerivAt (fun x : ℝ => c x * Complex.exp (-(l * x))) 0 x := by
        convert (hl x).mul (hexp x) using 1
        ring
      have := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv) x 0
      simpa [h0] using this
    have hcexp (x : ℝ) : c x = Complex.exp (l * x) := by
      have := hconst x
      rw [Complex.exp_neg] at this
      exact (mul_inv_eq_one₀ (Complex.exp_ne_zero _)).1 this
    have hl1 : Complex.exp l = 1 := by rw [← h1, hcexp 1, Complex.ofReal_one, mul_one]
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 hl1
    refine ⟨n, f 0, hf0, funext fun x => ?_⟩
    rw [hfc, hcexp, wave, hn, mul_comm]
    congr 2
    ring
  · rintro ⟨n, C, -, rfl⟩ a
    refine ⟨wave n a, fun x => ?_⟩
    change C * wave n (x + a) = wave n a * (C * wave n x)
    rw [wave_add]
    ring

end Arche.Lessons.Next.CxWaves.Shift

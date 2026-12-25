import Arche.Lessons.FourierSeries.Pointwise
import Arche.Lessons.Next.CxWaves.Shift

set_option autoImplicit false

/-!
Certificate for `ana.waves.localisation.proof`, and the definitions that the other certificates of
this folder share: coefficients, partial sums and the mean square of a function `f : ℝ → ℂ` with
period `1`, by integrals over `[0, 1]` as in `ana.fourier.coefficients`. The certificates for
Fourier series speak of continuous functions on the circle `ℝ/ℤ`; `circle` and the lemmas after it
carry their theorems over.
-/

namespace Arche.Lessons.Next.CxWaves.Localisation

open Filter Topology MeasureTheory
open Arche.Lessons.FourierSeries.Smooth (T F μ L e a)
open Arche.Lessons.Next.CxWaves.Shift (wave)

noncomputable section

/-- The Fourier coefficient `f̂(n) = ∫₀¹ f(x) e^{-2πinx} dx`. -/
def coeff (f : ℝ → ℂ) (n : ℤ) : ℂ := ∫ x in (0 : ℝ)..1, f x * wave (-n) x

/-- The partial sum `S_N f = ∑_{n = -N}^N f̂(n) e_n`. -/
def partialSum (N : ℕ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc (-(N : ℤ)) N, coeff f n * wave n x

/-- The mean square `‖f‖² = ∫₀¹ |f(x)|² dx`. -/
def meanSquare (f : ℝ → ℂ) : ℝ := ∫ x in (0 : ℝ)..1, ‖f x‖ ^ 2

/-- Waves are continuous. -/
theorem wave_continuous (n : ℤ) : Continuous (wave n) := by unfold wave; fun_prop

/-- A continuous function with period `1`, as a continuous function on the circle `ℝ/ℤ`. -/
def circle (f : ℝ → ℂ) (hf : Continuous f) (hp : ∀ x, f (x + 1) = f x) : F :=
  ⟨Function.Periodic.lift (c := (1 : ℝ)) hp, continuous_quot_lift _ hf⟩

/-- The value of `circle f` at the class of `x`. -/
theorem circle_coe {f : ℝ → ℂ} (hf : Continuous f) (hp : ∀ x, f (x + 1) = f x) (x : ℝ) :
    circle f hf hp (x : T) = f x := rfl

/-- The waves on the circle are the waves on the line. -/
theorem e_coe (n : ℤ) (x : ℝ) : e n (x : T) = wave n x := by
  rw [AddCircle.fourier_coe_apply, wave, Complex.ofReal_one, div_one]

/-- Waves have the period `1`. -/
theorem wave_periodic (n : ℤ) (x : ℝ) : wave n (x + 1) = wave n x := by
  rw [← e_coe, ← e_coe, AddCircle.coe_add, AddCircle.coe_period, add_zero]

/-- The coefficients on the circle are the integrals over `[0, 1]`. -/
theorem a_circle {f : ℝ → ℂ} (hf : Continuous f) (hp : ∀ x, f (x + 1) = f x) (n : ℤ) :
    a (circle f hf hp) n = coeff f n := by
  rw [a, AddCircle.fourierCoeff_eq_intervalIntegral _ _ 0, one_div, inv_one, one_smul, zero_add,
    coeff]
  refine intervalIntegral.integral_congr fun x _ => ?_
  change e (-n) (x : T) • f x = f x * wave (-n) x
  rw [e_coe, smul_eq_mul, mul_comm]

/-- An integral over the circle is an integral over `[0, 1]`. -/
theorem integral_circle (h : F) : ∫ t, h t ∂μ = ∫ x in (0 : ℝ)..1, h (x : T) := by
  have := AddCircle.fourierCoeff_eq_intervalIntegral h 0 0
  simpa [AddCircle.fourierCoeff] using this

/-- The mean square is the square of the norm in `L²` of the circle. -/
theorem norm_circle (h : F) : ‖L h‖ ^ 2 = meanSquare fun x => h (x : T) := by
  have h1 : inner ℂ (L h) (L h) = ((‖L h‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [MeasureTheory.ContinuousMap.inner_toLp] at h1
  have h2 := integral_circle ⟨fun t => ((‖h t‖ ^ 2 : ℝ) : ℂ), by fun_prop⟩
  simp only [ContinuousMap.coe_mk] at h2
  rw [intervalIntegral.integral_ofReal] at h2
  apply Complex.ofReal_injective
  rw [meanSquare, ← h1, ← h2]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Taking partial sums is linear: `S_N(f - g) = S_N f - S_N g`. -/
theorem partialSum_sub {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) (N : ℕ) (x : ℝ) :
    partialSum N (fun y => f y - g y) x = partialSum N f x - partialSum N g x := by
  rw [partialSum, partialSum, partialSum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← sub_mul]
  congr 1
  simp only [coeff, sub_mul]
  exact intervalIntegral.integral_sub ((hf.mul (wave_continuous _)).intervalIntegrable _ _)
    ((hg.mul (wave_continuous _)).intervalIntegrable _ _)

/-- `ana.waves.localisation.proof`: if `f` and `g` agree near `x`, the difference of the partial sums
at `x` tends to `0`. So the partial sums of `f` at `x` have a limit exactly when those of `g` have
it, and it is the same. -/
theorem localisation {f g : ℝ → ℂ} (hf : Continuous f) (hfp : ∀ x, f (x + 1) = f x)
    (hg : Continuous g) (hgp : ∀ x, g (x + 1) = g x) {x δ : ℝ} (hδ : 0 < δ)
    (hfg : ∀ y, |y - x| < δ → f y = g y) :
    Tendsto (fun N => partialSum N f x - partialSum N g x) atTop (𝓝 0) ∧
      ∀ l : ℂ, Tendsto (fun N => partialSum N f x) atTop (𝓝 l) ↔
        Tendsto (fun N => partialSum N g x) atTop (𝓝 l) := by
  have main : Tendsto (fun N => partialSum N f x - partialSum N g x) atTop (𝓝 0) := by
    let h : ℝ → ℂ := fun y => f y - g y
    have hc : Continuous h := hf.sub hg
    have hp (y : ℝ) : h (y + 1) = h y := by simp only [h, hfp, hgp]
    -- `h` is `0` near `x`, so it is differentiable at `x`
    have h0 : h =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
      exact sub_eq_zero.2 (hfg y (by simpa [Real.dist_eq] using hy))
    have hd : DifferentiableAt ℝ h x := (differentiableAt_const 0).congr_of_eventuallyEq h0
    have key := Arche.Lessons.FourierSeries.Pointwise.pointwise (circle h hc hp) x hd
    simp only [a_circle, e_coe, circle_coe, h0.eq_of_nhds] at key
    refine key.congr fun N => ?_
    rw [← partialSum_sub hf hg]
    rfl
  refine ⟨main, fun l => ⟨fun h => ?_, fun h => ?_⟩⟩
  · simpa using h.sub main
  · simpa using main.add h

end

end Arche.Lessons.Next.CxWaves.Localisation

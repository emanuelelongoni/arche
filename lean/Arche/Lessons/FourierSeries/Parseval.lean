import Mathlib
import Arche.Lessons.FourierSeries.Unique

open MeasureTheory Filter Topology ComplexConjugate
noncomputable section
open scoped Real

namespace Arche.Lessons.FourierSeries.Parseval
open Bessel Fejer

def err (f : F) (N : ℕ) := ‖L (f - poly (band N) (a f))‖
def Energy (f : F) := HasSum (fun i => ‖a f i‖ ^ 2) (‖L f‖ ^ 2)
def Claims (f g : F) :=
  HasSum (fun i => ‖a f i‖ ^ 2) (∫ x, ‖f x‖ ^ 2 ∂μ) ∧
  HasSum (fun i => a f i * conj (a g i)) (∫ x, f x * conj (g x) ∂μ) ∧
  Tendsto (err f) atTop (𝓝 0)

lemma exhaust : Tendsto band atTop atTop := by
  apply tendsto_atTop_finset_of_monotone
  · intro i j h x hx
    simp only [band, Finset.mem_Icc] at *
    omega
  · intro i
    exact ⟨i.natAbs, by simp only [band, Finset.mem_Icc]; omega⟩

lemma residual (f : F) (N : ℕ) :
    err f N ^ 2 = ‖L f‖ ^ 2 - ∑ i ∈ band N, ‖a f i‖ ^ 2 := by
  rw [err, squares]
  simp

lemma energyIntegral (f : F) : ‖L f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, Complex.ofReal_pow]
  have h := MeasureTheory.ContinuousMap.inner_toLp μ f f
  rw [inner_self_eq_norm_sq_to_K] at h
  simp only [Complex.mul_conj'] at h
  simp only [Complex.ofReal_pow]
  exact h

lemma polar (h : ∀ f, Energy f) (f g : F) :
    HasSum (fun i => a f i * conj (a g i)) (∫ x, f x * conj (g x) ∂μ) := by
  have E (u : F) : HasSum (fun i => (↑‖a u i‖ : ℂ)^2) ((↑‖L u‖ : ℂ)^2) := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_pow] using
      Complex.ofRealCLM.hasSum (h u)
  have pair : HasSum (fun i => inner ℂ (a g i) (a f i)) (inner ℂ (L g) (L f)) := by
    simp only [inner_eq_sum_norm_sq_div_four]
    have H := (((E (g+f)).sub (E (g-f))).add
      (((E (g - (RCLike.I : ℂ) • f)).sub (E (g + (RCLike.I : ℂ) • f))).mul_right
        (RCLike.I : ℂ))).div_const 4
    simp only [← coord, map_add, map_sub, map_smul, inner_add_right, inner_sub_right,
      inner_smul_right, smul_eq_mul] at H ⊢
    exact H
  rw [L, MeasureTheory.ContinuousMap.inner_toLp] at pair
  simpa only [RCLike.inner_apply', mul_comm] using pair

lemma finish (h : ∀ f, Energy f) (f g : F) (he : Tendsto (err f) atTop (𝓝 0)) :
    Claims f g := by
  refine ⟨?_, polar h f g, he⟩
  rw [← energyIntegral]
  exact h f

lemma approx (f : F) : Tendsto (err f) atTop (𝓝 0) := by
  have h := (L.continuous.tendsto _).comp
    ((tendsto_const_nhds (x := f)).sub (fejer f))
  have hz : Tendsto (fun n => ‖L (f - sigma f n)‖) atTop (𝓝 0) := by
    simpa [Function.comp_def] using h.norm
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n =>
    best f (band n) (fun i => w n i * a f i)) hz

/-- ana.fourier.parseval.proof-by-best-approximation. Compare with Fejér and polarize. -/
theorem byBest (f g : F) : Claims f g := by
  have energy (u : F) : Energy u := by
    have h := (bessel u).1.hasSum
    have h' := (show Tendsto (fun s : Finset ℤ => ∑ i ∈ s, ‖a u i‖ ^ 2) atTop
      (𝓝 (∑' i, ‖a u i‖ ^ 2)) from h).comp exhaust
    have ht := (tendsto_const_nhds (x := ‖L u‖ ^ 2)).sub ((approx u).pow 2)
    simp only [residual, sub_sub_cancel, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, sub_zero] at ht
    unfold Energy
    rw [← tendsto_nhds_unique h' ht]
    exact h
  exact finish energy f g (approx f)

def corr (f : F) : F where
  toFun x := ∫ t, f (x+t) * conj (f t) ∂μ
  continuous_toFun := by
    simpa using continuous_parametric_integral_of_continuous (μ := μ)
      (f := fun x t => f (x+t) * conj (f t)) (by unfold Function.uncurry; fun_prop)
      isCompact_univ

lemma corrCoeff (f : F) (n : ℤ) : a (corr f) n = (↑‖a f n‖ : ℂ)^2 := by
  change (∫ x, e (-n) x * (∫ t, f (x+t) * conj (f t) ∂μ) ∂μ) = _
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap (Continuous.integrable_of_hasCompactSupport
    (by unfold Function.uncurry; fun_prop) (HasCompactSupport.of_compactSpace _))]
  rw [← Complex.mul_conj']
  change _ = a f n * conj (∫ t, e (-n) t * f t ∂μ)
  rw [← integral_conj, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  change _ = (∫ x, e (-n) x * f x ∂μ) * _
  rw [← integral_add_right_eq_self (fun x => e (-n) x * f x) t, ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with x
  rw [show e (-n) x = e (-n) (x+t) * e n t by
    simpa only [add_sub_cancel_right, neg_neg] using charSub (-n) (x+t) t,
    map_mul]
  simp only [e, AddCircle.fourier_neg, starRingEnd_self_apply]
  ring

lemma correlationEnergy (f : F) : Energy f := by
  let c := fun n => (↑‖a f n‖ : ℂ)^2
  let U := fun n => c n • e n
  have hs : Summable U := by
    apply (bessel f).1.of_norm_bounded
    intro i
    simp only [U, norm_smul, e, AddCircle.fourier_norm, mul_one, c, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_norm, le_refl]
  let k := ∑' i, U i
  have series : HasSum U k := hs.hasSum
  have eq : k = corr f := by
    apply Unique.averages
    funext n
    rw [corrCoeff, ← coord]
    have hn := (innerSL ℂ (L (e n))).hasSum (L.hasSum series)
    simp only [innerSL_apply_apply, U, map_smul, orth] at hn
    rw [← hn.tsum_eq]
    rw [tsum_eq_single n]
    · simp [c]
    · intro i hi
      simp [Ne.symm hi]
  have atZero := (ContinuousMap.evalCLM ℂ (0 : T) (M := ℂ)).hasSum series
  rw [eq] at atZero
  have h0 : corr f 0 = ↑(‖L f‖ ^ 2) := by
    rw [energyIntegral, ← integral_complex_ofReal]
    simp [corr, Complex.mul_conj', Complex.ofReal_pow]
  simp only [ContinuousMap.evalCLM_apply, h0, U, ContinuousMap.smul_apply, e,
    AddCircle.fourier_eval_zero, smul_eq_mul, mul_one] at atZero
  have he := Complex.reCLM.hasSum atZero
  unfold Energy
  simpa only [Complex.reCLM_apply, c, ← Complex.ofReal_pow, Complex.ofReal_re] using he

/-- ana.fourier.parseval.proof-by-autocorrelation. Recover the correlation at zero, then polarize. -/
theorem byCorrelation (f g : F) : Claims f g := by
  apply finish correlationEnergy
  have h : Tendsto (fun s : Finset ℤ => ∑ i ∈ s, ‖a f i‖ ^ 2) atTop (𝓝 (‖L f‖ ^ 2)) :=
    correlationEnergy f
  have h' := (tendsto_const_nhds (x := ‖L f‖ ^ 2)).sub (h.comp exhaust)
  have he : Tendsto (fun n => err f n ^ 2) atTop (𝓝 0) := by
    simpa only [residual, Function.comp_def, sub_self] using h'
  have hn (n : ℕ) : 0 ≤ err f n := norm_nonneg _
  simpa only [Real.sqrt_sq (hn _), Real.sqrt_zero] using he.sqrt

end Arche.Lessons.FourierSeries.Parseval

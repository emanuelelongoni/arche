import Arche.Lessons.BanachAlgebras.Algebra
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Tactic

/-!
The spectrum is not empty: the proof by power series. For a continuous linear
`f : A → ℂ` the function `z ↦ f ((1 - z a)⁻¹)` is an ordinary holomorphic function.
-/

namespace Arche.Lessons.BanachAlgebras.SpectrumSeries

open Filter Topology
open Arche.Lessons.BanachAlgebras.Algebra

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [NormOneClass A]

/-- `phi a f z = f ((1 - z a)⁻¹)`. -/
noncomputable def phi (a : A) (f : A →L[ℂ] ℂ) (z : ℂ) : ℂ := f (Ring.inverse (1 - z • a))

/-- The set where `1 - z a` is invertible. -/
def domain (a : A) : Set ℂ := {z | IsUnit (1 - z • a)}

omit [NormOneClass A] [CompleteSpace A] in
theorem line_continuous (a : A) : Continuous fun z : ℂ => 1 - z • a :=
  continuous_const.sub (continuous_id.smul continuous_const)

theorem domain_open (a : A) : IsOpen (domain a) :=
  units_open_continuous.1.preimage (line_continuous a)

omit [NormOneClass A] [CompleteSpace A] in
/-- Step 1, the identity `(1-wa)⁻¹ - (1-za)⁻¹ = (1-wa)⁻¹ (w-z) a (1-za)⁻¹`. -/
theorem resolvent_identity (a : A) {w z : ℂ} (hw : w ∈ domain a) (hz : z ∈ domain a) :
    Ring.inverse (1 - w • a) - Ring.inverse (1 - z • a) =
      (w - z) • (Ring.inverse (1 - w • a) * a * Ring.inverse (1 - z • a)) := by
  have h1 : Ring.inverse (1 - w • a) - Ring.inverse (1 - z • a) =
      Ring.inverse (1 - w • a) * ((1 - z • a) - (1 - w • a)) * Ring.inverse (1 - z • a) := by
    rw [mul_sub, sub_mul, mul_assoc, Ring.mul_inverse_cancel _ hz, mul_one,
      Ring.inverse_mul_cancel _ hw, one_mul]
  rw [h1, show (1 - z • a) - (1 - w • a) = (w - z) • a by rw [sub_smul]; abel,
    mul_smul_comm, smul_mul_assoc]

/-- Step 1. `phi` is holomorphic wherever `1 - z a` is invertible. -/
theorem holomorphic (a : A) (f : A →L[ℂ] ℂ) : DifferentiableOn ℂ (phi a f) (domain a) := by
  intro z hz
  refine DifferentiableAt.differentiableWithinAt (HasDerivAt.differentiableAt
    (f' := f (Ring.inverse (1 - z • a) * a * Ring.inverse (1 - z • a))) ?_)
  rw [hasDerivAt_iff_tendsto_slope]
  have hinv : ContinuousAt (fun w : ℂ => Ring.inverse (1 - w • a)) z :=
    ContinuousAt.comp (g := Ring.inverse) (f := fun w : ℂ => 1 - w • a)
      (units_open_continuous.2.continuousAt (units_open_continuous.1.mem_nhds hz))
      (line_continuous a).continuousAt
  have hlim : Tendsto (fun w : ℂ => f (Ring.inverse (1 - w • a) * a * Ring.inverse (1 - z • a)))
      (𝓝[≠] z) (𝓝 (f (Ring.inverse (1 - z • a) * a * Ring.inverse (1 - z • a)))) :=
    ((f.continuous.tendsto _).comp
      ((hinv.mul_const a).mul_const (Ring.inverse (1 - z • a)))).mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds ((domain_open a).mem_nhds hz)] with w hne hw
  have hwz : w - z ≠ 0 := sub_ne_zero.2 hne
  rw [slope_def_module, phi, phi, ← map_sub, resolvent_identity a hw hz, map_smul, smul_smul,
    inv_mul_cancel₀ hwz, one_smul]

/-- Step 1. `phi z = ∑ f (a ^ n) z ^ n` for small `z`. -/
theorem small_series (a : A) (f : A →L[ℂ] ℂ) {z : ℂ} (hz : ‖z • a‖ < 1) :
    HasSum (fun n : ℕ => z ^ n • f (a ^ n)) (phi a f z) := by
  obtain ⟨hs, h1, h2⟩ := near_one hz
  have hinv : Ring.inverse (1 - z • a) = ∑' n : ℕ, (z • a) ^ n :=
    Ring.inverse_unit ⟨1 - z • a, _, h1, h2⟩
  have h := hs.hasSum.mapL f
  rw [← hinv] at h
  refine h.congr_fun fun n => ?_
  rw [smul_pow, map_smul]

/-- Step 2, the Taylor series: if `1 - z a` is invertible for all `|z| < R`, the series
`∑ f (a ^ n) z ^ n` converges for all `|z| < R`. -/
theorem large_series (a : A) (f : A →L[ℂ] ℂ) {R : ℝ} (hR : 0 < R)
    (hsub : Metric.ball (0 : ℂ) R ⊆ domain a) {z : ℂ} (hz : ‖z‖ < R) :
    HasSum (fun n : ℕ => z ^ n • f (a ^ n)) (phi a f z) := by
  have hd : DifferentiableOn ℂ (phi a f) (Metric.ball 0 R) := (holomorphic a f).mono hsub
  have hT : ∀ w ∈ Metric.ball (0 : ℂ) R, HasSum (fun n : ℕ => w ^ n •
      ((n.factorial : ℂ)⁻¹ • iteratedDeriv n (phi a f) 0)) (phi a f w) := by
    intro w hw
    have h := Complex.hasSum_taylorSeries_on_ball hd hw
    refine h.congr_fun fun n => ?_
    rw [sub_zero, smul_comm]
  have h1 : HasFPowerSeriesAt (phi a f) (FormalMultilinearSeries.ofScalars ℂ
      fun n => (n.factorial : ℂ)⁻¹ • iteratedDeriv n (phi a f) 0) 0 := by
    rw [hasFPowerSeriesAt_iff']
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hR] with w hw
    simpa only [FormalMultilinearSeries.coeff_ofScalars, sub_zero] using hT w hw
  have h2 : HasFPowerSeriesAt (phi a f)
      (FormalMultilinearSeries.ofScalars ℂ fun n => f (a ^ n)) 0 := by
    rw [hasFPowerSeriesAt_iff']
    have hc : Tendsto (fun w : ℂ => ‖w • a‖) (𝓝 0) (𝓝 0) := by
      simpa using ((continuous_id.smul continuous_const).norm.tendsto (0 : ℂ) :
        Tendsto (fun w : ℂ => ‖w • a‖) _ _)
    filter_upwards [hc.eventually_lt_const one_pos] with w hw
    simpa only [FormalMultilinearSeries.coeff_ofScalars, sub_zero] using small_series a f hw
  have heq := h1.eq_formalMultilinearSeries h2
  have hcoef : ∀ n : ℕ, (n.factorial : ℂ)⁻¹ • iteratedDeriv n (phi a f) 0 = f (a ^ n) := by
    intro n
    have := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p.coeff n) heq
    simpa only [FormalMultilinearSeries.coeff_ofScalars] using this
  simpa only [hcoef] using hT z (mem_ball_zero_iff.2 hz)

omit [CompleteSpace A] [NormOneClass A] in
/-- Step 2, uniform boundedness: if the numbers `f (b n)` are bounded for each `f`, then the
elements `b n` are bounded. As functions on the dual space they have the same norm. -/
theorem bounded_of_weakly_bounded (b : ℕ → A)
    (h : ∀ f : A →L[ℂ] ℂ, ∃ C : ℝ, ∀ n, ‖f (b n)‖ ≤ C) : ∃ C : ℝ, ∀ n, ‖b n‖ ≤ C := by
  obtain ⟨C, hC⟩ := banach_steinhaus
    (g := fun n => NormedSpace.inclusionInDoubleDual ℂ A (b n)) h
  exact ⟨C, fun n => by
    simpa using ((NormedSpace.inclusionInDoubleDualLi ℂ (E := A)).norm_map (b n)).symm.le.trans
      (hC n)⟩

/-- Step 2. If `r(a) > 0`, some spectral value has the absolute value `r(a)`. -/
theorem on_the_circle (a : A) (hr : 0 < radius a) : ∃ l ∈ spectrum ℂ a, ‖l‖ = radius a := by
  by_contra! hno
  set r := radius a with hrdef
  have hdisc : Metric.closedBall (0 : ℂ) r⁻¹ ⊆ domain a := by
    intro z hz
    rw [mem_closedBall_zero_iff] at hz
    rcases eq_or_ne z 0 with rfl | hz0
    · simp [domain]
    have hrz : r ≤ ‖z⁻¹‖ := by
      rw [norm_inv]
      exact (le_inv_comm₀ hr (norm_pos_iff.2 hz0)).2 hz
    have hu : IsUnit (algebraMap ℂ A z⁻¹ - a) := by
      rcases hrz.eq_or_lt with h | h
      · by_contra hs
        exact hno _ hs h.symm
      · exact unit_of_radius_lt a h
    have h1 : (1 : A) - z • a = algebraMap ℂ A z * (algebraMap ℂ A z⁻¹ - a) := by
      rw [mul_sub, ← map_mul, mul_inv_cancel₀ hz0, map_one, ← Algebra.smul_def]
    change IsUnit (1 - z • a)
    rw [h1]
    exact ((IsUnit.mk0 _ hz0).map (algebraMap ℂ A)).mul hu
  -- The compact disc has a neighbourhood in the open set.
  obtain ⟨d, hd, hthick⟩ := (isCompact_closedBall (0 : ℂ) r⁻¹).exists_thickening_subset_open
    (domain_open a) hdisc
  rw [thickening_closedBall hd (inv_nonneg.2 hr.le)] at hthick
  obtain ⟨p, hp1, hp2⟩ := exists_between (show r⁻¹ < d + r⁻¹ by linarith)
  have hp0 : 0 < p := (inv_pos.2 hr).trans hp1
  have hnp : ‖(p : ℂ)‖ = p := by rw [Complex.norm_real, Real.norm_of_nonneg hp0.le]
  have hweak : ∀ f : A →L[ℂ] ℂ, ∃ C : ℝ, ∀ n : ℕ, ‖f ((p : ℂ) ^ n • a ^ n)‖ ≤ C := by
    intro f
    have hs := large_series a f (hp0.trans hp2) hthick (z := (p : ℂ)) (by rwa [hnp])
    obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _
      hs.summable.tendsto_atTop_zero).exists_norm_le
    exact ⟨C, fun n => by rw [map_smul]; exact hC _ ⟨n, rfl⟩⟩
  obtain ⟨C, hC⟩ := bounded_of_weakly_bounded _ hweak
  -- So `(r p) ^ n ≤ p ^ n ‖a ^ n‖ ≤ C`, although `r p > 1`.
  have hrp : 1 < r * p := by
    rwa [inv_lt_iff_one_lt_mul₀' hr] at hp1
  obtain ⟨n, hn, hn1⟩ := (((tendsto_pow_atTop_atTop_of_one_lt hrp).eventually_gt_atTop C).and
    (eventually_ge_atTop 1)).exists
  have h1 := hC n
  rw [norm_smul, norm_pow, hnp] at h1
  have h2 : (r * p) ^ n ≤ p ^ n * ‖a ^ n‖ := by
    rw [mul_pow, mul_comm]
    gcongr
    exact radius_pow_le a hn1
  linarith

/-- ana.banach-algebras.spectrum.proof-by-power-series. Some spectral value has the
absolute value `r(a)`; so the spectrum is not empty, and its largest absolute value is
the limit of `‖a ^ n‖ ^ (1 / n)`. -/
theorem bySeries (a : A) :
    (∃ l ∈ spectrum ℂ a, ‖l‖ = radius a) ∧ (spectrum ℂ a).Nonempty ∧
      ∃ r : ℝ, IsGreatest ((fun l : ℂ => ‖l‖) '' spectrum ℂ a) r ∧
        Tendsto (fun n : ℕ => ‖a ^ n‖ ^ (1 / (n : ℝ))) atTop (𝓝 r) := by
  have h : ∃ l ∈ spectrum ℂ a, ‖l‖ = radius a := by
    rcases (radius_nonneg a).eq_or_lt with h0 | h0
    · -- Step 3, which both proofs share.
      exact ⟨0, radius_zero a h0.symm, by rw [norm_zero, h0]⟩
    · exact on_the_circle a h0
  exact ⟨h, largest_of_exists a h⟩

end Arche.Lessons.BanachAlgebras.SpectrumSeries

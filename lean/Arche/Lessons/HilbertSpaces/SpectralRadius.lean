import Mathlib
import Arche.Lessons.HilbertSpaces.Resolvent
import Arche.Lessons.ComplexAnalysis.Analytic
import Arche.Lessons.FourierSeries.UniformBoundedness

/-!
The upper bound for `‖T^n‖^{1/n}` by the spectrum: step 3 of `ana.hilbert.spectrum.proof`.
-/

noncomputable section
open scoped InnerProductSpace
open Filter Topology Metric Set
namespace Arche.Lessons.HilbertSpaces.SpectralRadius
open Resolvent Arche.Lessons.ComplexAnalysis.PowerSeries Arche.Lessons.ComplexAnalysis.Analytic
open Arche.Lessons.FourierSeries.UniformBoundedness

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {T : H →L[ℂ] H}

/-- `φ(1/w)`, extended by the value `0` at `w = 0`. -/
def psi (T : H →L[ℂ] H) (x y : H) (w : ℂ) : ℂ := if w = 0 then 0 else phi T x y w⁻¹

/-- The coefficients of `φ(1/w) = - ∑ ⟨T^n x, y⟩ w^{n+1}`. -/
def coeff (T : H →L[ℂ] H) (x y : H) : ℕ → ℂ
  | 0 => 0
  | n + 1 => -⟪y, (T ^ n) x⟫_ℂ

variable [CompleteSpace H]

/-- Step 3: near `w = 0`, that is, for large `|λ|`, the function is a power series in `w`. -/
lemma near (x y : H) : Expansion (ball 0 (‖T‖ + 1)⁻¹) 0 (coeff T x y) (psi T x y) := by
  intro w hw
  rw [mem_ball_zero_iff] at hw
  rw [sub_zero]
  have tail : HasSum (fun n : ℕ => coeff T x y (n + 1) * w ^ (n + 1)) (psi T x y w) := by
    rcases eq_or_ne w 0 with rfl | h
    · simp [psi]
    have large : ‖T‖ < ‖w⁻¹‖ := by
      rw [norm_inv]
      have p := norm_pos_iff.mpr h
      have := (lt_inv_comm₀ p (by positivity)).mp hw
      linarith
    let L : (H →L[ℂ] H) →L[ℂ] ℂ := (innerSL ℂ y).comp (ContinuousLinearMap.apply ℂ H x)
    have s := (seriesNorm large).2.mapL L
    have e : psi T x y w = L (R T w⁻¹) := by unfold psi; rw [ite_eq_right h]; rfl
    rw [e]
    refine s.congr_fun fun n => ?_
    rw [map_neg, map_smul, inv_pow, inv_inv, smul_eq_mul]
    change -⟪y, (T ^ n) x⟫_ℂ * w ^ (n + 1) = -(w ^ (n + 1) * ⟪y, (T ^ n) x⟫_ℂ)
    ring
  have h := (hasSum_nat_add_iff (f := fun n : ℕ => coeff T x y n * w ^ n) 1).mp tail
  simpa [coeff] using h

/-- Step 3: the function `φ(1/w)`, extended to `w = 0`, is differentiable for `|w| < 1/s` if the
spectrum lies in the disc `|λ| ≤ r` with `r < s`. -/
lemma extended {r s : ℝ} (r0 : 0 ≤ r) (hr : ∀ l ∈ sigma T, ‖l‖ ≤ r) (rs : r < s) (x y : H) :
    DifferentiableOn ℂ (psi T x y) (ball 0 s⁻¹) := by
  intro w hw
  rw [mem_ball_zero_iff] at hw
  refine DifferentiableAt.differentiableWithinAt ?_
  rcases eq_or_ne w 0 with rfl | h
  · exact (differentiate (roomBall 0 _) (near x y) 0 (mem_ball_self (by positivity))).2
  have out : w⁻¹ ∉ sigma T := fun k => by
    have a := hr _ k
    rw [norm_inv] at a
    have b := (lt_inv_comm₀ (norm_pos_iff.mpr h) (r0.trans_lt rs)).mp hw
    linarith
  have d := (differentiable out x y).comp w (differentiableAt_inv h)
  refine d.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds h] with z hz
  exact ite_eq_right hz

/-- Step 3: the numbers `⟨T^n x, y⟩ s^{-n}` are bounded for each `x` and `y`. -/
lemma numbers {r s : ℝ} (r0 : 0 ≤ r) (hr : ∀ l ∈ sigma T, ‖l‖ ≤ r) (rs : r < s) (x y : H) :
    ∃ C : ℝ, ∀ n : ℕ, ‖⟪y, (T ^ n) x⟫_ℂ‖ * (s ^ n)⁻¹ ≤ C := by
  obtain ⟨q, rq, qs⟩ := exists_between rs
  have q0 : 0 < q := r0.trans_lt rq
  have s0 : 0 < s := q0.trans qs
  -- The Taylor series represents the function on the whole disc `|w| < 1/q`.
  have whole := wholeDisc isOpen_ball (extended r0 hr rq x y) Subset.rfl
  -- Its coefficients are those of the series near `0`.
  have same : taylor (psi T x y) 0 = coeff T x y := funext fun n =>
    ((onDomain (roomBall 0 _) (mem_ball_self (by positivity)) (near x y)).2 n).2.symm
  rw [same] at whole
  have at1 := (whole (s⁻¹ : ℝ) (by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact (inv_lt_inv₀ s0 q0).mpr qs)).summable.tendsto_atTop_zero.norm.bddAbove_range
  obtain ⟨C, hC⟩ := at1
  refine ⟨s * C, fun n => ?_⟩
  have h := hC (mem_range_self (n + 1))
  rw [sub_zero, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h
  change ‖-⟪y, (T ^ n) x⟫_ℂ‖ * s⁻¹ ^ (n + 1) ≤ C at h
  rw [norm_neg, inv_pow, pow_succ', mul_inv] at h
  calc _ = s * (‖⟪y, (T ^ n) x⟫_ℂ‖ * (s⁻¹ * (s ^ n)⁻¹)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h s0.le

/-- Step 3: the principle of uniform boundedness, used twice: first for the functionals
`y ↦ ⟨T^n x, y⟩ s^{-n}`, then for the operators `s^{-n} T^n`. -/
theorem twice {r s : ℝ} (r0 : 0 ≤ r) (hr : ∀ l ∈ sigma T, ‖l‖ ≤ r) (rs : r < s) :
    ∃ c : ℝ, ∀ n : ℕ, ‖T ^ n‖ * (s ^ n)⁻¹ ≤ c := by
  have s0 : 0 < s := r0.trans_lt rs
  let U (n : ℕ) : H →L[ℂ] H := (((s ^ n)⁻¹ : ℝ) : ℂ) • T ^ n
  have abs (n : ℕ) : ‖(((s ^ n)⁻¹ : ℝ) : ℂ)‖ = (s ^ n)⁻¹ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have vectors (x : H) : ∃ C : ℝ, ∀ n, ‖U n x‖ ≤ C := by
    obtain ⟨C, hC⟩ := byCategory (fun n => innerSL ℂ (U n x)) fun y => by
      obtain ⟨C, hC⟩ := numbers r0 hr rs x y
      refine ⟨C, fun n => ?_⟩
      change ‖⟪U n x, y⟫_ℂ‖ ≤ C
      rw [norm_inner_symm]
      change ‖⟪y, (((s ^ n)⁻¹ : ℝ) : ℂ) • (T ^ n) x⟫_ℂ‖ ≤ C
      rw [inner_smul_right, norm_mul, abs, mul_comm]
      exact hC n
    exact ⟨C, fun n => by simpa using hC n⟩
  obtain ⟨c, hc⟩ := byCategory U vectors
  refine ⟨c, fun n => ?_⟩
  have := hc n
  unfold U at this
  rwa [norm_smul, abs, mul_comm] at this

/-- `ana.hilbert.spectrum.proof`, step 3: if the spectrum lies in the disc `|λ| ≤ r` and `s > r`,
then `‖T^n‖^{1/n} < s` for all large `n`. -/
theorem upper {r s : ℝ} (r0 : 0 ≤ r) (hr : ∀ l ∈ sigma T, ‖l‖ ≤ r) (rs : r < s) :
    ∀ᶠ n : ℕ in atTop, ‖T ^ n‖ ^ (1 / (n : ℝ)) < s := by
  obtain ⟨q, rq, qs⟩ := exists_between rs
  have q0 : 0 < q := r0.trans_lt rq
  obtain ⟨c, hc⟩ := twice r0 hr rq
  let d := max c 1
  have d0 : 0 < d := zero_lt_one.trans_le (le_max_right _ _)
  have lim : Tendsto (fun n : ℕ => q * d ^ (1 / (n : ℝ))) atTop (𝓝 q) := by
    have := (tendsto_const_nhds (x := d)).rpow tendsto_one_div_atTop_nhds_zero_nat
      (Or.inl d0.ne')
    simpa using this.const_mul q
  filter_upwards [lim.eventually (gt_mem_nhds qs), eventually_ge_atTop 1] with n small n1
  refine lt_of_le_of_lt ?_ small
  have b : ‖T ^ n‖ ≤ q ^ n * d := by
    have := (hc n).trans (le_max_left c 1)
    rwa [← div_eq_mul_inv, div_le_iff₀ (by positivity), mul_comm] at this
  calc ‖T ^ n‖ ^ (1 / (n : ℝ)) ≤ (q ^ n * d) ^ (1 / (n : ℝ)) :=
        Real.rpow_le_rpow (norm_nonneg _) b (by positivity)
    _ = q * d ^ (1 / (n : ℝ)) := by
        rw [Real.mul_rpow (by positivity) d0.le, one_div,
          Real.pow_rpow_inv_natCast q0.le (by omega)]

end Arche.Lessons.HilbertSpaces.SpectralRadius

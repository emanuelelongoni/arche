import Arche.Lessons.FourierSeries.Unique

namespace Arche.Lessons.Astra.ClaimsDevAnaFourierUniqueInvisibleToPowers2.Weights

open Arche.Lessons.FourierSeries Bessel Fejer MeasureTheory
open scoped Real ComplexConjugate
noncomputable section

def S (f : F) (N : ℕ) := poly (band N) (a f)

lemma coord_poly (s : Finset ℤ) (c : ℤ → ℂ) (n : ℤ) :
    a (poly s c) n = if n ∈ s then c n else 0 := by
  rw [← coord]
  simp only [poly, map_sum, map_smul, inner_sum, inner_smul_right, orth]
  simp

def waves (c d b : ℂ) (k l : ℤ) : F :=
  c • e 0 + d • (e k + e (-k)) + b • (e l + e (-l))

lemma coord_waves (c d b : ℂ) (k l n : ℤ) :
    a (waves c d b k l) n =
    (if n = 0 then c else 0) + (if n = k then d else 0) + (if n = -k then d else 0)
      + (if n = l then b else 0) + (if n = -l then b else 0) := by
  rw [← coord]
  simp only [waves, map_add, map_smul, inner_add_right, inner_smul_right, orth]
  simp [mul_add, add_assoc]

lemma cos_wave (k : ℤ) (x : ℝ) :
    e k x + e (-k) x = 2 * (Real.cos (2*π*k*x) : ℂ) := by
  rw [e, e, AddCircle.fourier_neg, Complex.add_conj, AddCircle.fourier_coe_apply,
    show 2 * (π : ℂ) * Complex.I * (k : ℂ) * x / ↑(1:ℝ) =
      ↑(2*π*k*x) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I_re]
  push_cast
  rfl

lemma eval (c d b : ℂ) (k l : ℤ) (x : ℝ) :
    waves c d b k l x =
    c + d * (2 * (Real.cos (2*π*k*x) : ℂ)) + b * (2 * (Real.cos (2*π*l*x) : ℂ)) := by
  simp only [waves, add_apply, smul_apply, smul_eq_mul, cos_wave]
  simp [e]

lemma average (f : F) :
    sigma f 4 = (1/4 : ℂ) • (S f 0 + S f 1 + S f 2 + S f 3) := by
  apply Unique.averages
  funext n
  rw [← coord _ n, ← coord _ n]
  simp only [map_smul, map_add, inner_smul_right, inner_add_right, coord, sigma, S, coord_poly]
  by_cases h : n ∈ band 4
  · norm_num [band] at h; obtain ⟨hl, hu⟩ := h
    interval_cases n <;> norm_num [band, w] <;> ring
  · have out (i : ℕ) (hi : i ≤ 4) : n ∉ band i := by
      simp only [band, Finset.mem_Icc] at *
      omega
    simp [h, out 0 (by decide), out 1 (by decide), out 2 (by decide), out 3 (by decide)]

def sample := waves 3 4 2 1 3

theorem averaged_shares :
    (∀ x : ℝ, sample x = ↑(3 + 8*Real.cos (2*π*x) + 4*Real.cos (6*π*x))) ∧
    sigma sample 4 = (1/4 : ℂ) • (S sample 0 + S sample 1 + S sample 2 + S sample 3) ∧
    a sample 0 = 3 ∧ a sample 1 = 4 ∧ a sample (-1) = 4 ∧
    a sample 3 = 2 ∧ a sample (-3) = 2 ∧
    a (sigma sample 4) 0 = 3 ∧ a (sigma sample 4) 1 = 3 ∧ a (sigma sample 4) 3 = 1/2 := by
  refine ⟨?_, average _, ?_⟩
  · intro x
    rw [sample, eval]
    push_cast
    rw [show 2*(π : ℂ)*3*x = 6*π*x by ring, mul_one]
    ring
  · norm_num [sample, sigma, coord_poly, coord_waves, band, w]

lemma cut (c d b : ℂ) : S (waves c d b 3 6) 5 0 = c + 2*d := by
  have h : S (waves c d b 3 6) 5 = waves c d 0 3 6 := by
    apply Unique.averages
    funext n
    rw [S, coord_poly, coord_waves, coord_waves]
    simp only [band, Finset.mem_Icc]
    split_ifs <;> first | omega | ring
  rw [h]
  simp [waves, e]
  ring

lemma double (x : ℝ) : (Real.cos (2*π*6*x) : ℂ) =
    2 * (Real.cos (2*π*3*x) : ℂ)^2 - 1 := by
  rw [show 2*π*6*x = 2*(2*π*3*x) by ring, Real.cos_two_mul]
  push_cast
  rfl

def low := waves 3 (-2) (1/2) 3 6
def high := waves (-1/4) (-1/2) (1/8) 3 6

lemma low_value (x : ℝ) :
    low x = ↑(2*(1-Real.cos (2*π*3*x))^2 : ℝ) := by
  rw [low, eval]
  norm_num only [Int.cast_ofNat]
  rw [double]
  push_cast
  ring

lemma high_value (x : ℝ) :
    high x = ↑((1-Real.cos (2*π*3*x))^2 / 2 - 1 : ℝ) := by
  rw [high, eval]
  norm_num only [Int.cast_ofNat]
  rw [double]
  push_cast
  ring

lemma keep (c : ℂ) :
    S (ContinuousMap.const T c) 5 = ContinuousMap.const T c ∧
    sigma (ContinuousMap.const T c) 5 = ContinuousMap.const T c := by
  have coeff (n : ℤ) : a (ContinuousMap.const T c) n = if n = 0 then c else 0 := by
    change AddCircle.fourierCoeff (fun _ : T => c) n = _
    simpa [Pi.single_apply] using congrFun (AddCircle.fourierCoeff_const (T := 1) c) n
  constructor <;> apply Unique.averages <;> funext n <;>
    by_cases hn : n = 0 <;> norm_num [sigma, S, coord_poly, coeff, hn, band, w]

lemma avg (f : F) : a f 0 = ∫ t, f t ∂μ := by simp [a, AddCircle.fourierCoeff]

lemma means (f : F) :
    (∫ t, S f 5 t ∂μ) = (∫ t, f t ∂μ) ∧
    (∫ t, sigma f 5 t ∂μ) = (∫ t, f t ∂μ) := by
  simp only [← avg]
  norm_num [S, sigma, coord_poly, w, band]

lemma bounds (f : F) (lo hi : ℝ) (h : ∀ x, (f x).im = 0 ∧ lo ≤ (f x).re ∧ (f x).re ≤ hi)
    (x : T) :
    (sigma f 5 x).im = 0 ∧ lo ≤ (sigma f 5 x).re ∧ (sigma f 5 x).re ≤ hi := by
  rw [← conv]
  simp_rw [square]
  have hw (t : T) : 0 ≤ W 5 t := by unfold W; positivity
  have hc := contW 5
  have hint := integ (show Continuous (fun t : T => (W 5 t : ℂ) * f (x-t)) by fun_prop)
  rw [← RCLike.im_to_complex, ← RCLike.re_to_complex, ← integral_im hint, ← integral_re hint]
  have him (t : T) := (h t).1
  simp only [RCLike.im_to_complex, RCLike.re_to_complex, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, him, zero_mul, mul_zero, add_zero, sub_zero,
    integral_zero, true_and]
  have total (c : ℝ) : (∫ t, W 5 t * c ∂μ) = c := by
    rw [integral_mul_const, mass (by decide), one_mul]
  have int := integ (show Continuous (fun t : T => W 5 t * (f (x-t)).re) by fun_prop)
  exact ⟨(total lo).symm.le.trans (integral_mono ((integ hc).mul_const lo) int
    fun t => mul_le_mul_of_nonneg_left (h _).2.1 (hw t)),
    (integral_mono int ((integ hc).mul_const hi)
    fun t => mul_le_mul_of_nonneg_left (h _).2.2 (hw t)).trans (total hi).le⟩

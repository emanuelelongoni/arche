import Mathlib

noncomputable section
namespace Arche.Lessons.Astra.ClaimsFourierSeries1.Best

open Finset ComplexConjugate Real ZMod

variable {n : ℕ} [NeZero n]

def coeff (z : ZMod n → ℂ) (k : ZMod n) := (n:ℂ)⁻¹ * dft z k

lemma inversion (z : ZMod n → ℂ) (j : ZMod n) :
    z j = ∑ k, coeff z k * stdAddChar (k*j) := by
  have he := congrFun (dft.symm_apply_apply z) j
  rw [invDFT_apply, smul_eq_mul, mul_sum] at he
  refine he.symm.trans (sum_congr rfl fun k _ => ?_)
  rw [coeff, smul_eq_mul]
  ring

lemma correlation (z : ZMod n → ℂ) (t : ZMod n) :
    (n:ℂ) * (∑ j, conj (z j) * z (j+t)) =
    ∑ k, (‖dft z k‖^2 : ℝ) * stdAddChar (k*t) := by
  conv_lhs =>
    enter [2, 2, j, 2]
    rw [inversion z (j+t)]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [Complex.sq_norm, ← Complex.mul_conj]
  conv_rhs =>
    enter [1, 2]
    rw [dft_apply, map_sum]
  rw [mul_sum, sum_mul]
  apply sum_congr rfl
  intro j _
  rw [smul_eq_mul, map_mul (conj : ℂ →+* ℂ), ← AddChar.map_neg_eq_conj, neg_neg, mul_add,
    AddChar.map_add_eq_mul, coeff, mul_comm j k]
  have hn : (n:ℂ) ≠ 0 := NeZero.ne _
  field_simp

def S (z : ZMod n → ℂ) := ∑ j, ‖z (j+1) - z j‖^2
def area (z : ZMod n → ℂ) := (∑ j, (conj (z j) * z (j+1)).im)/2

lemma lengths (z : ZMod n → ℂ) :
    S z = 2 * ∑ j, (‖z j‖^2 - (conj (z j) * z (j+1)).re) := by
  have hs : (∑ j, ‖z (j+1)‖^2) = ∑ j, ‖z j‖^2 :=
    Fintype.sum_equiv (Equiv.addRight 1) _ _ (fun _ => rfl)
  calc
    S z = ∑ j, (‖z (j+1)‖^2 + ‖z j‖^2 - 2*(conj (z j) * z (j+1)).re) := by
      apply sum_congr rfl
      intro j _
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re,
        Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im]
      ring
    _ = _ := by rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, hs, sum_sub_distrib]; ring

def gap (a : ℝ) (w : ℂ) := 1-w.re-tan a*w.im

lemma formula (z : ZMod n → ℂ) (a : ℝ) :
    n * (S z - 4*tan a*area z) =
    2 * ∑ k, ‖dft z k‖^2 * gap a (stdAddChar k) := by
  have h₀ := congrArg Complex.re (correlation z 0)
  have h₁ := congrArg Complex.re (correlation z 1)
  have h₂ := congrArg Complex.im (correlation z 1)
  simp only [Complex.mul_re, Complex.mul_im, Complex.re_sum, Complex.im_sum,
    Complex.natCast_re, Complex.natCast_im, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, zero_mul, add_zero, sub_zero, mul_one,
    AddChar.map_zero_eq_one,
    Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add] at h₀ h₁ h₂
  rw [lengths, area, sum_sub_distrib]
  simp only [gap, mul_sub, mul_one, sum_sub_distrib, mul_left_comm _ (tan a)]
  rw [← mul_sum]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add] at *
  linear_combination 2*h₀ - 2*h₁ - 2*tan a*h₂

lemma character (k : ZMod n) :
    stdAddChar k = Complex.exp (↑(2*(k.val*(π/n))) * Complex.I) := by
  have h := stdAddChar_coe (N := n) (k.val : ℤ)
  simp only [Int.cast_natCast, natCast_zmod_val] at h
  rw [h]
  push_cast
  congr 1
  ring

lemma factor (k : ZMod n) (a : ℝ) (ha : 0 < cos a) :
    gap a (stdAddChar k) =
    2 * sin (k.val*(π/n)) * sin (k.val*(π/n) - a) / cos a := by
  rw [character, gap, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    Real.cos_two_mul, Real.sin_two_mul, Real.tan_eq_sin_div_cos, Real.sin_sub]
  field_simp
  linear_combination -2 * cos a * Real.sin_sq_add_cos_sq (k.val*π/n)

omit [NeZero n] in
lemma angle (hn : 3 ≤ n) : 0 < π/n ∧ π/n < π/2 := by
  have hn' : (2:ℝ) < n := by exact_mod_cast hn
  exact ⟨by positivity, div_lt_div_of_pos_left pi_pos (by norm_num) hn'⟩

lemma gap_pos (hn : 3 ≤ n) (k : ZMod n) (h : k ≠ 0) (h' : k ≠ 1) :
    0 < gap (π/n) (stdAddChar k) := by
  obtain ⟨ha,hb⟩ := angle hn
  have hc : 0 < cos (π/n) := cos_pos_of_mem_Ioo ⟨by linarith, hb⟩
  have hv : 1 < k.val := by
    have h0 : k.val ≠ 0 := by simpa using h
    have h1 : k.val ≠ 1 := fun e => h' (by simpa [e] using (natCast_zmod_val k).symm)
    omega
  have hl : π/n < k.val*(π/n) := lt_mul_of_one_lt_left ha (by exact_mod_cast hv)
  have hu : k.val*(π/n) < π := by
    simpa [mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)] using
      mul_lt_mul_of_pos_right (show (k.val:ℝ) < n by exact_mod_cast k.val_lt) ha
  rw [factor _ _ hc]
  exact div_pos (mul_pos (mul_pos (by norm_num) (sin_pos_of_pos_of_lt_pi (ha.trans hl) hu))
    (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))) hc

lemma gap_nonneg (hn : 3 ≤ n) (k : ZMod n) : 0 ≤ gap (π/n) (stdAddChar k) := by
  by_cases h : k = 0
  · simp [h, gap]
  by_cases h' : k = 1
  · have : Fact (1 < n) := ⟨by omega⟩
    obtain ⟨ha,hb⟩ := angle hn
    rw [factor _ _ (cos_pos_of_mem_Ioo ⟨by linarith, hb⟩), h', ZMod.val_one]
    simp
  exact (gap_pos hn k h h').le

/-- Equality leaves only the constant and once counterclockwise modes.
The coefficient b may vanish, in which case the polygon is a point. -/
theorem certificate (hn : 3 ≤ n) (z : ZMod n → ℂ) :
    area z ≤ S z / (4*tan (π/n)) ∧
    (area z = S z / (4*tan (π/n)) →
      ∃ a b : ℂ, ∀ j : ZMod n, z j = a + b*stdAddChar j) := by
  have h : Fact (1 < n) := ⟨by omega⟩
  have hn' : 0 < (n:ℝ) := by positivity
  have hp : 0 < 4*tan (π/n) := mul_pos (by norm_num)
    (tan_pos_of_pos_of_lt_pi_div_two (angle hn).1 (angle hn).2)
  have he := formula z (π/n)
  have ht (k : ZMod n) (_ : k ∈ univ) :
      0 ≤ ‖dft z k‖^2 * gap (π/n) (stdAddChar k) :=
    mul_nonneg (sq_nonneg _) (gap_nonneg hn k)
  constructor
  · rw [le_div_iff₀ hp, mul_comm, ← sub_nonneg]
    apply nonneg_of_mul_nonneg_right _ hn'
    rw [he]
    exact mul_nonneg (by norm_num) (sum_nonneg ht)
  intro heq
  rw [eq_div_iff hp.ne', mul_comm] at heq
  rw [heq, sub_self, mul_zero] at he
  have hz := (sum_eq_zero_iff_of_nonneg ht).mp
    ((mul_eq_zero.mp he.symm).resolve_left (by norm_num))
  refine ⟨coeff z 0, coeff z 1, fun j => ?_⟩
  rw [inversion z j]
  calc
    _ = ∑ k ∈ ({0,1} : Finset (ZMod n)), coeff z k * stdAddChar (k*j) := by
      refine (sum_subset (subset_univ _) ?_).symm
      intro k hk hm
      simp at hm
      have hzero := (mul_eq_zero.mp (hz k hk)).resolve_right (gap_pos hn k hm.1 hm.2).ne'
      have hd : dft z k = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hzero)
      simp [coeff, hd]
    _ = _ := by rw [sum_pair zero_ne_one]; simp

end Arche.Lessons.Astra.ClaimsFourierSeries1.Best

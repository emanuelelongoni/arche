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
  rw [smul_eq_mul, map_mul, ← AddChar.map_neg_eq_conj, neg_neg, mul_add,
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
    mul_zero, zero_mul, zero_add, add_zero, sub_zero, mul_one,
    AddChar.map_zero_eq_one, one_mul, Complex.one_re, Complex.one_im,
    Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add] at h₀ h₁ h₂
  rw [lengths, area, sum_sub_distrib]
  simp only [gap, mul_sub, mul_one, sum_sub_distrib, mul_left_comm _ (tan a)]
  simp only [Complex.sq_norm, Complex.normSq_apply] at *
  linear_combination 2*h₀ - 2*h₁ - 2*tan a*h₂

lemma character (k : ZMod n) :
    stdAddChar k = Complex.exp (↑(2*(k.val*(π/n))) * Complex.I) := by
  have h := stdAddChar_coe (N := n) (k.val : ℤ)
  simp only [Int.cast_natCast, natCast_zmod_val] at h
  rw [h]
  push_cast
  congr 1
  ring

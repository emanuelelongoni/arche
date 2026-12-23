import Mathlib

namespace Arche.Lessons.HilbertSpaces.VonNeumann
open scoped ComplexConjugate ComplexInnerProductSpace
open ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- ana.hilbert.von-neumann.proof, step 1. The adjoint sum includes the
constant term, which is then subtracted. -/
theorem poisson (T : H →L[ℂ] H) (ht : ‖T‖ < 1) (w : ℂ) (hw : ‖w‖ = 1) :
    let B := conj w • T
    let A := 1 - B
    let R := ∑' n : ℕ, B^n
    let L := ∑' n : ℕ, (w • adjoint T)^n
    let K := R + L - 1
    A * R = 1 ∧ adjoint A * L = 1 ∧
    K = L * (1 - adjoint T * T) * R ∧
    ∀ x, ⟪x, K x⟫ = (↑(‖R x‖^2 - ‖T (R x)‖^2) : ℂ) ∧
      0 ≤ ‖R x‖^2 - ‖T (R x)‖^2 := by
  intro B A R L K
  have small : ‖B‖ < 1 := by simpa [B, norm_smul, hw] using ht
  have small' : ‖w • adjoint T‖ < 1 := by simpa [norm_smul, hw] using ht
  have ast : adjoint A = 1 - w • adjoint T := by
    change star (1 - conj w • T) = 1 - w • star T
    rw [star_sub, star_one, star_smul]
    simp
  have ar : A * R = 1 := mul_neg_geom_series B small
  have al : adjoint A * L = 1 := by rw [ast]; exact mul_neg_geom_series _ small'
  have la : L * adjoint A = 1 := by rw [ast]; exact geom_series_mul_neg _ small'
  have prod : (w • adjoint T) * B = adjoint T * T := by
    rw [show B = conj w • T from rfl, smul_mul_assoc, mul_smul_comm, smul_smul,
      Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]
    simp
  have defect : adjoint A + A - adjoint A * A = 1 - adjoint T * T := by
    rw [ast, ← prod]
    change 1 - w • adjoint T + (1 - B) - (1 - w • adjoint T) * (1 - B) = _
    noncomm_ring
  have factor : K = L * (1 - adjoint T * T) * R := by
    rw [← defect, mul_sub, mul_add, ← mul_assoc L (adjoint A), la, one_mul,
        sub_mul, add_mul, mul_assoc L A R, ar, mul_one]
    rfl
  refine ⟨ar, al, factor, fun x => ?_⟩
  have move (y : H) : ⟪x, L y⟫ = ⟪R x, y⟫ := by
    calc
      _ = ⟪A (R x), L y⟫ := by rw [← show (A * R) x = A (R x) from rfl, ar]; rfl
      _ = _ := by
        rw [← adjoint_inner_right, ← show (adjoint A * L) y = adjoint A (L y) from rfl, al]
        rfl
  constructor
  · rw [factor]
    change ⟪x, L (R x - adjoint T (T (R x)))⟫ = _
    rw [move, inner_sub_right, adjoint_inner_right, inner_self_eq_norm_sq_to_K,
      inner_self_eq_norm_sq_to_K, Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_pow]
    rfl
  · have h := (T.le_opNorm (R x)).trans (mul_le_of_le_one_left (norm_nonneg _) ht.le)
    exact sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) h 2)
end Arche.Lessons.HilbertSpaces.VonNeumann

import Arche.Lessons.Quantum.Shared
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-! ana.quantum.uncertainty.proof. -/

open Matrix
open scoped Kronecker ComplexOrder MatrixOrder
open Arche.Lessons.Quantum.Shared

noncomputable section
namespace Arche.Lessons.Quantum.Uncertainty

variable {ι J : Type*} [Fintype ι] [DecidableEq ι]

/-- The square root of a state. -/
theorem root {ρ : Op ι} (h : ρ.PosSemidef) : ∃ R : Op ι, R.IsHermitian ∧ R * R = ρ :=
  ⟨CFC.sqrt ρ, (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).1,
    CFC.sqrt_mul_sqrt_self ρ (nonneg_iff_posSemidef.mpr h)⟩

/-- A matrix as a vector: the inner product is `∑ conj m_ij n_ij`. -/
def vec (M : Op ι) : EuclideanSpace ℂ (ι × ι) := WithLp.toLp 2 fun p => M p.1 p.2

omit [DecidableEq ι] in
theorem inner_vec (M N : Op ι) : inner ℂ (vec M) (vec N) = (Mᴴ * N).trace := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type, Finset.sum_comm, trace_sum_diag]
  simp only [Matrix.mul_apply, vec, RCLike.inner_apply, conjTranspose_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- Step 1. `|tr (ρ S* T)|² ≤ tr (ρ S* S) tr (ρ T* T)`. -/
theorem step1 {ρ : Op ι} (h : ρ.PosSemidef) (S T : Op ι) :
    ‖mean ρ (Sᴴ * T)‖ ^ 2 ≤ (mean ρ (Sᴴ * S)).re * (mean ρ (Tᴴ * T)).re := by
  obtain ⟨R, hR, sq⟩ := root h
  have e (S T : Op ι) : mean ρ (Sᴴ * T) = inner ℂ (vec (S * R)) (vec (T * R)) := by
    rw [inner_vec, conjTranspose_mul, hR.eq, mean, ← sq, Matrix.mul_assoc, trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have n (S : Op ι) : (mean ρ (Sᴴ * S)).re = ‖vec (S * R)‖ ^ 2 := by
    rw [e, inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [e, n, n, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2

/-- `A - a` with `a = tr (ρ A)`. -/
def centred (ρ A : Op ι) : Op ι := A - mean ρ A • 1

/-- The spread `Δ_ρ A`. -/
def spread (ρ A : Op ι) : ℝ := √(mean ρ (centred ρ A * centred ρ A)).re

omit [DecidableEq ι] in
theorem mean_star {ρ A B : Op ι} (hρ : ρ.IsHermitian) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    star (mean ρ (A * B)) = mean ρ (B * A) := by
  rw [mean, ← trace_conjTranspose, conjTranspose_mul, conjTranspose_mul, hρ.eq, hA.eq, hB.eq,
    trace_mul_comm, mean]

/-- The mean of an observable is real, and `A - a` is self-adjoint. -/
theorem centred_herm {ρ A : Op ι} (hρ : ρ.IsHermitian) (hA : A.IsHermitian) :
    star (mean ρ A) = mean ρ A ∧ (centred ρ A).IsHermitian := by
  have r : star (mean ρ A) = mean ρ A := by
    simpa using mean_star hρ hA (isHermitian_one)
  refine ⟨r, ?_⟩
  rw [IsHermitian, centred, conjTranspose_sub, conjTranspose_smul, conjTranspose_one, r, hA.eq]

/-- The number under the root is real and at least 0, so `Δ² = tr (ρ (A - a)²)`. -/
theorem spread_sq {ρ A : Op ι} (hρ : IsState ρ) (hA : A.IsHermitian) :
    ((spread ρ A ^ 2 : ℝ) : ℂ) = mean ρ (centred ρ A * centred ρ A) := by
  have h := (centred_herm hρ.pos.1 hA).2
  have p : 0 ≤ mean ρ (centred ρ A * centred ρ A) := by
    refine mean_nonneg hρ.pos ?_
    have := posSemidef_conjTranspose_mul_self (centred ρ A)
    rwa [h.eq] at this
  rw [Complex.le_def] at p
  rw [spread, Real.sq_sqrt p.1]
  exact Complex.ext rfl p.2

/-- `Δ²` is the variance of the outcomes `a_j` with the probabilities `tr (ρ P_j)`. -/
theorem variance [Fintype J] [DecidableEq J] {ρ : Op ι} (P : J → Op ι)
    (orth : ∀ i j, P i * P j = if i = j then P i else 0) (sum : ∑ j, P j = 1) (a : J → ℝ) :
    mean ρ (∑ j, (a j : ℂ) • P j) = ∑ j, (a j : ℂ) * mean ρ (P j) ∧
    mean ρ (centred ρ (∑ j, (a j : ℂ) • P j) * centred ρ (∑ j, (a j : ℂ) • P j)) =
      ∑ j, ((a j : ℂ) - mean ρ (∑ j, (a j : ℂ) • P j)) ^ 2 * mean ρ (P j) := by
  have lin (c : J → ℂ) : mean ρ (∑ j, c j • P j) = ∑ j, c j * mean ρ (P j) := by
    simp only [mean, Finset.mul_sum, trace_sum, mul_smul_comm, trace_smul, smul_eq_mul]
  refine ⟨lin _, ?_⟩
  generalize hm : mean ρ (∑ j, (a j : ℂ) • P j) = m
  have c : centred ρ (∑ j, (a j : ℂ) • P j) = ∑ j, ((a j : ℂ) - m) • P j := by
    simp only [centred, hm, sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, sum]
  rw [c, ← lin]
  congr 1
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.sum_eq_single i]
  · rw [smul_mul_smul_comm, orth, ite_eq_left rfl, sq]
  · intro j _ h
    rw [smul_mul_smul_comm, orth, ite_eq_right h.symm, smul_zero]
  · simp

/-- Step 2. -/
theorem step2 {ρ A B : Op ι} (hρ : IsState ρ) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ‖(ρ * (A * B - B * A)).trace‖ / 2 ≤ spread ρ A * spread ρ B := by
  obtain ⟨-, hA'⟩ := centred_herm hρ.pos.1 hA
  obtain ⟨-, hB'⟩ := centred_herm hρ.pos.1 hB
  have com : A * B - B * A =
      centred ρ A * centred ρ B - centred ρ B * centred ρ A := by
    simp only [centred, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    module
  set z := mean ρ (centred ρ A * centred ρ B) with hz
  have im : (ρ * (A * B - B * A)).trace = 2 * Complex.I * z.im := by
    rw [com, mul_sub, trace_sub]
    change z - mean ρ (centred ρ B * centred ρ A) = _
    rw [← mean_star hρ.pos.1 hA' hB', ← hz]
    exact Complex.ext (by simp) (by simp; ring)
  have cs := step1 hρ.pos (centred ρ A) (centred ρ B)
  rw [hA'.eq, hB'.eq, ← hz] at cs
  rw [im]
  calc ‖2 * Complex.I * (z.im : ℂ)‖ / 2 = |z.im| := by simp
    _ ≤ ‖z‖ := Complex.abs_im_le_norm z
    _ ≤ spread ρ A * spread ρ B := by
        refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        have a := congrArg Complex.re (spread_sq hρ hA)
        have b := congrArg Complex.re (spread_sq hρ hB)
        rw [Complex.ofReal_re] at a b
        rw [mul_pow, a, b]
        exact cs

/-- ana.quantum.uncertainty.proof. The numbers under the roots are real and at least 0. -/
theorem robertson {ρ A B : Op ι} (hρ : IsState ρ) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ((spread ρ A ^ 2 : ℝ) : ℂ) = mean ρ ((A - mean ρ A • 1) * (A - mean ρ A • 1)) ∧
    ((spread ρ B ^ 2 : ℝ) : ℂ) = mean ρ ((B - mean ρ B • 1) * (B - mean ρ B • 1)) ∧
    1 / 2 * ‖(ρ * (A * B - B * A)).trace‖ ≤ spread ρ A * spread ρ B :=
  ⟨spread_sq hρ hA, spread_sq hρ hB, by linarith [step2 hρ hA hB]⟩

end Arche.Lessons.Quantum.Uncertainty

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

set_option autoImplicit false

namespace Arche.Developments.QuarterTurn.Claim4

open Module.End Polynomial

/-!
Certificate for the claim `m4` of `dev.lin.invariant.field.quarter-turn`, stated in the section "Two
products". A product of operators is their composition: `(A * B) v = A (B v)`.
-/

/-- An eigenvector `v` of `AB` for `c ≠ 0` gives the eigenvector `B v` of `BA`. No dimension is
assumed. -/
theorem step {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (A B : Module.End K V) (c : K)
    (hc : c ≠ 0) (v : V) (h : (A * B) v = c • v) (hv : v ≠ 0) :
    B v ≠ 0 ∧ (B * A) (B v) = c • B v := by
  constructor
  · intro h0
    change A (B v) = c • v at h
    rw [h0, map_zero] at h
    exact (smul_ne_zero hc hv) h.symm
  · change B ((A * B) v) = c • B v
    rw [h, map_smul]

/-- For square matrices `AB` and `BA` have the same eigenvalues. -/
theorem same {K n : Type*} [Field K] [Fintype n] [DecidableEq n] (A B : Matrix n n K) (c : K) :
    HasEigenvalue (Matrix.toLin' (A * B)) c ↔ HasEigenvalue (Matrix.toLin' (B * A)) c := by
  have h : ∀ M : Matrix n n K, (Matrix.toLin' M).charpoly = M.charpoly :=
    fun M => Matrix.charpoly_mulVecLin M
  rw [hasEigenvalue_iff_isRoot_charpoly, hasEigenvalue_iff_isRoot_charpoly, h, h,
    Matrix.charpoly_mul_comm]

/-- The polynomial `F` with `F' = f` and `F(0) = 0`: the coefficient `a` of `t ^ n` gives the
coefficient `a / (n + 1)` of `t ^ (n + 1)`. -/
noncomputable def I : Module.End ℝ ℝ[X] :=
  lsum fun n => (monomial (n + 1)).comp (LinearMap.lsmul ℝ ℝ ((n : ℝ) + 1)⁻¹)

/-- The derivative as an operator on the real polynomials. -/
noncomputable def D : Module.End ℝ ℝ[X] := derivative

/-- The value of `I` on one term. -/
theorem I_monomial (n : ℕ) (a : ℝ) : I (monomial n a) = monomial (n + 1) (((n : ℝ) + 1)⁻¹ * a) := by
  simp [I, lsum_apply, sum_monomial_index]

/-- First `I`, then `D`: nothing has changed. -/
theorem D_mul_I : D * I = 1 := by
  refine lhom_ext' fun n => LinearMap.ext_ring ?_
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  change derivative (I (monomial n 1)) = monomial n 1
  rw [I_monomial, derivative_monomial]
  simp [hn]

/-- `I f` has the value `0` at `0`. -/
theorem eval_I (f : ℝ[X]) : (I f).eval 0 = 0 := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, eval_add, hp, hq, add_zero]
  | monomial n a => simp [I_monomial, eval_monomial]

/-- `I f` is the one polynomial `F` with `F' = f` and `F(0) = 0`. -/
theorem I_eq_iff (f F : ℝ[X]) : I f = F ↔ derivative F = f ∧ F.eval 0 = 0 := by
  have hI : derivative (I f) = f := LinearMap.congr_fun D_mul_I f
  constructor
  · rintro rfl
    exact ⟨hI, eval_I f⟩
  · rintro ⟨h1, h2⟩
    have h3 : derivative (I f - F) = 0 := by rw [derivative_sub, hI, h1, sub_self]
    have h4 := eq_C_of_derivative_eq_zero h3
    have h5 := congrArg (eval 0) h4
    rw [eval_sub, eval_I, h2, eval_C, sub_zero] at h5
    rw [← h5, C_0] at h4
    exact sub_eq_zero.1 h4

/-- The claim `m4`. -/
theorem certificate :
    -- operators on any vector space
    (∀ (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (A B : Module.End K V) (c : K),
      c ≠ 0 → ∀ v : V, (A * B) v = c • v → v ≠ 0 → B v ≠ 0 ∧ (B * A) (B v) = c • B v) ∧
    -- square matrices: the same eigenvalues
    (∀ (K n : Type*) [Field K] [Fintype n] [DecidableEq n] (A B : Matrix n n K) (c : K),
      HasEigenvalue (Matrix.toLin' (A * B)) c ↔ HasEigenvalue (Matrix.toLin' (B * A)) c) ∧
    -- the example, over every field
    (∀ (K : Type*) [Field K],
      (!![1, 0; 0, 0] * !![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) K) = !![0, 1; 0, 0] ∧
      (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) K) ≠ 0 ∧
      (!![0, 1; 0, 0] * !![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) K) = 0 ∧
      (¬ ∃ Q : (Matrix (Fin 2) (Fin 2) K)ˣ,
        (↑Q⁻¹ : Matrix (Fin 2) (Fin 2) K) * (!![1, 0; 0, 0] * !![0, 1; 0, 0]) *
          (Q : Matrix (Fin 2) (Fin 2) K) =
          !![0, 1; 0, 0] * !![1, 0; 0, 0]) ∧
      (!![1, 0; 0, 0] * !![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) K).charpoly = X ^ 2 ∧
      (!![0, 1; 0, 0] * !![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) K).charpoly = X ^ 2) ∧
    -- `A` invertible
    (∀ (K n : Type*) [Field K] [Fintype n] [DecidableEq n] (A : (Matrix n n K)ˣ)
      (B : Matrix n n K), B * (A : Matrix n n K) =
        (↑A⁻¹ : Matrix n n K) * ((A : Matrix n n K) * B) * (A : Matrix n n K)) ∧
    -- the real polynomials
    (∀ f F : ℝ[X], I f = F ↔ derivative F = f ∧ F.eval 0 = 0) ∧
    (∀ f : ℝ[X], D f = derivative f) ∧
    D * I = 1 ∧ ¬ HasEigenvalue (D * I) 0 ∧ HasEigenvalue (I * D) 0 := by
  refine ⟨fun K V _ _ _ A B c => step A B c, fun K n _ _ _ => same, fun K _ => ?_,
    fun K n _ _ _ A B => ?_, I_eq_iff, fun _ => rfl, D_mul_I, fun h => ?_, ?_⟩
  · have h1 : (!![1, 0; 0, 0] * !![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) K) = !![0, 1; 0, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    have h2 : (!![0, 1; 0, 0] * !![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) K) = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    have h3 : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) K) ≠ 0 := fun h =>
      one_ne_zero (congrFun (congrFun h 0) 1)
    have h4 : (!![0, 1; 0, 0] * !![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) K).charpoly = X ^ 2 := by
      rw [h2, Matrix.charpoly_zero, Fintype.card_fin]
    refine ⟨h1, h3, h2, ?_, by rw [Matrix.charpoly_mul_comm, h4], h4⟩
    rintro ⟨Q, hQ⟩
    rw [h1, h2] at hQ
    apply h3
    have h5 := congrArg (fun M => (Q : Matrix (Fin 2) (Fin 2) K) * M *
      (↑Q⁻¹ : Matrix (Fin 2) (Fin 2) K)) hQ
    simpa [mul_assoc] using h5
  · rw [← mul_assoc, Units.inv_mul, one_mul]
  · obtain ⟨f, hf⟩ := h.exists_hasEigenvector
    have h1 := hf.apply_eq_smul
    rw [D_mul_I, zero_smul] at h1
    exact hf.2 h1
  · refine hasEigenvalue_of_hasEigenvector (x := (1 : ℝ[X]))
      (hasEigenvector_iff.2 ⟨mem_eigenspace_iff.2 ?_, one_ne_zero⟩)
    rw [zero_smul]
    change I (derivative 1) = 0
    rw [derivative_one, map_zero]

end Arche.Developments.QuarterTurn.Claim4

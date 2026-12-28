import Mathlib
namespace Arche.Lessons.Astra.ClaimsLinCharpolyCayleyHamilton1.Apply
open MeasureTheory Set Real Filter Topology
noncomputable section

open Matrix Polynomial

theorem nextTerms (A : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ)
    (h : A.charpoly = X^3 - 2 * X^2 + 5)
    (h₀ : v 0 = 1) (h₁ : (A *ᵥ v) 0 = 0) (h₂ : ((A^2) *ᵥ v) 0 = 3) :
    ((A^3) *ᵥ v) 0 = 1 ∧ ((A^4) *ᵥ v) 0 = 2 := by
  have e := A.aeval_self_charpoly
  rw [h] at e
  simp only [map_add, map_sub, map_mul, map_pow, aeval_X, map_ofNat] at e
  have eq : A^3 = (2:ℝ) • A^2 - (5:ℝ) • 1 := by
    rw [show (2:ℝ) • A^2 = 2 * A^2 by norm_cast; simp [two_smul, two_mul],
        show (5:ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) = 5 by norm_cast; simp]
    exact sub_eq_zero.mp (by rw [sub_sub_eq_add_sub, add_sub_right_comm]; grind)
  have x₃ : ((A^3) *ᵥ v) 0 = 1 := by
    rw [eq, sub_mulVec, smul_mulVec, smul_mulVec, one_mulVec]
    norm_num [h₂, h₀]
  refine ⟨x₃, ?_⟩
  rw [show A^4 = (A^3)*A from pow_succ A 3, eq, sub_mul, Matrix.smul_mul,
    Matrix.smul_mul, one_mul, ← pow_succ, sub_mulVec, smul_mulVec, smul_mulVec]
  norm_num [x₃, h₁]

theorem cubic (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A.charpoly = X^3 - X) :
    A^3 = A ∧ A^5 = A ∧ A^2 ≠ 1 ∧ A^2 ≠ A := by
  have e := A.aeval_self_charpoly
  rw [hA, map_sub, map_pow, aeval_X, sub_eq_zero] at e
  have ev (μ : ℝ) (hμ : μ ^ 3 - μ = 0) : Module.End.HasEigenvalue A.mulVecLin μ := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_mulVecLin, hA, Polynomial.IsRoot]
    simpa using hμ
  refine ⟨e, by rw [show A^5 = A^2 * A^3 from pow_add A 2 3, e, ← pow_succ, e], ?_, ?_⟩
  · intro H
    obtain ⟨v,hv⟩ := (ev 0 (by norm_num)).exists_hasEigenvector
    have E := hv.pow_apply 2
    rw [← Matrix.mulVecLin_pow, H, Matrix.mulVecLin_one] at E
    exact hv.2 (by simpa using E)
  · intro H
    obtain ⟨v,hv⟩ := (ev (-1) (by norm_num)).exists_hasEigenvector
    have E := hv.pow_apply 2
    rw [← Matrix.mulVecLin_pow, H, hv.apply_eq_smul] at E
    have := smul_left_injective ℝ hv.2 E
    norm_num at this

theorem same {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (h : A.charpoly = B.charpoly) :
    aeval B A.charpoly = 0 := by
  rw [h, B.aeval_self_charpoly]

theorem inverse {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (h : A.charpoly = X^3 - 4 * X + 2) :
    A⁻¹ = (2:ℚ) • 1 - (1/2:ℚ) • A^2 ∧
    A⁻¹ ≠ (1/2:ℚ) • A^2 - (2:ℚ) • 1 ∧ A⁻¹ ≠ A^2 - (4:ℚ) • 1 := by
  have hn : n ≠ 0 := by
    intro hn
    subst n
    have u := congrArg (Polynomial.eval 0) h
    norm_num at u
  have : NeZero n := ⟨hn⟩
  have e := A.aeval_self_charpoly
  rw [h] at e
  simp only [map_add, map_sub, map_mul, map_pow, aeval_X, map_ofNat] at e
  have e' : A^3 - (4:ℚ) • A + (2:ℚ) • 1 = 0 := by
    norm_cast
    simpa [nsmul_eq_mul] using e
  have r : A * ((2:ℚ) • 1 - (1/2:ℚ) • A^2) = 1 := by
    rw [mul_sub, Matrix.mul_smul, Matrix.mul_smul, mul_one, ← pow_succ']
    linear_combination (norm := module) (-1/2:ℚ) • e'
  rw [Matrix.inv_eq_right_inv r]
  refine ⟨rfl, ?_, ?_⟩
  · intro H
    have r' := r
    rw [H, ← neg_sub, Matrix.mul_neg] at r'
    have E : (2:ℚ) • (1:Matrix (Fin n) (Fin n) ℚ) = 0 := by
      linear_combination (norm := module) -r - r'
    exact (smul_ne_zero (by norm_num : (2:ℚ) ≠ 0) one_ne_zero) E
  · intro H
    have E : (3:ℚ) • (1:Matrix (Fin n) (Fin n) ℚ) = 0 := by
      rw [H, mul_sub, Matrix.mul_smul, mul_one, ← pow_succ'] at r
      linear_combination (norm := module) e' - r
    exact (smul_ne_zero (by norm_num : (3:ℚ) ≠ 0) one_ne_zero) E

def stair (a b c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1,a,b; 0,2,c; 0,0,3]

theorem secondStair :
    (∀ a b c : ℝ, let T := stair a b c
      ((T - 1) * (T - (2:ℝ) • 1)) *ᵥ ![0,1,0] = 0) ∧
    (let T := stair 1 0 0
     (T - (2:ℝ) • 1) *ᵥ ![0,1,0] ≠ 0 ∧
     ((T - (2:ℝ) • 1) * (T - (3:ℝ) • 1)) *ᵥ ![0,1,0] ≠ 0 ∧
     ((T - 1) * (T - (3:ℝ) • 1)) *ᵥ ![0,1,0] ≠ 0) := by
  constructor
  · intro a b c
    funext i
    fin_cases i <;> norm_num [stair, Matrix.mul_apply, mulVec, dotProduct, Fin.sum_univ_succ, Matrix.one_apply]
  · refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have e := congrFun h 0
      norm_num [stair, mulVec, dotProduct, Fin.sum_univ_succ, Matrix.one_apply] at e
    · have e := congrFun h 0
      norm_num [stair, Matrix.mul_apply, mulVec, dotProduct, Fin.sum_univ_succ, Matrix.one_apply] at e
    · have e := congrFun h 1
      norm_num [stair, Matrix.mul_apply, mulVec, dotProduct, Fin.sum_univ_succ, Matrix.one_apply] at e

end
end Arche.Lessons.Astra.ClaimsLinCharpolyCayleyHamilton1.Apply

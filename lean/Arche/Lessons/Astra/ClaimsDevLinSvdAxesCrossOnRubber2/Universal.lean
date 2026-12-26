import Arche.Lessons.SingularValues.Consequences
import Arche.Lessons.SingularValues.Gram

namespace Arche.Lessons.Astra.ClaimsDevLinSvdAxesCrossOnRubber2.Universal
open Matrix Module Polynomial
open Arche.Lessons.SingularValues Existence Consequences
open scoped Matrix
noncomputable section

abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
variable {n : ℕ}

/-- Gram roots counted with multiplicity, as in lin.svd.false-absolute-eigenvalues. -/
def sv (A : M n) : Multiset ℝ :=
  (Aᴴ * A).charpoly.roots.map fun z => Real.sqrt ‖z‖

lemma values (A : M n) (d : SVD A.toEuclideanLin n n) :
    sv A = Finset.univ.val.map d.σ := by
  let r : Fin n → ℂ := fun i => ↑(d.σ i ^ 2)
  have diag : LinearMap.toMatrix d.v.toBasis d.v.toBasis (Aᴴ * A).toEuclideanLin =
      Matrix.diagonal r := by
    have mul : (Aᴴ * A).toEuclideanLin = Aᴴ.toEuclideanLin * A.toEuclideanLin :=
      Matrix.toLpLin_mul 2 2 2 _ _
    rw [mul, toEuclideanLin_conjTranspose_eq_adjoint]
    ext i j
    rw [LinearMap.toMatrix_apply, diagonal_apply]
    by_cases h : i = j <;> simp [gram d,h,r]
  have cp : (Aᴴ * A).charpoly = (Matrix.diagonal r).charpoly := by
    rw [← diag, LinearMap.charpoly_toMatrix,toEuclideanLin_eq_toLin_orthonormal,charpoly_toLin]
  have dr : (Matrix.diagonal r).charpoly.roots = Finset.univ.val.map r := by
    rw [charpoly_diagonal, Polynomial.roots_prod _ _ (by
      simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero])]
    simp
  rw [sv,cp,dr,Multiset.map_map]
  congr 1
  funext i
  simp [r, Real.sqrt_sq (d.nn i),abs_of_nonneg (d.nn i)]

lemma bound (A : M n) (hn : 0 < n) :
    ∃ s, IsGreatest {x | x ∈ sv A} s ∧
      ∀ z : ℂ, Module.End.HasEigenvalue A.toEuclideanLin z → ‖z‖ ≤ s := by
  obtain ⟨d,_⟩ := spectral A.toEuclideanLin (n := n) (m := n) (by simp) (by simp)
  let i : Fin n := ⟨0,hn⟩
  refine ⟨d.σ i, ⟨?_,?_⟩,?_⟩
  · simp [values A d]
  · intro x hx
    change x ∈ sv A at hx
    rw [values A d] at hx
    obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp hx
    exact d.anti (Fin.le_def.mpr (Nat.zero_le _))
  intro z hz
  obtain ⟨v,hv,nz⟩ := hz.exists_hasEigenvector
  have b := upper d.v d.σ (gram d) (d.nn i)
    (fun j => ⟨d.nn j,d.anti (Fin.le_def.mpr (Nat.zero_le _))⟩) v
  rw [End.mem_eigenspace_iff.mp hv, norm_smul] at b
  exact le_of_mul_le_mul_right b (norm_pos_iff.mpr nz)

def shift : M 2 := !![0,1;0,0]

theorem true_for_all (A : M n) :
    (0 < n → ∃ s, IsGreatest {x | x ∈ sv A} s ∧
      ∀ z : ℂ, Module.End.HasEigenvalue A.toEuclideanLin z → ‖z‖ ≤ s) ∧
    (IsUnit A ↔ 0 ∉ sv A) ∧
    sv (shift^2) ≠ (sv shift).map (fun x => x^2) ∧
    sv Aᴴ = sv A ∧
    sv ((-1 : M 1) + 1) ≠ (sv (-1 : M 1)).map (fun x => x + 1) := by
  refine ⟨bound A, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, ← Multiset.prod_eq_zero_iff,
      show (sv A).prod = ‖A.det‖ from (Gram.products A).1, norm_eq_zero]
  · have sq : shift^2 = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [shift,pow_two,Matrix.mul_apply,Fin.sum_univ_two]
    have val : sv shift = {0,1} := Gram.shift.2.2.2.1
    intro e
    have h : (1 : ℝ) ∈ sv (shift^2) := by rw [e,val]; simp
    simp [sq,sv,charpoly_zero,roots_pow,two_smul] at h
  · rw [sv,sv,conjTranspose_conjTranspose,charpoly_mul_comm]
  · norm_num [sv,charpoly_zero,charpoly_one,show (X - 1 : ℂ[X]).roots = {1} by
      simpa using roots_X_sub_C (1 : ℂ)]

end
end Arche.Lessons.Astra.ClaimsDevLinSvdAxesCrossOnRubber2.Universal


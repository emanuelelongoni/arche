import Arche.Lessons.SingularValues.Consequences

open Arche.Lessons.SingularValues.Existence
open Arche.Lessons.SingularValues.Consequences
open Module LinearMap
open scoped InnerProductSpace
noncomputable section

namespace Arche.Lessons.Astra.ClaimsDevLinSvdCompressFiftyTerms1.Residual

variable {m n : ℕ}

abbrev Table (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ

def decomp (A : Table m n) : SVD A.toEuclideanLin n m :=
  Classical.choose (spectral A.toEuclideanLin (by simp) (by simp))

/-- The first singular value has index zero. Continue both lists by zeros. -/
def sv (A : Table m n) (i : ℕ) : ℝ :=
  if h : i < n then (decomp A).σ ⟨i,h⟩ else 0

lemma shift (A B : Table m n) {k : ℕ} (hB : B.rank ≤ k) (i : ℕ) :
    sv A (k+i) ≤ sv (A-B) i := by
  obtain ⟨R,_,hr,heq,_⟩ := lowRank (decomp (A-B)) i
  obtain ⟨P,_,_,hp,hmin⟩ := lowRank (decomp A) (k+i)
  have br : finrank ℝ B.toEuclideanLin.range ≤ k := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, ← Matrix.rank_eq_finrank_range_toLin]
    exact hB
  have rank : finrank ℝ (B.toEuclideanLin + R).range ≤ k+i :=
    (Submodule.finrank_mono (range_add_le _ _)).trans
      ((Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add br hr))
  change _ = sv _ _ at hp heq
  rw [← hp, ← heq, map_sub Matrix.toEuclideanLin, sub_sub]
  exact hmin _ rank


lemma squares (A : Table m n) :
    (∑ i : Fin n, sv A i.val ^ 2) = ∑ j : Fin n, ∑ r : Fin m, A r j ^ 2 := by
  let d := decomp A
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  calc
    _ = ∑ i : Fin n, d.σ i ^ 2 := by simp [d,sv]
    _ = ∑ i : Fin n, ∑ j : Fin n, d.σ i ^ 2 * ‖⟪d.v i,e j⟫_ℝ‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.mul_sum,e.sum_sq_norm_inner_left,d.v.orthonormal.1]
      simp
    _ = ∑ j : Fin n, ‖A.toEuclideanLin (e j)‖ ^ 2 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => (lengthSq d.v d.σ (gram d) (e j)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [EuclideanSpace.norm_sq_eq]
      simp [e, EuclideanSpace.basisFun_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        Matrix.mulVec_single, Matrix.col, Real.norm_eq_abs]

theorem m2 (A B : Table m n) (k : ℕ) (hB : B.rank ≤ k) :
    (∀ i : ℕ, sv A (k+i) ≤ sv (A-B) i) ∧
    (∑ i : Fin n, sv A (k+i.val) ^ 2) ≤ ∑ r : Fin m, ∑ j : Fin n, (A r j - B r j)^2 := by
  refine ⟨shift A B hB, ?_⟩
  rw [Finset.sum_comm (f := fun r j => (A r j - B r j)^2)]
  simp_rw [← Matrix.sub_apply]
  rw [← squares]
  apply Finset.sum_le_sum
  intro i _
  refine pow_le_pow_left₀ ?_ (shift A B hB i.val) _
  unfold sv
  split
  · exact (decomp A).nn _
  · exact le_rfl

end Arche.Lessons.Astra.ClaimsDevLinSvdCompressFiftyTerms1.Residual

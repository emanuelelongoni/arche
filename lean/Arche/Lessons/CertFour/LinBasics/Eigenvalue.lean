import Mathlib

namespace Arche.Lessons.CertFour.LinBasics.Eigenvalue

open Matrix Polynomial Module

/-- grp.linear.eigenvalue-over-algebraically-closed-field.proof-root-of-the-characteristic-polynomial.

If every polynomial over `K` of degree at least 1 has a root in `K`, then every operator on a
nonzero finite-dimensional space over `K` has an eigenvalue in `K`. -/
theorem eigenvalue {K V : Type*} [Field K] (closed : ∀ p : K[X], 1 ≤ p.natDegree → ∃ x, p.eval x = 0)
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Nontrivial V] (T : V →ₗ[K] V) :
    ∃ (c : K) (v : V), v ≠ 0 ∧ T v = c • v := by
  -- a basis, and the matrix of `T`
  let b := finBasis K V
  let A := LinearMap.toMatrix b b T
  have pos : 1 ≤ finrank K V := finrank_pos
  -- `det (tI - A)` has degree `d ≥ 1`, so it has a root
  have degree : A.charpoly.natDegree = finrank K V := by
    rw [charpoly_natDegree_eq_dim, Fintype.card_fin]
  obtain ⟨c, hc⟩ := closed A.charpoly (degree.symm ▸ pos)
  have singular : (scalar _ c - A).det = 0 := by rw [← eval_charpoly, hc]
  -- a nonzero vector in the kernel of `cI - A`
  obtain ⟨x, hx, ker⟩ := exists_mulVec_eq_zero_iff.mpr singular
  have eq : A *ᵥ x = c • x := by
    rw [sub_mulVec, sub_eq_zero, scalar_apply, ← smul_one_eq_diagonal, smul_mulVec, one_mulVec] at ker
    exact ker.symm
  refine ⟨c, b.equivFun.symm x, fun h => hx (b.equivFun.symm.map_eq_zero_iff.mp h), b.equivFun.injective ?_⟩
  rw [map_smul, LinearEquiv.apply_symm_apply, ← eq]
  have := LinearMap.toMatrix_mulVec_repr b b T (b.equivFun.symm x)
  rw [← b.equivFun_apply, ← b.equivFun_apply, LinearEquiv.apply_symm_apply] at this
  exact this.symm

end Arche.Lessons.CertFour.LinBasics.Eigenvalue

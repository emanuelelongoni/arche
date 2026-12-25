import Mathlib.LinearAlgebra.Matrix.Dual

set_option autoImplicit false

namespace Arche.Developments.AllLampsOn.Claim1

/-!
Certificate for the claim `m1` of `dev.lin.dual.transpose.all-lamps-on`, stated in the section
"First the map, then the measurement".

Mathlib writes `T.dualMap` for the dual map `T^*`, and `b.dualBasis` for the dual basis of `b`.
-/

open Matrix

/-- The claim `m1`: if `T b_j = ∑ i, a_ij c_i` for all `j`, then the matrix of the dual map in the
dual bases is the transpose of `A`. The first two parts say that `T.dualMap` and `dualBasis` are the
objects of the page. -/
theorem certificate {K V Y ι κ : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup Y] [Module K Y] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (b : Module.Basis ι K V) (c : Module.Basis κ K Y) (T : V →ₗ[K] Y) (A : Matrix κ ι K)
    (hA : ∀ j, T (b j) = ∑ i, A i j • c i) :
    -- the dual map sends `g` to `g ∘ T`
    (∀ (g : Module.Dual K Y) (v : V), T.dualMap g v = g (T v)) ∧
    -- the dual bases have the value 1 at their own vector and 0 at the others
    (∀ j k, b.dualBasis j (b k) = if j = k then 1 else 0) ∧
    (∀ i k, c.dualBasis i (c k) = if i = k then 1 else 0) ∧
    -- the coefficient of `T^*(c_i^*)` at `b_j^*` is `a_ij`
    (∀ i, T.dualMap (c.dualBasis i) = ∑ j, A i j • b.dualBasis j) ∧
    -- the matrix of the dual map is the transpose of `A`, and `A` is the matrix of `T`
    LinearMap.toMatrix b c T = A ∧
    LinearMap.toMatrix c.dualBasis b.dualBasis T.dualMap = Aᵀ := by
  have hT : LinearMap.toMatrix b c T = A := by
    ext i j
    rw [LinearMap.toMatrix_apply, hA, c.repr_sum_self]
  have hd : LinearMap.toMatrix c.dualBasis b.dualBasis T.dualMap = Aᵀ := by
    rw [← hT]
    exact LinearMap.toMatrix_transpose T
  refine ⟨fun _ _ => rfl, fun j k => ?_, fun i k => ?_, fun i => ?_, hT, hd⟩
  · simp [Finsupp.single_apply]
  · simp [Finsupp.single_apply]
  · rw [← b.dualBasis.sum_repr (T.dualMap (c.dualBasis i))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← LinearMap.toMatrix_apply c.dualBasis b.dualBasis T.dualMap j i, hd, transpose_apply]

end Arche.Developments.AllLampsOn.Claim1

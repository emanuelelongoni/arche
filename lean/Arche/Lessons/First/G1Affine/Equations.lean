import Arche.Lessons.First.G1Affine.Meet
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin

set_option autoImplicit false

namespace Arche.Lessons.First.G1Affine.Equations

/-!
Flats of `K^n` are the solutions of linear equations (`geo.affine.equations.proof`).

`K^n` is `Fin n → K`, an affine space over itself: `v +ᵥ p` is `v + p`. The definition of a flat is
the one of the file `Meet`. The rank of a matrix `A` is Mathlib's `A.rank`; it is the dimension of
the image of `x ↦ Ax` by `Matrix.finrank_range_mulVecLin`.
-/

open Module Meet Matrix

variable {K : Type*} [Field K]

/-- The set of the solutions `x ∈ K^n` of the system `Ax = b` of `m` equations. -/
def solutions {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K) : Set (Fin n → K) :=
  {x | A *ᵥ x = b}

/-- The subspace `{v : Av = 0}` of `K^n`. -/
def nullSpace {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) : Submodule K (Fin n → K) :=
  LinearMap.ker A.mulVecLin

theorem mem_nullSpace {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) (v : Fin n → K) :
    v ∈ nullSpace A ↔ A *ᵥ v = 0 := by
  rw [nullSpace, LinearMap.mem_ker, mulVecLin_apply]

/-- Step 1: from a solution `p`, the solutions are the points `p + v` with `Av = 0`, because `x` is
a solution if and only if `A(x - p) = 0`. -/
theorem solutions_eq_flat {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K)
    {p : Fin n → K} (hp : p ∈ solutions A b) : solutions A b = flat p (nullSpace A) := by
  ext x
  have hp' : A *ᵥ p = b := hp
  rw [mem_flat, mem_nullSpace, vsub_eq_sub, mulVec_sub, hp', sub_eq_zero]
  rfl

/-- Step 1, the dimension: rank and nullity for `v ↦ Av`. -/
theorem finrank_nullSpace {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) :
    A.rank + finrank K (nullSpace A) = n := by
  have h := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rwa [finrank_fin_fun, finrank_range_mulVecLin] at h

/-- Step 2: a flat `p + W` of `K^n` is the set of solutions of `n - dim W` equations. Their left
sides are the additional coordinates in a basis of `K^n` that extends a basis of `W`. -/
theorem enough_equations {n : ℕ} (p : Fin n → K) (W : Submodule K (Fin n → K)) :
    ∃ (A : Matrix (Fin (n - finrank K W)) (Fin n) K) (b : Fin (n - finrank K W) → K),
      flat p W = solutions A b := by
  -- a basis `w` of `W`, extended to a basis `B` of `K^n`
  let w := finBasis K W
  have hw : LinearIndependent K (fun i => (w i : Fin n → K)) :=
    w.linearIndependent.map' W.subtype W.ker_subtype
  let B := Basis.sumExtend hw
  have hB : ∀ i, B (Sum.inl i) = w i := fun i => by
    simp only [B, Basis.sumExtend, Basis.reindex_apply, Basis.extend_apply_self]
    rfl
  have hfin : Finite (Fin (finrank K W) ⊕ Basis.sumExtendIndex hw) := Module.Finite.finite_basis B
  have hfin' : Finite (Basis.sumExtendIndex hw) := Finite.of_injective _ (Sum.inr_injective
    (α := Fin (finrank K W)))
  have := Fintype.ofFinite (Basis.sumExtendIndex hw)
  have hcard : Fintype.card (Basis.sumExtendIndex hw) = n - finrank K W := by
    have h := finrank_eq_card_basis B
    rw [finrank_fin_fun, Fintype.card_sum, Fintype.card_fin] at h
    omega
  let e : Fin (n - finrank K W) ≃ Basis.sumExtendIndex hw :=
    (Fintype.equivFinOfCardEq hcard).symm
  -- the additional coordinates `φ_j`, linear maps `K^n → K`
  let φ : Fin (n - finrank K W) → ((Fin n → K) →ₗ[K] K) := fun j => B.coord (Sum.inr (e j))
  -- a vector lies in `W` if and only if all `φ_j` vanish on it
  have hφ : ∀ v, v ∈ W ↔ ∀ j, φ j v = 0 := by
    intro v
    constructor
    · intro hv j
      have hsum : v = ∑ i, w.repr ⟨v, hv⟩ i • B (Sum.inl i) := by
        have h := congrArg W.subtype (w.sum_repr ⟨v, hv⟩)
        simp only [map_sum, map_smul, Submodule.subtype_apply] at h
        simp only [hB]
        exact h.symm
      rw [hsum, map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      simp [φ, Basis.coord_apply]
    · intro hv
      rw [← B.sum_repr v, Fintype.sum_sum_type]
      refine W.add_mem (W.sum_mem fun i _ => ?_) (W.sum_mem fun i _ => ?_)
      · rw [hB]
        exact W.smul_mem _ (w i).2
      · have h : B.repr v (Sum.inr i) = 0 := by
          simpa [φ, Basis.coord_apply] using hv (e.symm i)
        rw [h, zero_smul]
        exact W.zero_mem
  -- the coefficients `a_{ji} = φ_j(e_i)`
  let A : Matrix (Fin (n - finrank K W)) (Fin n) K := Matrix.of fun j i => φ j (Pi.single i 1)
  have hA : ∀ x j, (A *ᵥ x) j = φ j x := by
    intro x j
    conv_rhs => rw [pi_eq_sum_univ' x, map_sum]
    simp only [mulVec, dotProduct, A, Matrix.of_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  refine ⟨A, fun j => φ j p, ?_⟩
  ext x
  rw [mem_flat, hφ, vsub_eq_sub]
  simp only [map_sub, sub_eq_zero]
  exact ⟨fun h => funext fun j => (hA x j).trans (h j), fun h j => (hA x j).symm.trans (congrFun h j)⟩

/-- Step 3: a flat of dimension `d` that is the set of solutions of `m` equations has
`m ≥ n - d`. -/
theorem no_fewer {n m : ℕ} (p : Fin n → K) (W : Submodule K (Fin n → K))
    (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K) (h : flat p W = solutions A b) :
    n - finrank K W ≤ m := by
  have hp : p ∈ solutions A b := h ▸ self_mem_flat p W
  -- by Step 1 the rank of the matrix is `n - d`
  have hW : W = nullSpace A := direction_unique (h.trans (solutions_eq_flat A b hp))
  have hr := finrank_nullSpace A
  -- the image is a subspace of `K^m`
  have hm : A.rank ≤ m := by
    have := Submodule.finrank_le (LinearMap.range A.mulVecLin)
    rwa [finrank_fin_fun, finrank_range_mulVecLin] at this
  rw [hW]
  omega

/-- `geo.affine.equations.proof`: both parts. In (a) the dimension is `n` minus the rank, written
as a sum. In (b) the flat is `p + W` with `d = dim W`. -/
theorem equations (K : Type*) [Field K] (n : ℕ) :
    -- (a)
    (∀ (m : ℕ) (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K), (∃ p, A *ᵥ p = b) →
      ∃ (p : Fin n → K) (W : Submodule K (Fin n → K)),
        {x | A *ᵥ x = b} = flat p W ∧ (∀ v, v ∈ W ↔ A *ᵥ v = 0) ∧ finrank K W + A.rank = n) ∧
    -- (b)
    (∀ (p : Fin n → K) (W : Submodule K (Fin n → K)),
      (∃ (A : Matrix (Fin (n - finrank K W)) (Fin n) K) (b : Fin (n - finrank K W) → K),
        flat p W = {x | A *ᵥ x = b}) ∧
      ∀ m < n - finrank K W, ¬ ∃ (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K),
        flat p W = {x | A *ᵥ x = b}) := by
  refine ⟨fun m A b ⟨p, hp⟩ => ⟨p, nullSpace A, solutions_eq_flat A b hp, mem_nullSpace A, ?_⟩,
    fun p W => ⟨enough_equations p W, ?_⟩⟩
  · rw [add_comm, finrank_nullSpace]
  · rintro m hm ⟨A, b, h⟩
    exact absurd (no_fewer p W A b h) (by omega)

end Arche.Lessons.First.G1Affine.Equations

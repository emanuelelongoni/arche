import Arche.Lessons.Next.N9Grid.Constants

/-!
# When the orders add up

Certificate for `mod.grid.highest-terms.proof`.  The entries of row `i` have degree at most `r i`, and
the matrix of the coefficients at `t ^ r i` decides whether the determinant reaches the degree `∑ i, r i`.
-/

set_option autoImplicit false

noncomputable section

namespace Arche.Lessons.Next.N9Grid.HighestTerms

open Matrix Polynomial Constants

variable {K : Type*} [Field K] {n : ℕ}

/-- The matrix `L`: at the place `(i, j)` it has the coefficient of `t ^ r i` in `A i j`. -/
def highest (A : Matrix (Fin n) (Fin n) K[X]) (r : Fin n → ℕ) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => (A i j).coeff (r i)

/-- The determinant as the sum of the products with one entry from each row. -/
theorem det_rows {R : Type*} [CommRing R] (M : Matrix (Fin n) (Fin n) R) :
    M.det = ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ i, M i (σ i) := by
  rw [← det_transpose, det_apply]
  rfl

/-- Step 1, one product: its degree is at most the sum of the bounds. -/
theorem product_degree {ι : Type*} (s : Finset ι) (f : ι → K[X]) (r : ι → ℕ)
    (h : ∀ i, (f i).natDegree ≤ r i) : (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, r i :=
  (natDegree_prod_le s f).trans (Finset.sum_le_sum fun i _ => h i)

/-- Step 1, one product: the coefficient at the sum of the bounds is the product of the coefficients. -/
theorem product_coeff {ι : Type*} (s : Finset ι) (f : ι → K[X]) (r : ι → ℕ)
    (h : ∀ i, (f i).natDegree ≤ r i) :
    (∏ i ∈ s, f i).coeff (∑ i ∈ s, r i) = ∏ i ∈ s, (f i).coeff (r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.prod_insert hi,
      coeff_mul_add_eq_of_natDegree_le (h i) (product_degree s f r h), ih]

/-- Step 1. Part (a): no term lies above `∑ i, r i`, and the coefficient there is `det L`. -/
theorem coefficient (A : Matrix (Fin n) (Fin n) K[X]) (r : Fin n → ℕ)
    (hr : ∀ i j, (A i j).natDegree ≤ r i) :
    (∀ k, ∑ i, r i < k → A.det.coeff k = 0) ∧ A.det.coeff (∑ i, r i) = (highest A r).det := by
  constructor
  · intro k hk
    rw [det_rows, finsetSum_coeff]
    refine Finset.sum_eq_zero fun σ _ => ?_
    rw [Units.smul_def, ← lcoeff_apply, map_zsmul, lcoeff_apply, coeff_eq_zero_of_natDegree_lt
      ((product_degree _ _ r fun i => hr i (σ i)).trans_lt hk), smul_zero]
  · rw [det_rows, det_rows, finsetSum_coeff]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, ← lcoeff_apply, map_zsmul, lcoeff_apply, product_coeff _ _ r fun i => hr i (σ i)]
    rfl

/-- `mod.grid.highest-terms.proof`.  Let `A` be an `n × n` matrix over `K[t]` whose entries in row `i`
have degree at most `r i`, and let `L = highest A r` be the matrix of their coefficients at `t ^ r i`.
(a) `det A` has no term of a degree above `∑ i, r i`, and its coefficient there is `det L`.
(b) Let `det A ≠ 0`, and let `F` be a `K[t]`-module in which `p y = 0` has a solution space of dimension
`deg p` for every `p ≠ 0`.  Then the solutions of `A y = 0` in `F ^ n` form a space of dimension at most
`∑ i, r i`, with equality if and only if `det L ≠ 0`. -/
theorem highest_terms (A : Matrix (Fin n) (Fin n) K[X]) (r : Fin n → ℕ)
    (hr : ∀ i j, (A i j).degree ≤ r i) :
    ((∀ k, ∑ i, r i < k → A.det.coeff k = 0) ∧ A.det.coeff (∑ i, r i) = (highest A r).det) ∧
    (A.det ≠ 0 → ∀ (F : Type*) [AddCommGroup F] [Module K F] [Module K[X] F] [IsScalarTower K K[X] F],
      (∀ p : K[X], p ≠ 0 → Module.rank K (killed K F p) = p.natDegree) →
        Module.rank K (solutions K F A) ≤ ((∑ i, r i : ℕ) : Cardinal) ∧
        (Module.rank K (solutions K F A) = ((∑ i, r i : ℕ) : Cardinal) ↔ (highest A r).det ≠ 0)) := by
  have a := coefficient A r fun i j => natDegree_le_iff_degree_le.2 (hr i j)
  refine ⟨a, fun hA F _ _ _ _ hF => ?_⟩
  -- Step 2
  have bound : A.det.natDegree ≤ ∑ i, r i := natDegree_le_iff_coeff_eq_zero.2 a.1
  rw [(constants hF).2.1 n A hA, Nat.cast_le, Nat.cast_inj, ← a.2]
  refine ⟨bound, fun h => ?_, fun h => le_antisymm bound (le_natDegree_of_ne_zero h)⟩
  rw [← h, coeff_natDegree]
  exact leadingCoeff_ne_zero.2 hA

end Arche.Lessons.Next.N9Grid.HighestTerms

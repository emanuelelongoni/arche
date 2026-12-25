import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Basic.Real.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Arche.Developments.DeckOfCards.Claim7

open Matrix Module

/-!
Certificate for the claim `m7` of `dev.lin.invariant.blocks.deck-of-cards`, the problem "Two equal
rooms". The columns with `2n` entries are the functions on `Fin n ⊕ Fin n`, and `Sum.elim v w` is
the column with `v` above and `w` below.
-/

variable {K : Type*} [Field K] {n : ℕ}

/-- The matrix `(A B; B A)`. -/
def rooms (A B : Matrix (Fin n) (Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K :=
  fromBlocks A B B A

/-- The subspace of the columns `(v, v)`. -/
def same (K : Type*) [Field K] (n : ℕ) : Submodule K (Fin n ⊕ Fin n → K) where
  carrier := {x | ∃ v : Fin n → K, x = Sum.elim v v}
  zero_mem' := ⟨0, by ext i; rcases i with i | i <;> rfl⟩
  add_mem' := by
    rintro _ _ ⟨v, rfl⟩ ⟨w, rfl⟩
    exact ⟨v + w, by ext i; rcases i with i | i <;> rfl⟩
  smul_mem' := by
    rintro c _ ⟨v, rfl⟩
    exact ⟨c • v, by ext i; rcases i with i | i <;> rfl⟩

/-- The subspace of the columns `(v, -v)`. -/
def opposite (K : Type*) [Field K] (n : ℕ) : Submodule K (Fin n ⊕ Fin n → K) where
  carrier := {x | ∃ v : Fin n → K, x = Sum.elim v (-v)}
  zero_mem' := ⟨0, by ext i; rcases i with i | i <;> simp⟩
  add_mem' := by
    rintro _ _ ⟨v, rfl⟩ ⟨w, rfl⟩
    exact ⟨v + w, by ext i; rcases i with i | i <;> simp [add_comm]⟩
  smul_mem' := by
    rintro c _ ⟨v, rfl⟩
    exact ⟨c • v, by ext i; rcases i with i | i <;> simp⟩

theorem mem_same (x : Fin n ⊕ Fin n → K) : x ∈ same K n ↔ ∃ v, x = Sum.elim v v := Iff.rfl

theorem mem_opposite (x : Fin n ⊕ Fin n → K) :
    x ∈ opposite K n ↔ ∃ v, x = Sum.elim v (-v) := Iff.rfl

/-- On the columns `(v, v)` the matrix acts like `A + B`. -/
theorem rooms_same (A B : Matrix (Fin n) (Fin n) K) (v : Fin n → K) :
    rooms A B *ᵥ Sum.elim v v = Sum.elim ((A + B) *ᵥ v) ((A + B) *ᵥ v) := by
  rw [rooms, fromBlocks_mulVec, add_mulVec]
  simp [add_comm]

/-- On the columns `(v, -v)` the matrix acts like `A - B`. -/
theorem rooms_opposite (A B : Matrix (Fin n) (Fin n) K) (v : Fin n → K) :
    rooms A B *ᵥ Sum.elim v (-v) = Sum.elim ((A - B) *ᵥ v) (-((A - B) *ᵥ v)) := by
  rw [rooms, fromBlocks_mulVec, sub_mulVec]
  simp [mulVec_neg, sub_eq_add_neg]

/-- The characteristic polynomial is the product of those of `A + B` and `A - B`. -/
theorem charpoly_rooms (A B : Matrix (Fin n) (Fin n) K) :
    (rooms A B).charpoly = (A + B).charpoly * (A - B).charpoly := by
  let P : (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)ˣ :=
    ⟨fromBlocks 1 0 1 1, fromBlocks 1 0 (-1) 1,
      by simp [fromBlocks_multiply], by simp [fromBlocks_multiply]⟩
  have h : P⁻¹.val * rooms A B * P.val = fromBlocks (A + B) B 0 (A - B) := by
    change fromBlocks 1 0 (-1) 1 * fromBlocks A B B A * fromBlocks 1 0 1 1 = _
    simp only [fromBlocks_multiply, one_mul, zero_mul, mul_one, mul_zero, add_zero, zero_add,
      neg_mul]
    congr 1 <;> abel
  rw [← charpoly_fromBlocks_zero₂₁ (A + B) B (A - B), ← h, coe_units_inv, charpoly_units_conj']

/-- The 4 by 4 matrix of the example. -/
def example4 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 2, 0, 1; 0, 3, 1, 0; 0, 1, 1, 2; 1, 0, 0, 3]

/-- The example has the form `(A B; B A)`. -/
theorem example4_eq : example4 = reindex finSumFinEquiv finSumFinEquiv
    (rooms !![1, 2; 0, 3] !![0, 1; 1, 0]) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The claim `m7`. -/
theorem certificate :
    (∀ (K : Type*) [Field K] (n : ℕ) (A B : Matrix (Fin n) (Fin n) K),
      -- the characteristic polynomial
      (rooms A B).charpoly = (A + B).charpoly * (A - B).charpoly ∧
      -- the two kept subspaces
      (∀ x ∈ same K n, rooms A B *ᵥ x ∈ same K n) ∧
      (∀ x ∈ opposite K n, rooms A B *ᵥ x ∈ opposite K n)) ∧
    (∀ (K : Type*) [Field K] (n : ℕ),
      ((2 : K) ≠ 0 → IsCompl (same K n) (opposite K n)) ∧
      ((2 : K) = 0 → same K n = opposite K n)) ∧
    -- the example
    (∀ μ : ℝ, End.HasEigenvalue (mulVecLin example4) μ ↔ μ = 0 ∨ μ = 2 ∨ μ = 4) := by
  refine ⟨fun K _ n A B => ⟨charpoly_rooms A B, ?_, ?_⟩, fun K _ n => ⟨fun h2 => ⟨?_, ?_⟩,
    fun h2 => ?_⟩, fun μ => ?_⟩
  · rintro _ ⟨v, rfl⟩
    exact ⟨_, rooms_same A B v⟩
  · rintro _ ⟨v, rfl⟩
    exact ⟨_, rooms_opposite A B v⟩
  · rw [Submodule.disjoint_def]
    rintro _ ⟨v, rfl⟩ ⟨w, hw⟩
    have hv : v = 0 := by
      funext i
      have h1 : v i = w i := congrFun hw (Sum.inl i)
      have h3 : v i = -w i := congrFun hw (Sum.inr i)
      exact (mul_eq_zero.1 (by linear_combination h1 + h3 : 2 * v i = 0)).resolve_left h2
    subst hv
    ext i
    rcases i with i | i <;> rfl
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    refine Submodule.mem_sup.2
      ⟨_, ⟨fun i => (x (Sum.inl i) + x (Sum.inr i)) / 2, rfl⟩,
        _, ⟨fun i => (x (Sum.inl i) - x (Sum.inr i)) / 2, rfl⟩, ?_⟩
    ext i
    rcases i with i | i <;> simp <;> field_simp <;> ring
  · have hneg : ∀ v : Fin n → K, -v = v := fun v => by
      funext i
      change -v i = v i
      linear_combination -v i * h2
    ext x
    rw [mem_same, mem_opposite]
    simp only [hneg]
  · have hev : example4.charpoly.eval μ = μ * (μ - 4) * (μ - 2) ^ 2 := by
      rw [example4_eq, charpoly_reindex, charpoly_rooms, Polynomial.eval_mul, eval_charpoly,
        eval_charpoly, det_fin_two, det_fin_two]
      simp
      ring
    rw [End.hasEigenvalue_iff_isRoot_charpoly, charpoly_mulVecLin, Polynomial.IsRoot.def, hev,
      mul_eq_zero, mul_eq_zero, pow_eq_zero_iff two_ne_zero, sub_eq_zero, sub_eq_zero]
    tauto

end Arche.Developments.DeckOfCards.Claim7

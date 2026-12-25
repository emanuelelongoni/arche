import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Arche.Developments.SixteenMatrices.Claim3

open Matrix

/-!
Certificate for the claim `m3` of `dev.lin.rank.normal.sixteen-matrices`: the section "The same with
a table of numbers". Rows and columns are numbered from 0, so the first column is column 0 and the
last `n - r` columns are the columns `j` with `r ≤ j`.
-/

/-- Subtract `t` times column `j` from column `k`. -/
def subCol {m n : ℕ} (t : ℚ) (j k : Fin n) (A : Matrix (Fin m) (Fin n) ℚ) :
    Matrix (Fin m) (Fin n) ℚ := fun i l => if l = k then A i l - t * A i j else A i l

/-- Exchange the columns `j` and `k`. -/
def swapCols {m n : ℕ} (j k : Fin n) (A : Matrix (Fin m) (Fin n) ℚ) :
    Matrix (Fin m) (Fin n) ℚ := fun i l => A i (Equiv.swap j k l)

/-- The `m` by `n` matrix with the entry 1 at the first `r` places of the diagonal and 0
elsewhere. -/
def J (K : Type*) [Field K] (m n r : ℕ) : Matrix (Fin m) (Fin n) K :=
  fun i j => if i.val = j.val ∧ i.val < r then 1 else 0

/-- If `r ≤ m`, then `J_r x = 0` exactly if the first `r` entries of `x` are 0. -/
theorem J_mulVec_eq_zero {K : Type*} [Field K] {m n r : ℕ} (hr : r ≤ m) (x : Fin n → K) :
    J K m n r *ᵥ x = 0 ↔ ∀ j : Fin n, j.val < r → x j = 0 := by
  constructor
  · intro h j hj
    have h1 := congrFun h ⟨j.val, by omega⟩
    rw [mulVec, dotProduct, Finset.sum_eq_single j] at h1
    · simpa [J, hj] using h1
    · intro k _ hk
      have : ¬ (j.val = k.val) := fun e => hk (Fin.ext e.symm)
      simp [J, this]
    · simp
  · intro h
    funext i
    change ∑ j, J K m n r i j * x j = 0
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hc : i.val = j.val ∧ i.val < r
    · simp [h j (by omega)]
    · simp [J, hc]

/-- The claim `m3`. -/
theorem certificate :
    -- the four column operations of the example, one after the other
    (subCol 2 0 1 !![1, 2, 0, 5; 0, 0, 1, 3] = !![1, 0, 0, 5; 0, 0, 1, 3] ∧
      subCol 5 0 3 !![1, 0, 0, 5; 0, 0, 1, 3] = !![1, 0, 0, 0; 0, 0, 1, 3] ∧
      subCol 3 2 3 !![1, 0, 0, 0; 0, 0, 1, 3] = !![1, 0, 0, 0; 0, 0, 1, 0] ∧
      swapCols 1 2 !![1, 0, 0, 0; 0, 0, 1, 0] = !![1, 0, 0, 0; 0, 1, 0, 0]) ∧
    -- the last `n - r` columns of `Q` are independent and span the kernel of `A`
    ∀ (K : Type*) [Field K] (m n r : ℕ) (A : Matrix (Fin m) (Fin n) K)
      (P : Matrix (Fin m) (Fin m) K) (Q : Matrix (Fin n) (Fin n) K),
      A.rank = r → IsUnit P → IsUnit Q → P * A * Q = J K m n r →
      LinearIndependent K (fun j : {j : Fin n // r ≤ j.val} => fun i => Q i j) ∧
        Submodule.span K (Set.range fun j : {j : Fin n // r ≤ j.val} => fun i => Q i j) =
          LinearMap.ker A.mulVecLin := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [subCol]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [subCol]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [subCol]
  · decide
  intro K _ m n r A P Q hrank hP hQ h
  have hrm : r ≤ m := by simpa [hrank] using A.rank_le_card_height
  -- `A (Q x) = 0` exactly if `J_r x = 0`
  have key : ∀ x : Fin n → K, A *ᵥ (Q *ᵥ x) = 0 ↔ ∀ j : Fin n, j.val < r → x j = 0 := by
    intro x
    rw [← J_mulVec_eq_zero hrm, ← h, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
    constructor
    · intro e; rw [e, mulVec_zero]
    · intro e
      exact mulVec_injective_of_isUnit hP (by rw [e, mulVec_zero])
  have hli : LinearIndependent K (fun j : Fin n => fun i => Q i j) :=
    linearIndependent_cols_of_isUnit hQ
  refine ⟨hli.comp _ Subtype.val_injective, le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    change A *ᵥ (fun i => Q i j) = 0
    have e : (fun i => Q i j) = Q *ᵥ Pi.single j.1 1 := by
      funext i; simp
    rw [e, key]
    intro k hk
    have : k ≠ j.1 := fun e => by have := j.2; rw [← e] at this; omega
    simp [this]
  · intro v hv
    change A *ᵥ v = 0 at hv
    obtain ⟨x, rfl⟩ : ∃ x, Q *ᵥ x = v :=
      ⟨Q⁻¹ *ᵥ v, by rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det Q).1 hQ),
        one_mulVec]⟩
    rw [key] at hv
    have e : Q *ᵥ x = ∑ j, x j • fun i => Q i j := by
      funext i
      simp [mulVec, dotProduct, mul_comm]
    rw [e]
    refine Submodule.sum_mem _ fun j _ => ?_
    by_cases hj : j.val < r
    · rw [hv j hj, zero_smul]; exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, not_lt.1 hj⟩, rfl⟩)

end Arche.Developments.SixteenMatrices.Claim3

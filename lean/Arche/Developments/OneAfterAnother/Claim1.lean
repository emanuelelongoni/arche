import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Hadamard
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Arche.Developments.OneAfterAnother.Claim1

/-!
Certificate for the claim `m1` of `dev.cat.products.arrows.one-after-another`, stated in the pause on
multiplying entry by entry. A table with `n` rows and `m` columns is a `Matrix (Fin n) (Fin m) ℝ`.
-/

/-- Multiplication entry by entry. -/
def entrywise {n m : ℕ} (A B : Matrix (Fin n) (Fin m) ℝ) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i j => A i j * B i j

/-- The table with all entries `1`. -/
def ones (n m : ℕ) : Matrix (Fin n) (Fin m) ℝ := Matrix.of fun _ _ => 1

/-- `E` changes nothing, on either side, when tables are multiplied entry by entry. -/
def ChangesNothing {n m : ℕ} (E : Matrix (Fin n) (Fin m) ℝ) : Prop :=
  ∀ A, entrywise E A = A ∧ entrywise A E = A

/-- Claim `m1`. For tables of any one shape the brackets do not matter in entrywise multiplication, and
the table with all entries `1` changes nothing; no other table does this. For two rows and two columns
the operation is not the matrix product, and the identity table `I₂` is not its identity. In the opening
the entry at the top left is `6` with the one and `7` with the other multiplication. -/
theorem certificate :
    (∀ n m : ℕ,
      (∀ A B C : Matrix (Fin n) (Fin m) ℝ,
        entrywise A (entrywise B C) = entrywise (entrywise A B) C) ∧
      ChangesNothing (ones n m) ∧
      ∀ E : Matrix (Fin n) (Fin m) ℝ, ChangesNothing E → E = ones n m) ∧
    (∃ A B : Matrix (Fin 2) (Fin 2) ℝ, entrywise A B ≠ A * B) ∧
    (ones 2 2 ≠ 1 ∧ ¬ ChangesNothing (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
    (entrywise !![3, 1; 2, 4] !![2, 1; 1, 3] 0 0 = 6 ∧
      (!![3, 1; 2, 4] * !![2, 1; 1, 3] : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 7) := by
  have one : ∀ n m : ℕ, ChangesNothing (ones n m) := fun n m A => by
    constructor <;> ext i j <;> simp [entrywise, ones]
  have only : ∀ (n m : ℕ) (E : Matrix (Fin n) (Fin m) ℝ), ChangesNothing E → E = ones n m :=
    fun n m E h => (one n m E).2.symm.trans (h (ones n m)).1
  have ne : ones 2 2 ≠ 1 := fun h => by
    have := congrFun (congrFun h 0) 1
    simp [ones] at this
  have six : entrywise !![3, 1; 2, 4] !![2, 1; 1, 3] 0 0 = 6 := by norm_num [entrywise]
  have seven : (!![3, 1; 2, 4] * !![2, 1; 1, 3] : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 7 := by
    norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨fun n m => ⟨fun A B C => ?_, one n m, only n m⟩, ⟨!![3, 1; 2, 4], !![2, 1; 1, 3], fun h => ?_⟩,
   
    ⟨ne, fun h => ne (only 2 2 1 h).symm⟩, six, seven⟩
  · ext i j
    exact (mul_assoc _ _ _).symm
  · have := congrFun (congrFun h 0) 0
    rw [six, seven] at this
    norm_num at this

end Arche.Developments.OneAfterAnother.Claim1

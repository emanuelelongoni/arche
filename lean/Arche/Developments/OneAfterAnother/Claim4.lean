import Arche.Lessons.Category.Thin
import Mathlib.Data.PNat.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Mul

set_option autoImplicit false

namespace Arche.Developments.OneAfterAnother.Claim4

open Arche.Lessons.Category.Thin

/-!
Certificate for the claim `m4` of `dev.cat.products.arrows.one-after-another`, stated in the answer to
"Tables of chances". An arrow from `m` to `n` is a table with `n` rows and `m` columns. `CatOn Hom` is
the data and laws of a category whose arrows are given by `Hom`; `K.comp f g` is first `f`, then `g`.
-/

/-- No entry is negative, and the numbers in each column add up to `1`. -/
def IsChance {n m : ℕ} (T : Matrix (Fin n) (Fin m) ℝ) : Prop :=
  (∀ i j, 0 ≤ T i j) ∧ ∀ j, ∑ i, T i j = 1

theorem one (n : ℕ) : IsChance (1 : Matrix (Fin n) (Fin n) ℝ) := by
  refine ⟨fun i j => ?_, fun j => ?_⟩
  · rw [Matrix.one_apply]
    split_ifs
    · exact zero_le_one
    · exact le_rfl
  · simp [Matrix.one_apply]

theorem mul {m n p : ℕ} {B : Matrix (Fin p) (Fin n) ℝ} {A : Matrix (Fin n) (Fin m) ℝ}
    (hB : IsChance B) (hA : IsChance A) : IsChance (B * A) := by
  refine ⟨fun i j => ?_, fun j => ?_⟩
  · rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hB.1 i k) (hA.1 k j)
  · calc ∑ i, (B * A) i j = ∑ i, ∑ k, B i k * A k j := by simp only [Matrix.mul_apply]
      _ = ∑ k, ∑ i, B i k * A k j := Finset.sum_comm
      _ = ∑ k, A k j := Finset.sum_congr rfl fun k _ => by rw [← Finset.sum_mul, hB.2, one_mul]
      _ = 1 := hA.2 j

/-- Claim `m4`. The identity tables are tables of chances, and so are the products of two of them. The
numbers `1, 2, 3, …` with the tables of chances as arrows form a category under the matrix product. There
is exactly one table of chances with `m` columns and one row, and all its entries are `1`. The first two
parts and the last hold also if a size is `0`. -/
theorem certificate :
    (∀ n : ℕ, IsChance (1 : Matrix (Fin n) (Fin n) ℝ)) ∧
    (∀ (m n p : ℕ) (A : Matrix (Fin n) (Fin m) ℝ) (B : Matrix (Fin p) (Fin n) ℝ),
      IsChance A → IsChance B → IsChance (B * A)) ∧
    (∃ K : CatOn (fun m n : ℕ+ => {T : Matrix (Fin n) (Fin m) ℝ // IsChance T}),
      (∀ n, (K.id n).1 = 1) ∧
      ∀ (m n p : ℕ+) (A : {T : Matrix (Fin n) (Fin m) ℝ // IsChance T})
        (B : {T : Matrix (Fin p) (Fin n) ℝ // IsChance T}), (K.comp A B).1 = B.1 * A.1) ∧
    (∀ m : ℕ, (∃! T : Matrix (Fin 1) (Fin m) ℝ, IsChance T) ∧
      ∀ T : Matrix (Fin 1) (Fin m) ℝ, IsChance T → ∀ i j, T i j = 1) := by
  have all : ∀ (m : ℕ) (T : Matrix (Fin 1) (Fin m) ℝ), IsChance T → ∀ i j, T i j = 1 := by
    intro m T h i j
    have := h.2 j
    rwa [Fintype.sum_unique, Subsingleton.elim default i] at this
  refine ⟨one, fun m n p A B hA hB => mul hB hA,
    ⟨{ id := fun n => ⟨1, one n⟩
       comp := fun A B => ⟨B.1 * A.1, mul B.2 A.2⟩
       id_comp := fun A => Subtype.ext (Matrix.mul_one A.1)
       comp_id := fun A => Subtype.ext (Matrix.one_mul A.1)
       assoc := fun A B C => Subtype.ext (Matrix.mul_assoc C.1 B.1 A.1).symm },
      fun _ => rfl, fun _ _ _ _ _ => rfl⟩,
    fun m => ⟨⟨Matrix.of fun _ _ => 1, ⟨fun _ _ => zero_le_one, fun j => ?_⟩, fun T h => ?_⟩, all m⟩⟩
  · simp
  · ext i j
    exact all m T h i j

end Arche.Developments.OneAfterAnother.Claim4

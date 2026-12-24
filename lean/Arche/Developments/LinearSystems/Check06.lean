import Arche.Developments.LinearSystems.Shared
import Arche.Lessons.LinearSystems.Counts

set_option autoImplicit false

namespace Arche.Developments.LinearSystems.Check06
open Matrix Arche.Lessons.LinearSystems Arche.Lessons.LinearSystems.Counts

/-!
Certificate for the check `dev.lin.systems.how-many-solutions.check-06`.

Let `K` be any field with 3 elements and `A` any matrix over `K` with 4 rows, 5 columns and rank 3. Of
the 81 right sides 27 have a solution and 54 have none, and each of the 27 has exactly 9 solutions.
The general count is the certificate of `lin.systems.count`. Such a field and such a matrix exist.
-/

/-- The whole check. -/
theorem certificate :
    (∀ (K : Type*) [Field K], Nat.card K = 3 →
      -- there are 81 right sides
      Nat.card (Fin 4 → K) = 81 ∧
      (∀ A : Matrix (Fin 4) (Fin 5) K, A.rank = 3 →
        Nat.card {b // ∃ v, A *ᵥ v = b} = 27 ∧
        Nat.card {b // ¬ ∃ v, A *ᵥ v = b} = 54 ∧
        ∀ b, (∃ v, A *ᵥ v = b) → Nat.card {v // A *ᵥ v = b} = 9) ∧
      -- there is such a matrix
      (∃ A : Matrix (Fin 4) (Fin 5) K, A.rank = 3) ∧
      -- together these are all columns
      27 * 9 = Nat.card (Fin 5 → K)) ∧
    -- there is such a field
    Nat.card (ZMod 3) = 3 ∧ ∃ A : Matrix (Fin 4) (Fin 5) (ZMod 3), A.rank = 3 := by
  refine ⟨fun K _ hK => ?_, Nat.card_zmod 3, ⟨_, Shared.ones_rank 3 (by decide) (by decide)⟩⟩
  classical
  have : Finite K := Nat.finite_of_card_ne_zero (by rw [hK]; decide)
  have := Fintype.ofFinite K
  have q : Fintype.card K = 3 := by rw [← Nat.card_eq_fintype_card, hK]
  have all (k : ℕ) : Nat.card (Fin k → K) = 3 ^ k := by
    rw [Nat.card_fun, hK, Nat.card_fin]
  refine ⟨all 4, fun A h => ?_, ⟨_, Shared.ones_rank 3 (by decide) (by decide)⟩, (all 5).symm⟩
  have rank : Rank.r A = 3 := (Shared.rank_eq A).trans h
  obtain ⟨image, fibre, _⟩ := counts A
  rw [rank, q] at image fibre
  have some : Nat.card {b // ∃ v, A *ᵥ v = b} = 27 := image
  have split := Nat.card_congr (Equiv.sumCompl fun b : Fin 4 → K => ∃ v, A *ᵥ v = b)
  rw [Nat.card_sum, some, all 4] at split
  exact ⟨some, by omega, fun b hb => fibre b hb⟩

end Arche.Developments.LinearSystems.Check06

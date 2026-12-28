import Arche.Lessons.LinearSystems.Rank

set_option autoImplicit false

open Matrix
open Arche.Pivots (Reduced)
open Arche.Lessons.LinearSystems

namespace Arche.Developments.NoSolution.Claim3

/-!
Certificate for the claim `m3` of `dev.lin.systems.obstruction.no-solution`, stated in the section
"First proof".

`A *ᵥ v` is `Av`, `P i` is row `i` of `P`, `y ⬝ᵥ b` is `yb`, and `A.rank` is the dimension of the image
of `A`. `Reduced R` says that every row of `R` is zero or has a leading `1` that is alone in its column
and lies to the right of those of the rows above, so that zero rows stand at the bottom.
-/

/-- The claim `m3`. The number of zero rows of `R = PA` is `m - r`, where `r ≤ m`, and the rows of `P`
beside them are the only tests that `b` has to pass. Such a `P` exists for every `A`. -/
theorem certificate {K : Type*} [Field K] {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) :
    (∃ P : (Matrix (Fin m) (Fin m) K)ˣ, Reduced (P.val * A)) ∧
    ∀ P : (Matrix (Fin m) (Fin m) K)ˣ, Reduced (P.val * A) →
      (A.rank ≤ m ∧ Nat.card {i // ∀ j, (P.val * A) i j = 0} = m - A.rank) ∧
      ∀ b : Fin m → K, (∃ v, A *ᵥ v = b) ↔
        ∀ i, (∀ j, (P.val * A) i j = 0) → P.val i ⬝ᵥ b = 0 := by
  classical
  refine ⟨Rank.eliminate A, fun P h => ⟨⟨A.rank_le_height, ?_⟩, fun b => ?_⟩⟩
  · have e : (Reduction.rows (P.val * A)).card = A.rank :=
      (Rank.rankSteps A P h).1.trans (finrank_range_mulVecLin A)
    have c : (Reduction.rows (P.val * A))ᶜ.card = m - A.rank := by
      rw [Finset.card_compl, Fintype.card_fin, e]
    rw [← c, Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext i
    simp [Reduction.rows]
  · have e : (∃ v, A *ᵥ v = b) ↔ ∃ v, (P.val * A) *ᵥ v = P.val *ᵥ b :=
      exists_congr fun v => Reduction.same A P v b
    rw [e, (Reduction.readOff _ h _).1]
    simp [Reduction.compatible, Reduction.rows, mulVec]

end Arche.Developments.NoSolution.Claim3

import Mathlib

namespace Arche.Lessons.Cosets.Statements.IndexTwoContainsSquares

open Subgroup MulOpposite
open scoped Pointwise

variable {G : Type*} [Group G]

private theorem oddOrderIsOwnSquare {g : G} (odd : Odd (orderOf g)) :
    ∃ k : ℕ, (g ^ k) ^ 2 = g := by
  obtain ⟨m, hm⟩ := odd
  refine ⟨m + 1, ?_⟩
  rw [← pow_mul, show (m + 1) * 2 = orderOf g + 1 by omega, pow_succ, pow_orderOf_eq_one, one_mul]

/-- Source: grp.cosets.index-two-contains-squares. -/
theorem indexTwoContainsSquares (H : Subgroup G) (idx : H.index = 2) :
    (∀ g : G, g ^ 2 ∈ H) ∧ (∀ g : G, Odd (orderOf g) → g ∈ H) ∧
    (∀ a b : G, a * b * a⁻¹ * b⁻¹ ∈ H) ∧
    (∀ g : G, g ∉ H → IsOfFinOrder g → Even (orderOf g)) ∧
    closure (Set.range fun g : G => g ^ 2) ≤ H := by
  have squares := H.sq_mem_of_index_two idx
  have odd (g : G) (ho : Odd (orderOf g)) : g ∈ H := by
    obtain ⟨k, eq⟩ := oddOrderIsOwnSquare ho
    exact eq ▸ squares (g ^ k)
  refine ⟨squares, odd, fun a b => ?_, fun g hg _ => ?_, ?_⟩
  · have eq : a ^ 2 * (a⁻¹ * b)^2 * (b⁻¹)^2 = a * b * a⁻¹ * b⁻¹ := by
      simp only [pow_two]
      group
    exact eq ▸ H.mul_mem (H.mul_mem (squares a) (squares (a⁻¹ * b))) (squares b⁻¹)
  · exact Nat.not_odd_iff_even.mp fun h => hg (odd g h)
  · apply (Subgroup.closure_le H).mpr
    rintro _ ⟨g, rfl⟩
    exact squares g

end Arche.Lessons.Cosets.Statements.IndexTwoContainsSquares

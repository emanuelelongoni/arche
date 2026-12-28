import Mathlib

namespace Arche.Lessons.Astra.SeriesSeriesAndRefinements1.Example

open Subgroup

def N : Subgroup (Multiplicative (ZMod 4)) := zpowers (Multiplicative.ofAdd 2)

def U : ℕ → Subgroup (Multiplicative (ZMod 4))
  | 0 => ⊤
  | 1 => N
  | 2 => N
  | _ + 3 => ⊥

theorem exampleChain :
    U 0 = ⊤ ∧ U 1 = N ∧ U 2 = N ∧ (∀ i, 3 ≤ i → U i = ⊥) ∧
    (∀ i, U (i+1) ≤ U i) ∧ (∀ i, ((U (i+1)).subgroupOf (U i)).Normal) ∧
    Nat.card N = 2 := by
  refine ⟨rfl, rfl, rfl, ?_, ?_, fun _ => inferInstance, ?_⟩
  · rintro (_|_|_|i) hi <;> first | rfl | omega
  · rintro (_|_|_|i)
    · exact le_top
    · exact le_rfl
    · exact bot_le
    · exact le_rfl
  · rw [N, Nat.card_zpowers]
    exact orderOf_eq_prime (by decide) (by decide)

end Arche.Lessons.Astra.SeriesSeriesAndRefinements1.Example

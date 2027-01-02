import Mathlib
import Arche.Lessons.Astra.ClaimsDevLinDimensionChainsTheTrail1.Dyadic

namespace Arche.Lessons.Astra.ClaimsDevLinDimensionChainsTheTrail3.Doubling
open Arche.Lessons.Astra.ClaimsDevLinDimensionChainsTheTrail1.Dyadic

theorem twice (K : Type*) [Field K] (V : Type*) [AddCommGroup V] [Module K V] :
    (∀ x : V, x + x = 0) ∨ Function.Bijective (fun x : V => x+x) := by
  by_cases h : (2 : K) = 0
  · exact Or.inl fun x => by rw [← two_smul K x, h, zero_smul]
  · right
    simpa only [two_smul K] using (isUnit_iff_ne_zero.mpr h).smul_bijective (α := K) (β := V)

theorem excluded (K : Type*) [Field K] :
    (∀ n : ℕ, 1 ≤ n → IsEmpty (Module K (Fin n → ℤ))) ∧
    (∀ q : ℚ, (q : C) ∈ D ↔ ∃ n : ℕ, q.den = 2 ^ n) ∧
    hand 1 + hand 1 = 0 ∧ hand 2 + hand 2 ≠ 0 ∧ IsEmpty (Module K D) := by
  have zero : hand 0 = 0 := by
    simpa [hand_order] using addOrderOf_nsmul_eq_zero (hand 0)
  have one : hand 1 ≠ 0 := by
    intro e
    have h := hand_order 1
    simp [e] at h
  have h1 : hand 1 + hand 1 = 0 := (halve 0).trans zero
  have h2 : hand 2 + hand 2 ≠ 0 := (halve 1).trans_ne one
  refine ⟨?_, denominator, h1, h2, ?_⟩
  · intro n hn
    constructor
    intro inst
    let i : Fin n := ⟨0, hn⟩
    rcases twice K (Fin n → ℤ) with h | h
    · have e := congrFun (h (fun _ => 1)) i
      norm_num at e
    · obtain ⟨x,hx⟩ := h.2 (fun _ => 1)
      have e : x i + x i = 1 := congrFun hx i
      omega
  · constructor
    intro inst
    rcases twice K D with h | h
    · exact h2 (h _)
    · exact one (h.1 (h1.trans (add_zero (0 : D)).symm))
end Arche.Lessons.Astra.ClaimsDevLinDimensionChainsTheTrail3.Doubling

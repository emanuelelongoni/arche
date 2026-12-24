import Mathlib
import Arche.Lessons.Cosets.QuotientByCentre

namespace Arche.Lessons.Cosets.Statements.CentralQuotientNotPrime

open Arche.Lessons.Cosets.QuotientByCentre (centreIndexNotPrimeByCyclicQuotient noncommutativeCentreIndexAtLeastFourWhenFinite centreIndexFourGivesKleinFour primeProductCentreTrivialByDivisorCases)

open Subgroup

variable {G : Type*} [Group G]

theorem cyclicQuotientByCentreByPowerProducts (cyclic : IsCyclic (G ⧸ center G)) :
    (∀ x y : G, x * y = y * x) ∧ center G = ⊤ ∧ Subsingleton (G ⧸ center G) := by
  let := cyclic
  have comm := (isMulCommutative_of_isCyclic_quotient_center_self G).is_comm.comm
  have whole : center G = ⊤ :=
    top_unique fun _ _ => mem_center_iff.mpr fun _ => comm _ _
  refine ⟨comm, whole, ?_⟩
  rw [whole]
  exact QuotientGroup.subsingleton_quotient_top

/-- Source: grp.cosets.central-quotient-not-prime. -/
theorem centralQuotientNotPrime :
    (∀ p : ℕ, Nat.Prime p → Cardinal.mk (G ⧸ center G) ≠ p) ∧
    ((¬ ∀ a b : G, a * b = b * a) →
      Infinite (G ⧸ center G) ∨ (Finite (G ⧸ center G) ∧ 4 ≤ (center G).index)) ∧
    ((center G).index = 4 → IsKleinFour (G ⧸ center G)) ∧
    (∀ p q : ℕ, Nat.Prime p → Nat.Prime q → Finite G → Nat.card G = p * q →
      (¬ ∀ a b : G, a * b = b * a) → center G = ⊥) := by
  refine ⟨?_, ?_, centreIndexFourGivesKleinFour, ?_⟩
  · intro p prime eq
    exact centreIndexNotPrimeByCyclicQuotient (G := G) (by
      change Nat.Prime (Cardinal.toNat (Cardinal.mk (G ⧸ center G)))
      rw [eq, Cardinal.toNat_natCast]
      exact prime)
  · intro nonabelian
    rcases finite_or_infinite (G ⧸ center G) with h | h
    · let := h
      let := (center G).finiteIndex_of_finite_quotient
      exact Or.inr ⟨h, noncommutativeCentreIndexAtLeastFourWhenFinite nonabelian⟩
    · exact Or.inl h
  · intro p q hp hq finite size nonabelian
    let := finite
    exact primeProductCentreTrivialByDivisorCases hp hq size nonabelian

end Arche.Lessons.Cosets.Statements.CentralQuotientNotPrime

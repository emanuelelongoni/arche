import Mathlib
import Arche.Lessons.Cosets.QuotientByCentre

namespace Arche.Lessons.Cosets.Statements.PeriodicOutsideCentre

open Arche.Lessons.Cosets.QuotientByCentre (centreElementSplitsThroughOutsideFactors centreElementOrderDividesLCM allOrdersFiniteFromOutsideCentre exponentFromOutsideCentre)

open Subgroup

variable {G : Type*} [Group G]

/-- Source: grp.cosets.periodic-outside-centre. -/
theorem periodicOutsideCentre (proper : center G ≠ ⊤) :
    (∀ z y : G, z ∈ center G → y ∉ center G →
      (z * y ∉ center G ∧ y⁻¹ ∉ center G ∧ Commute (z * y) y⁻¹ ∧ z = (z * y) * y⁻¹) ∧
      (IsOfFinOrder (z * y) → IsOfFinOrder y →
        IsOfFinOrder z ∧ orderOf z ∣ Nat.lcm (orderOf (z * y)) (orderOf y))) ∧
    ((∀ x : G, x ∉ center G → IsOfFinOrder x) → ∀ x : G, IsOfFinOrder x) ∧
    (∀ n : ℕ, 1 ≤ n → (∀ x : G, x ∉ center G → x ^ n = 1) → ∀ x : G, x ^ n = 1) := by
  refine ⟨?_, allOrdersFiniteFromOutsideCentre proper, fun n _ => exponentFromOutsideCentre proper n⟩
  intro z y hz hy
  refine ⟨centreElementSplitsThroughOutsideFactors z y hz hy, ?_⟩
  intro a b
  have dvd := centreElementOrderDividesLCM z y hz hy
  exact ⟨orderOf_pos_iff.mp (Nat.pos_of_dvd_of_pos dvd
    (Nat.lcm_pos (orderOf_pos_iff.mpr a) (orderOf_pos_iff.mpr b))), dvd⟩

end Arche.Lessons.Cosets.Statements.PeriodicOutsideCentre

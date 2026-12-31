import Mathlib.Tactic

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsDevGeoQuotientSurfacesNetThreeArms2.Orders

/-- Apply the homogeneous order rule from three-chains (c).
The argument m counts from the free end, starting at one. -/
def armOrder (d e n m : ℚ) : ℚ := e + m * (d - 2*e) / (2*n)

theorem steps :
    (armOrder 12 1 5 1, armOrder 12 1 5 2, armOrder 12 1 5 3,
      armOrder 12 1 5 4, (12 : ℚ) / 2) = (2,3,4,5,6) := by
  norm_num [armOrder]

/-- The contact count is the sum of multiplicities in the balance law. -/
theorem missing {L : Type*} (order contacts : L → ℕ) (neighbors : L → Finset L)
    (balance : ∀ l, 2 * order l = (∑ k ∈ neighbors l, order k) + contacts l)
    (a b : L) (endLine : neighbors a = {b}) (ha : order a = 3) (hb : order b = 4) :
    contacts a = 2 := by
  have eq := balance a
  rw [endLine, Finset.sum_singleton, ha, hb] at eq
  omega

end Arche.Lessons.Astra.ClaimsDevGeoQuotientSurfacesNetThreeArms2.Orders


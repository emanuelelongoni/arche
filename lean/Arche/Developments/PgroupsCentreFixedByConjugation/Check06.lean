import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.GroupAction.ConjAct

namespace Arche.Developments.PgroupsCentreFixedByConjugation.Check06

open MulAction DihedralGroup
abbrev D := DihedralGroup 4
def cls (x : D) := Finset.univ.image fun g : D => g * x * g⁻¹
def cent (x : D) := Finset.univ.filter fun g : D => g*x = x*g

set_option maxHeartbeats 800000 in
theorem certificate {G : Type*} [Group G] {p n : ℕ} (h : Nat.card G = p^n) (x : G) :
    orbit (ConjAct G) x = (ConjClasses.mk x).carrier ∧
    stabilizer (ConjAct G) x = Subgroup.centralizer {ConjAct.toConjAct x} ∧
    (x ∈ fixedPoints (ConjAct G) G ↔ x ∈ Subgroup.center G) ∧
    Nat.card G = p^n ∧
    ((orbit (ConjAct G) x).Nontrivial ↔ x ∉ Subgroup.center G) ∧
    (cls (r 2)).card = 1 ∧ (cent (r 2)).card = 8 ∧
    (cls (r 1)).card = 2 ∧
    (∀ y : D, (∃ g : D, g*y ≠ y*g) →
      (cls y).card = 2 ∧ cls y ≠ cls (r 2) ∧ cls y ≠ cent (r 2)) := by
  refine ⟨ConjAct.orbit_eq_carrier_conjClasses x, ConjAct.stabilizer_eq_centralizer x,
    by rw [ConjAct.fixedPoints_eq_center]; rfl, h, ?_, by decide +kernel⟩
  rw [← Set.not_subsingleton_iff, subsingleton_orbit_iff_mem_fixedPoints,
    ConjAct.fixedPoints_eq_center]; rfl

#print axioms certificate

end Arche.Developments.PgroupsCentreFixedByConjugation.Check06

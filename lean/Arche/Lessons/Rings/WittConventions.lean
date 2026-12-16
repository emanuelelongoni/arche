import Mathlib.Algebra.Field.IsField
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Ring.Subring.Basic

namespace Arche.Witt

/-- Aluffi III.1.13 read literally, with no nontriviality built in. -/
theorem zeroRing :
    (0 : ZMod 1) = 1 ∧
    (∀ x : ZMod 1, x = 0) ∧
    (∀ x : ZMod 1, x ≠ 0 → IsUnit x) ∧
    IsUnit (0 : ZMod 1) ∧
    (∀ x y : ZMod 1, x * y = y * x) ∧
    (∀ x : Subring.center (ZMod 1), x = 0) ∧
    ¬ IsField (Subring.center (ZMod 1)) := by
  have alone : ∀ x : ZMod 1, x = 0 := fun _ => Subsingleton.elim _ _
  have eq : (0 : ZMod 1) = 1 := (alone 1).symm
  have vacuous : ∀ x : ZMod 1, x ≠ 0 → IsUnit x :=
    fun x hx => (hx (alone x)).elim
  have unit : IsUnit (0 : ZMod 1) := eq.symm ▸ isUnit_one
  have comm : ∀ x y : ZMod 1, x * y = y * x := fun _ _ => Subsingleton.elim _ _
  have centre : ∀ x : Subring.center (ZMod 1), x = 0 := fun _ => Subtype.ext (alone _)
  refine ⟨eq, alone, vacuous, unit, comm, centre, ?_⟩
  intro field
  obtain ⟨x, y, h⟩ := field.exists_pair_ne
  exact h ((centre x).trans (centre y).symm)

/-- Under the additional assumption, the units are exactly the nonzero elements. -/
theorem unitsIff {R : Type*} [Ring R] (hne : (0 : R) ≠ 1)
    (inv : ∀ x : R, x ≠ 0 → IsUnit x) (x : R) : IsUnit x ↔ x ≠ 0 := by
  let : Nontrivial R := ⟨0, 1, hne⟩
  exact ⟨fun h => h.ne_zero, inv x⟩

end Arche.Witt

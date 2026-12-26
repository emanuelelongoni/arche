import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-! The orbits of a free action of a finite group all have as many points as the group. -/

namespace Arche.Lessons.Catalogue.Actions.FreeOrbits

open MulAction

/-- Atom: `grp.actions.free-orbits.proof-count-orbit-bijections`.
Free means that only the identity fixes a point. The set may be empty. -/
theorem free_orbits (G X : Type*) [Group G] [Finite G] [Finite X] [MulAction G X]
    (free : ∀ (g : G) (x : X), g • x = x → g = 1) :
    (∀ x : X, Nat.card (orbit G x) = Nat.card G) ∧ Nat.card G ∣ Nat.card X := by
  have size (x : X) : Nat.card (orbit G x) = Nat.card G := by
    let f : G → orbit G x := fun g => ⟨g • x, g, rfl⟩
    have bij : Function.Bijective f := by
      constructor
      · intro g h e
        have e : g • x = h • x := congrArg Subtype.val e
        have : h⁻¹ * g = 1 := free _ x (by rw [mul_smul, e, inv_smul_smul])
        exact (inv_mul_eq_one.mp this).symm
      · rintro ⟨_, g, rfl⟩
        exact ⟨g, rfl⟩
    exact (Nat.card_congr (Equiv.ofBijective f bij)).symm
  refine ⟨size, ?_⟩
  have := Fintype.ofFinite (orbitRel.Quotient G X)
  rw [Nat.card_congr (selfEquivSigmaOrbits G X), Nat.card_sigma,
    Finset.sum_congr rfl fun ω _ => size _, Finset.sum_const, smul_eq_mul]
  exact dvd_mul_left _ _

end Arche.Lessons.Catalogue.Actions.FreeOrbits

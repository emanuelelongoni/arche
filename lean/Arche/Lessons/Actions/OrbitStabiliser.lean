import Arche.Lessons.Cosets.Cosets

namespace Arche.Lessons.Actions.OrbitStabiliser

open Arche.Lessons.Cosets.BasicCosets MulAction

variable {G : Type*} {X : Type*} [Group G] [MulAction G X]

-- grp.actions.transporter-is-coset.proof-translate-back
theorem undo (x : X) (g h : G) :
    g • x = h • x ↔ h⁻¹ * g ∈ stabilizer G x := by
  rw [mem_stabilizer_iff]
  constructor
  · intro same
    calc
      (h⁻¹ * g) • x = (h⁻¹ * h) • x := by rw [mul_smul, same, mul_smul]
      _ = x := by rw [inv_mul_cancel, one_smul]
  · intro fixes
    calc
      g • x = h • ((h⁻¹ * g) • x) := by rw [← mul_smul, mul_inv_cancel_left]
      _ = h • x := by rw [fixes]

/-- Recover precisely the left coset by writing g = h k. -/
theorem transporter (x : X) (h : G) :
    {g : G | g • x = h • x} = leftCoset (stabilizer G x) h := by
  ext g
  exact (undo x g h).trans (leftCosetMembership _ h g).symm

-- grp.actions.orbit-stabiliser.proof-coset-bijection
/-- Quotient equality agrees with equality of the actual left translates.
    Reverse the names so that we can test g ∈ hH. -/
theorem sameDestination (x : X) (g h : G) :
    (QuotientGroup.mk g : G ⧸ stabilizer G x) = QuotientGroup.mk h ↔ g • x = h • x := by
  rw [eq_comm, QuotientGroup.eq, ← leftCosetEquality, leftCosetRepresentative,
    ← transporter, Set.mem_ofPred_eq]

/-- Orbit–stabiliser with the direction and value of the map specified. -/
theorem orbitPairing (G : Type*) [Group G] [MulAction G X] (x : X) :
    ∃ φ : G ⧸ stabilizer G x → ↥(orbit G x),
      (∀ g : G, (φ (QuotientGroup.mk g)).val = g • x) ∧ Function.Bijective φ := by
  -- Well defined, by the forward implication.
  let φ : G ⧸ stabilizer G x → ↥(orbit G x) :=
    Quotient.lift (fun g : G => ⟨g • x, mem_orbit_iff.mpr ⟨g, rfl⟩⟩)
      (fun g h eq => Subtype.ext ((sameDestination x g h).mp (Quotient.sound eq)))
  refine ⟨φ, fun _ => rfl, ?_, ?_⟩
  · -- Injective, by the backward implication.
    intro a b
    exact Quotient.inductionOn₂ a b fun g h eq =>
      (sameDestination x g h).mpr (congrArg Subtype.val eq)
  · -- Surjective, with the representative given by orbit membership.
    intro y
    obtain ⟨g, hg⟩ := mem_orbit_iff.mp y.property
    exact ⟨QuotientGroup.mk g, Subtype.ext hg⟩

end Arche.Lessons.Actions.OrbitStabiliser

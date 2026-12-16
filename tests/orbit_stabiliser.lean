import Arche.Lessons.Actions.OrbitStabiliser

open Arche.Lessons.Actions.OrbitStabiliser Arche.Lessons.Cosets.BasicCosets MulAction

-- Independent universes, arbitrary groups, and every representative.
variable (G : Type*) [Group G] {X : Type*} [MulAction G X] (x : X)

example (h : G) : {g : G | g • x = h • x} = leftCoset (stabilizer G x) h :=
  transporter x h

example : ∃ φ : G ⧸ stabilizer G x → ↥(orbit G x),
    (∀ g : G, (φ (QuotientGroup.mk g)).val = g • x) ∧ Function.Bijective φ :=
  orbitPairing G x

#print axioms transporter
#print axioms orbitPairing

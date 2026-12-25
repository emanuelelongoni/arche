import Mathlib.Algebra.Group.Hom.Defs

set_option autoImplicit false

namespace Arche.Developments.ThroughAndBack.Claim2

/-!
Certificate for the claim `m2` of `dev.cat.natural.preserves.through-and-back`, stated in the pause "Send
each group `G` to itself, and each homomorphism to the one that sends everything to the neutral element".
-/

/-- The rule on the homomorphisms: `f : G → H` becomes the homomorphism `G → H` with the only value `e`.
On the groups the rule changes nothing. -/
def rule {G H : Type*} [Group G] [Group H] (_ : G →* H) : G →* H := 1

/-- Claim `m2`. The rule keeps all composites, and it keeps the identity of `G` exactly if `G` has only one
element. -/
theorem certificate :
    (∀ (G H K : Type*) [Group G] [Group H] [Group K] (f : G →* H) (g : H →* K),
      rule (g.comp f) = (rule g).comp (rule f)) ∧
    ∀ (G : Type*) [Group G], rule (MonoidHom.id G) = MonoidHom.id G ↔ ∀ x : G, x = 1 :=
  ⟨fun _ _ _ _ _ _ _ _ => rfl, fun _ _ =>
    ⟨fun h x => (DFunLike.congr_fun h x).symm, fun h => MonoidHom.ext fun x => (h x).symm⟩⟩

end Arche.Developments.ThroughAndBack.Claim2

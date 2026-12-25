import Mathlib.Algebra.Group.Basic

set_option autoImplicit false

namespace Arche.Developments.WhichDoesNothing.Claim5

/-!
Certificate for the claim `m5` of `dev.cat.maps.isomorphisms-torsor.which-does-nothing`, stated in the
answer to the problem "Multiplied the other way round".
-/

/-- The other order: `a ∘ b = ba`. -/
def other {M : Type*} [Monoid M] (a b : M) : M := b * a

/-- Claim `m5`. -/
theorem certificate :
    (∀ (M : Type*) [Monoid M],
      (∀ a b c : M, other a (other b c) = other (other a b) c) ∧
      (∀ a : M, other 1 a = a ∧ other a 1 = a) ∧
      ((∀ a b : M, other a b = a * b) ↔ ∀ a b : M, a * b = b * a)) ∧
    ∀ (G : Type*) [Group G], Function.Bijective (fun a : G => a⁻¹) ∧
      ∀ a b : G, (a * b)⁻¹ = b⁻¹ * a⁻¹ :=
  ⟨fun _ _ => ⟨fun a b c => mul_assoc c b a, fun a => ⟨mul_one a, one_mul a⟩,
    fun h a b => (h a b).symm, fun h a b => (h a b).symm⟩,
    fun _ _ => ⟨inv_involutive.bijective, mul_inv_rev⟩⟩

end Arche.Developments.WhichDoesNothing.Claim5

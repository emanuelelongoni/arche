import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Algebra.GroupWithZero.Units.Lemmas
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Arche.Developments.NothingEqual.Claim3

/-!
Certificate for the claim `m3` of `dev.alg.laws.free-unique.nothing-equal-without-reason`, stated in
the pause on fields. A homomorphism respects `+`, `-`, `0`, `·` and `1`: this is `F →+* K`.
-/

/-- The argument of the page. In `F` the element `1 + 1` has the value `0` in `Z/2`. An element
other than `0` has an inverse, so its value is not `0`. Hence `1 + 1 = 0` in `F`, and then in `ℚ`. -/
theorem not_both {F : Type*} [Field F] (f : F →+* ℚ) (g : F →+* ZMod 2) : False := by
  have h : (1 + 1 : F) = 0 := by
    by_contra h
    have h1 : g (1 + 1) * g (1 + 1)⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ h, map_one]
    have h2 : g (1 + 1) = 0 := by rw [map_add, map_one]; decide
    rw [h2, zero_mul] at h1
    exact zero_ne_one h1
  have h3 : (1 + 1 : ℚ) = 0 := by rw [← map_one f, ← map_add, h, map_zero]
  norm_num at h3

/-- The claim `m3`. -/
theorem certificate :
    -- no field has a homomorphism both to `ℚ` and to `Z/2`
    (∀ (F : Type*) [Field F], ¬ (Nonempty (F →+* ℚ) ∧ Nonempty (F →+* ZMod 2))) ∧
    -- so no field has a homomorphism to every field
    (∀ (F : Type*) [Field F], ¬ ∀ (K : Type) [Field K], Nonempty (F →+* K)) ∧
    -- nor to every other field, that is, to every field that is not isomorphic to it
    (∀ (F : Type*) [Field F],
      ¬ ∀ (K : Type) [Field K], IsEmpty (F ≃+* K) → Nonempty (F →+* K)) := by
  refine ⟨fun F _ ⟨⟨f⟩, ⟨g⟩⟩ => not_both f g, fun F _ h => ?_, fun F _ h => ?_⟩
  · obtain ⟨f⟩ := h ℚ
    obtain ⟨g⟩ := h (ZMod 2)
    exact not_both f g
  · have all : ∀ (K : Type) [Field K], Nonempty (F →+* K) := fun K _ => by
      rcases isEmpty_or_nonempty (F ≃+* K) with e | ⟨⟨e⟩⟩
      · exact h K e
      · exact ⟨e.toRingHom⟩
    obtain ⟨f⟩ := all ℚ
    obtain ⟨g⟩ := all (ZMod 2)
    exact not_both f g

end Arche.Developments.NothingEqual.Claim3

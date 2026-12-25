import Arche.Lessons.First.W6Points.Six
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.InADenominator.Claim4

/-!
Certificate for the claim `m4` of `dev.ring.points.fractions.in-a-denominator`, stated in "What becomes zero?".
`Localization.mk a s` is the fraction `a/s`, and `Six.f₂` and `Six.f₃` take the remainders on division by `2` and `3`.
-/

open Localization
open Arche.Lessons.First.W6Points Fractions

/-- The claim `m4`. -/
theorem certificate :
    (∀ (R : Type*) [CommRing R] (S : Submonoid R), (0 : R) ∈ S →
      ∀ (a b : R) (s t : S), mk a s = mk b t) ∧
    (∀ (R : Type*) [CommRing R] [IsDomain R] (S : Submonoid R), (0 : R) ∉ S →
      Function.Injective fun a : R => (mk a 1 : Localization S)) ∧
    (∀ r₂ : ZMod 2, ∀ r₃ : ZMod 3, ∃! a : ZMod 6, Six.f₂ a = r₂ ∧ Six.f₃ a = r₃) ∧
    ∀ (K : Type*) [Field K] (φ : ZMod 6 →+* K), φ 2 ≠ 0 → φ 3 = 0 := by
  refine ⟨fun R _ S h0 a b s t => (mk_eq_iff a b s t).2 ⟨0, h0, zero_mul _⟩,
    fun R _ _ S h0 a b hab => ?_, by unfold ExistsUnique; decide,
    fun K _ φ h => Six.three_dies φ (isUnit_iff_ne_zero.2 h)⟩
  obtain ⟨u, hu, h⟩ := (mk_eq_iff a b 1 1).1 hab
  have h' := (mul_eq_zero.1 h).resolve_left fun h => h0 (h ▸ hu)
  simpa [sub_eq_zero] using h'

end Arche.Developments.InADenominator.Claim4

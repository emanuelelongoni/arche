import Arche.Lessons.First.W6Points.Fractions
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.InADenominator.Claim2

/-!
Certificate for the claim `m2` of `dev.ring.points.fractions.in-a-denominator`, stated in "When are two
fractions equal?". `Localization.mk a s` is the fraction `a/s`.
-/

open Arche.Lessons.First.W6Points

/-- The calculation that shows that the relation is transitive. -/
theorem transitive {R : Type*} [CommRing R] {a b c r s t u v : R} (h : u * (a * t - b * s) = 0)
    (h' : v * (b * r - c * t) = 0) : u * v * t * (a * r - c * s) = 0 := by
  linear_combination v * r * h + u * s * h'

/-- The claim `m2`. A multiplicative subset is a `Submonoid`. -/
theorem certificate :
    ((Fractions.oneTwoFour : Set (ZMod 6)) = {1, 2, 4} ∧
      (3 : ZMod 6) * 2 = 0 * 1 ∧ (0 : ZMod 6) * 1 = 0 * 2 ∧ (3 : ZMod 6) * 1 ≠ 0 * 1) ∧
    (∀ (R : Type*) [CommRing R] (S : Submonoid R) (a b c r s t u v : R), u ∈ S → v ∈ S → t ∈ S →
      u * (a * t - b * s) = 0 → v * (b * r - c * t) = 0 →
      u * v * t ∈ S ∧ u * v * t * (a * r - c * s) = 0) ∧
    ∀ (R : Type*) [CommRing R] (S : Submonoid R) (a b : R) (s t : S),
      (∃ u ∈ S, u * (a * t - b * s) = 0) ↔ Localization.mk a s = Localization.mk b t := by
  refine ⟨⟨rfl, by decide, by decide, by decide⟩, fun R _ S a b c r s t u v hu hv ht h h' => ?_,
    fun R _ S a b s t => (Fractions.mk_eq_iff a b s t).symm⟩
  exact ⟨S.mul_mem (S.mul_mem hu hv) ht, transitive h h'⟩

end Arche.Developments.InADenominator.Claim2

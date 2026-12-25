import Arche.Lessons.First.W6Points.Fractions
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.InADenominator.Claim5

/-!
Certificate for the claim `m5` of `dev.ring.points.fractions.in-a-denominator`, stated in "Maps out".
`Localization.mk a s` is the fraction `a/s`.
-/

open Localization
open Arche.Lessons.First.W6Points Fractions

/-- The homomorphism `a ↦ a/1`. -/
def toFractions {R : Type*} [CommRing R] (S : Submonoid R) : R →+* Localization S :=
  algebraMap R (Localization S)

/-- The claim `m5`. -/
theorem certificate :
    (∀ (R : Type*) [CommRing R] (S : Submonoid R) (K : Type*) [Field K],
      (∀ a, toFractions S a = mk a 1) ∧
      Set.BijOn (fun F : Localization S →+* K => F.comp (toFractions S)) Set.univ
        {φ : R →+* K | ∀ s ∈ S, φ s ≠ 0}) ∧
    (∀ p : ℕ, p.Prime → p ≠ 2 → ∀ x : ZMod p, 2 * x = 1 ↔ x = ((p + 1) / 2 : ℕ)) ∧
    [3, 5, 7, 11, 13].map (fun p => (p + 1) / 2) = [2, 3, 4, 6, 7] := by
  refine ⟨fun R _ S K _ => ?_, fun p hp h2 x => ?_, by decide⟩
  · have hS : ∀ a, toFractions S a = mk a 1 := fun a => (mk_one_eq_algebraMap a).symm
    refine ⟨hS, fun F _ s hs => ?_, fun F _ G _ h => unique fun a => ?_, fun φ hφ => ?_⟩
    · exact (denominators (F := F) (f := F.comp (toFractions S))
        (fun a => congrArg F (hS a).symm) ⟨s, hs⟩).ne_zero
    · rw [← hS]
      exact RingHom.congr_fun h a
    · obtain ⟨F, hF⟩ := (fractions_universal S φ).1.1.2 fun s hs => isUnit_iff_ne_zero.2 (hφ s hs)
      exact ⟨F, trivial, RingHom.ext fun a => (congrArg F (hS a)).trans (hF a)⟩
  · have key : (2 : ZMod p) * ((p + 1) / 2 : ℕ) = 1 := by
      have e : 2 * ((p + 1) / 2) = p + 1 := by
        obtain ⟨k, hk⟩ := hp.odd_of_ne_two h2
        omega
      have := congrArg (Nat.cast : ℕ → ZMod p) e
      push_cast at this
      rw [this, ZMod.natCast_self, zero_add]
    constructor
    · intro h
      linear_combination ((p + 1) / 2 : ℕ) * h - x * key
    · rintro rfl
      exact key

end Arche.Developments.InADenominator.Claim5

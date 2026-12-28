import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevRingSpecMapMakeTwelveZero2.Image

open PrimeSpectrum

def Hits (S : Type*) [CommRing S] := DenseRange (comap (Int.castRingHom S))

lemma hits_iff (S : Type*) [CommRing S] :
    Hits S ↔ Function.Injective (Int.castRingHom S) := by
  rw [Hits, denseRange_comap_iff_ker_le_nilRadical, nilradical_eq_zero,
    Ideal.zero_eq_bot, le_bot_iff, RingHom.injective_iff_ker_eq_bot]

theorem dense_image :
    Hits ℚ ∧ ¬ Hits (ZMod 12) ∧ Hits (Localization.Away (12 : ℤ)) ∧
    Hits (ℚ × ZMod 5) ∧ ¬ Hits (ZMod 2 × ZMod 3) := by
  simp only [hits_iff]
  refine ⟨Int.cast_injective, ?_, ?_, ?_, ?_⟩
  · intro h
    exact (by decide : (12 : ℤ) ≠ 0) (h (by decide))
  · rw [Subsingleton.elim (Int.castRingHom (Localization.Away (12 : ℤ)))
        (algebraMap ℤ (Localization.Away (12 : ℤ)))]
    exact IsLocalization.injective (Localization.Away (12 : ℤ))
      (powers_le_nonZeroDivisors_of_noZeroDivisors (by decide : (12 : ℤ) ≠ 0))
  · intro a b e
    exact Int.cast_injective (α := ℚ) (congrArg Prod.fst e)
  · intro h
    exact (by decide : (6 : ℤ) ≠ 0) (h (by decide))

end Arche.Lessons.Astra.ClaimsDevRingSpecMapMakeTwelveZero2.Image

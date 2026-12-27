import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevRingSpecMapMakeTwelveZero3.Ends

private theorem one_bijective (A R : Type) [CommRing A] [CommRing R] [Algebra A R]
    [IsLocalization.Away (1:A) R] : Function.Bijective (algebraMap A R) := by
  have : IsLocalization.Away (1:A) A :=
    IsLocalization.away_of_isUnit_of_bijective A isUnit_one Function.bijective_id
  let e := IsLocalization.algEquiv (Submonoid.powers (1:A)) A R
  have h : algebraMap A R = e.toRingHom := RingHom.ext fun x => (e.commutes x).symm
  rw [h]
  exact e.bijective

theorem ends (n : ℕ) (h : n = 0 ∨ n = 1) :
    Function.Bijective (Int.castRingHom (ZMod n × Localization.Away (n:ℤ))) := by
  rcases h with rfl | rfl
  · rw [Nat.cast_zero]
    have : Subsingleton (Localization.Away (0:ℤ)) :=
      IsLocalization.subsingleton (M := Submonoid.powers (0:ℤ)) ⟨1,pow_one _⟩
    have first (x : ℤ) : (Int.castRingHom (ZMod 0 × Localization.Away (0:ℤ)) x).1 = x := by
      change (x : ℤ) = x
      rfl
    constructor
    · intro x y hxy
      exact (first x).symm.trans ((congrArg Prod.fst hxy).trans (first y))
    · rintro ⟨x,y⟩
      exact ⟨x,Prod.ext (first x) (Subsingleton.elim _ _)⟩
  · rw [Nat.cast_one]
    have bij := one_bijective ℤ (Localization.Away (1:ℤ))
    rw [RingHom.ext_int (algebraMap ℤ (Localization.Away (1:ℤ))) (Int.castRingHom _)] at bij
    constructor
    · intro x y hxy
      exact bij.1 (congrArg Prod.snd hxy)
    · rintro ⟨x,y⟩
      obtain ⟨z,hz⟩ := bij.2 y
      exact ⟨z,Prod.ext (Subsingleton.elim _ _) hz⟩

end Arche.Lessons.Astra.ClaimsDevRingSpecMapMakeTwelveZero3.Ends

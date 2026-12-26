import Arche.Lessons.Next.N1Near.TrueOrFalse

namespace Arche.Lessons.Astra.ClaimsDevRingNearCheckingBringASolution2.Checks

open LocalizedModule Arche.Lessons.CommutativeRings
open Arche.Lessons.Next.N1Near

/-- Detection for a given map and submodule, with the two failures witnessed over ℤ. -/
theorem whichMayBeChecked {R M N : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] (f : M →ₗ[R] N) (U : Submodule R N) :
    ((∀ (P : Ideal R) [P.IsMaximal], Function.Injective (map P.primeCompl f)) →
      Function.Injective f) ∧
    ((∀ (P : Ideal R) [P.IsMaximal], LinearMap.range (map P.primeCompl f) ≤
      LinearMap.range (map P.primeCompl U.subtype)) → LinearMap.range f ≤ U) ∧
    ((∀ (P : Ideal ℤ) [P.IsMaximal], ∃ x : LocalizedModule P.primeCompl Squarefree.M,
      Submodule.span (Localization P.primeCompl) {x} = ⊤) ∧
      ¬ ∃ x : Squarefree.M, Submodule.span ℤ {x} = ⊤) ∧
    ((∀ (P : Ideal R) [P.IsMaximal], map P.primeCompl f = 0) → f = 0) ∧
    ((∀ (P : Ideal ℤ) [P.IsMaximal], Finite (LocalizedModule P.primeCompl TrueOrFalse.Sum)) ∧
      Infinite TrueOrFalse.Sum ∧
      ∀ p : Nat.Primes, Nonempty (ZMod p ≃ₗ[ℤ]
        LocalizedModule (Squarefree.ideal p).primeCompl TrueOrFalse.Sum)) := by
  refine ⟨(LocalZero.maps f).1.mpr, ?_, ⟨fun P _ => TrueOrFalse.cyclic_near P, ?_⟩,
    ?_, fun P _ => TrueOrFalse.finite_near P, TrueOrFalse.infinite,
    fun p => ⟨TrueOrFalse.nearIso p⟩⟩
  · intro h
    apply TrueOrFalse.inclusion
    intro P _ y hy
    apply h P
    obtain ⟨z,rfl⟩ := hy
    induction z using LocalizedModule.induction_on with | _ m s
    obtain ⟨_,x,rfl⟩ := m
    exact ⟨mk x s, by rw [map_mk, map_mk]; rfl⟩
  · rintro ⟨x,hx⟩
    exact Squarefree.not_finite ⟨⟨{x}, by rw [Finset.coe_singleton,hx]⟩⟩
  · intro h
    ext x
    change f x = 0
    apply (LocalZero.element R _).mpr
    intro P _
    rw [← map_mk, h P]
    rfl

end Arche.Lessons.Astra.ClaimsDevRingNearCheckingBringASolution2.Checks

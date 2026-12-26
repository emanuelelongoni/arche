import Arche.Lessons.CommutativeRings.Nakayama
import Arche.Lessons.CommutativeRings.FalseNakayama

namespace Arche.Lessons.Astra.ClaimsDevRingNearFewestHundredColumns1.Local

open Arche.Lessons.CommutativeRings Arche.Lessons.CommutativeRings.FalseNakayama IsLocalRing

noncomputable section

local instance : Module A ℚ := Module.compHom ℚ intoRat

/-- Elimination of generators in a local ring, and failure without finite generation
over the localization of the integers at (2). -/
theorem m3 :
    (∀ (R M : Type*) [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M]
      [Module.Finite R M], maximalIdeal R • (⊤ : Submodule R M) = ⊤ → ∀ x : M, x = 0) ∧
    (∀ b : ℤ, b ∈ two.primeCompl ↔ Odd b) ∧
    (∀ J : Ideal A, J.IsMaximal ↔ J = Ideal.span {2}) ∧
    (∀ x : ℚ, ∃ y : ℚ, (2 : A) • y = x) ∧
    maximalIdeal A • (⊤ : Submodule A ℚ) = ⊤ ∧ Nontrivial ℚ ∧ ¬ Module.Finite A ℚ := by
  obtain ⟨odd, -, unique, full, nt, nf⟩ := FalseNakayama.witness
  refine ⟨?_, odd, unique, ?_, full, nt, nf⟩
  · intro R M _ _ _ _ _ h x
    have hs := (Nakayama.fewest (M := M) (ringJacobson_eq_maximalIdeal R).ge).1 h
    exact @Subsingleton.elim M hs x 0
  · intro x
    refine ⟨x / 2, ?_⟩
    change intoRat 2 * (x / 2) = x
    rw [map_ofNat]
    ring

end

end Arche.Lessons.Astra.ClaimsDevRingNearFewestHundredColumns1.Local
#check IsLocalRing.mem_maximalIdeal
#check Ideal.span_singleton_eq_top
#check AddSubgroup.zsmul_mem
#check AddSubgroup.closure_singleton
#check Int.mem_zmultiples_iff

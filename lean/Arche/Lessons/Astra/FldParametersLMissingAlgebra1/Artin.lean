import Arche.Lessons.RiemannSurfaces.Sphere
import Mathlib
namespace Arche.Lessons.Astra.FldParametersLMissingAlgebra1.Artin
open IntermediateField Module
theorem artin {K L D : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    [Group D] [Finite D] (ρ : D →* Gal(L/K)) (inj : Function.Injective ρ)
    (card : Nat.card D = finrank K L) :
    fixedField ρ.range = ⊥ ∧ IsGalois K L ∧ Nonempty (Gal(L/K) ≃* D) := by
  have eq : finrank (fixedField ρ.range) L = finrank K L := by
    rw [finrank_fixedField_eq_card, ← card]
    exact Nat.card_congr (MonoidHom.ofInjective inj).symm.toEquiv
  have bot : fixedField ρ.range = ⊥ := by
    rw [← IntermediateField.finrank_eq_one_iff, ← mul_left_inj' (ne_of_gt (finrank_pos :
      0 < finrank (fixedField ρ.range) L)), finrank_mul_finrank, one_mul, eq]
  have gal : IsGalois K L := by
    rw [← isGalois_iff_isGalois_bot, ← bot]
    exact IsGalois.of_fixed_field L ρ.range
  have sur : Function.Surjective ρ := by
    let := Fintype.ofFinite D
    let := Fintype.ofFinite Gal(L/K)
    have h := card.trans (IsGalois.card_aut_eq_finrank K L).symm
    simp only [Nat.card_eq_fintype_card] at h
    exact ((Fintype.bijective_iff_injective_and_card ρ).mpr ⟨inj,h⟩).2
  exact ⟨bot,gal,⟨(MulEquiv.ofBijective ρ ⟨inj,sur⟩).symm⟩⟩
end Arche.Lessons.Astra.FldParametersLMissingAlgebra1.Artin

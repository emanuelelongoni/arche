import Arche.Lessons.CertFour.AbDual.ExtensionOneElement

namespace Arche.Lessons.CertFour.AbDual.OrthogonalityTranslate
open Shared

/-- `χ ψ⁻¹` has the values `χ(g) conj (ψ(g))`: values of characters have modulus one. -/
theorem value_mul_conj {G : Type*} [Group G] [Finite G] (χ ψ : Dual G) (g : G) :
    (χ g : ℂ) * (starRingEnd ℂ) (ψ g : ℂ) = ((χ * ψ⁻¹) g : ℂˣ) := by
  have h1 : (ψ g : ℂ) ^ orderOf g = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_orderOf_eq_one, map_one, Units.val_one]
  have h2 : ‖(ψ g : ℂ)‖ = 1 := by
    refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) (orderOf_pos g).ne').1 ?_
    rw [← norm_pow, h1, norm_one]
  have h3 : (starRingEnd ℂ) (ψ g : ℂ) = ((ψ g)⁻¹ : ℂˣ) := by
    rw [Units.val_inv_eq_inv_val]
    apply eq_inv_of_mul_eq_one_right
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h2]
    norm_num
  rw [h3]
  simp

/-- `χ(g) conj (χ(h)) = χ(g h⁻¹)`. -/
theorem value_mul_conj' {G : Type*} [Group G] [Finite G] (χ : Dual G) (g h : G) :
    (χ g : ℂ) * (starRingEnd ℂ) (χ h : ℂ) = (χ (g * h⁻¹) : ℂˣ) := by
  have := value_mul_conj (1 : Dual G) χ h
  simp only [MonoidHom.one_apply, Units.val_one, one_mul, MonoidHom.mul_apply,
    MonoidHom.inv_apply] at this
  rw [this, map_mul, map_inv, Units.val_mul]

/-- Relation 1, for every finite group: translate the sum by an element with `χ(h) ≠ 1`. -/
theorem relation_one {G : Type*} [Group G] [Fintype G] (χ : Dual G) :
    (χ = 1 → ∑ g : G, (χ g : ℂ) = Fintype.card G) ∧ (χ ≠ 1 → ∑ g : G, (χ g : ℂ) = 0) := by
  refine ⟨by rintro rfl; simp, fun hχ => ?_⟩
  obtain ⟨h, hh⟩ : ∃ h, χ h ≠ 1 := by
    by_contra hall
    push Not at hall
    exact hχ (MonoidHom.ext hall)
  have h1 : ∑ g : G, (χ g : ℂ) = (χ h : ℂ) * ∑ g : G, (χ g : ℂ) := by
    rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.mulLeft h)]
    exact Finset.sum_congr rfl fun g _ => by simp
  have h2 : ((χ h : ℂ) - 1) * ∑ g : G, (χ g : ℂ) = 0 := by rw [sub_mul, one_mul, ← h1, sub_self]
  exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 fun e => hh (Units.ext e))

/-- Relation 2: translate the sum over the dual by a character that sees `g`. -/
theorem relation_two {G : Type*} [CommGroup G] [Fintype G] [Fintype (Dual G)] (g : G) :
    (g = 1 → ∑ χ : Dual G, (χ g : ℂ) = Fintype.card G) ∧
      (g ≠ 1 → ∑ χ : Dual G, (χ g : ℂ) = 0) := by
  obtain ⟨-, -, hcard, hsep, -⟩ := ExtensionOneElement.characterExtension G
  refine ⟨?_, fun hg => ?_⟩
  · rintro rfl
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcard
    simp [hcard]
  · obtain ⟨ψ, hψ⟩ := hsep g hg
    have h1 : ∑ χ : Dual G, (χ g : ℂ) = (ψ g : ℂ) * ∑ χ : Dual G, (χ g : ℂ) := by
      rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.mulLeft ψ)]
      exact Finset.sum_congr rfl fun χ _ => by simp
    have h2 : ((ψ g : ℂ) - 1) * ∑ χ : Dual G, (χ g : ℂ) = 0 := by
      rw [sub_mul, one_mul, ← h1, sub_self]
    exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 fun e => hψ (Units.ext e))

/-- Source: `grp.abelian.orthogonality-relations.proof-translate-the-sum`. -/
theorem orthogonality (G : Type*) [CommGroup G] [Fintype G] [Fintype (Dual G)] :
    OrthogonalityStatement G := by
  refine ⟨relation_one, relation_two, fun χ ψ => ?_, fun g h => ?_⟩
  · simp only [value_mul_conj]
    exact ⟨fun e => (relation_one _).1 (mul_inv_eq_one.2 e),
      fun e => (relation_one _).2 fun e' => e (mul_inv_eq_one.1 e')⟩
  · simp only [value_mul_conj']
    exact ⟨fun e => (relation_two _).1 (mul_inv_eq_one.2 e),
      fun e => (relation_two _).2 fun e' => e (mul_inv_eq_one.1 e')⟩

end Arche.Lessons.CertFour.AbDual.OrthogonalityTranslate

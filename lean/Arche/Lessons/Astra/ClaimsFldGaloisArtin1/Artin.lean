import Mathlib
namespace Arche.Lessons.Astra.ClaimsFldGaloisArtin1.Artin
open MeasureTheory Set Real Filter Topology
noncomputable section

open Module MulAction Polynomial
variable {L : Type*} [Field L]

theorem enough {M : Type*} [Field M] [Algebra M L] [FiniteDimensional M L]
    (H : Subgroup (L ≃ₐ[M] L)) (h : finrank M L = Nat.card H) :
    IntermediateField.fixedField H = ⊥ := by
  symm
  apply IntermediateField.eq_of_le_of_finrank_eq' bot_le
  rw [IntermediateField.finrank_bot', IntermediateField.finrank_fixedField_eq_card,h]

theorem more (G : Subgroup (L ≃+* L)) [Finite G] (τ : L ≃+* L)
    (h : ∀ x : L, (∀ g : G, g.val x = x) → τ x = x) : τ ∈ G := by
  let K := FixedPoints.subfield G L
  let t : L ≃ₐ[K] L := AlgEquiv.ofCommutes τ fun x => h x.val x.property
  obtain ⟨g,hg⟩ := FixedPoints.toAlgAut_surjective G L t
  have e : g.val = τ := RingEquiv.ext fun x => DFunLike.congr_fun hg x
  exact e ▸ g.property

set_option backward.isDefEq.respectTransparency.types false in
theorem orbitDegree (G : Type*) [Group G] [Fintype G] [MulSemiringAction G L]
    (x : L) (h : Nat.card G = 12) (hs : Nat.card (stabilizer G x) = 3) :
    (_root_.minpoly (FixedPoints.subfield G L) x).natDegree = 4 := by
  classical
  rw [← FixedPoints.minpoly_eq_minpoly, ← natDegree_map (algebraMap (FixedPoints.subfield G L) L),
    FixedPoints.coe_algebraMap, ← Subfield.toSubring_subtype_eq_subtype]
  unfold FixedPoints.minpoly
  rw [Polynomial.map_toSubring]
  unfold prodXSubSMul
  rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
  simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  rw [← Nat.card_eq_fintype_card]
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (stabilizer G x), hs] at h
  omega

end
end Arche.Lessons.Astra.ClaimsFldGaloisArtin1.Artin

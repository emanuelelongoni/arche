import Arche.Lessons.Cosets.CentreAndCentralisers

namespace Arche.Lessons.Cosets.ClassSize

open Subgroup
open scoped Cardinal

variable {G : Type*} [Group G]

private abbrev Conjugates (a : G) := Set.range (fun x : G => x * a * x⁻¹)

private abbrev Centraliser (a : G) := centralizer ({a} : Set G)

/-- The class-size statements in the actions and cosets lessons, with the representative
formula, arbitrary-cardinal equality and finite-index criterion. -/
structure ClassSizeCertificate (a : G) where
  equivalence : (G ⧸ Centraliser a) ≃ Conjugates a
  representative (x : G) : (equivalence (QuotientGroup.mk x)).val = x * a * x⁻¹
  conjugates_eq_iff (x y : G) : x * a * x⁻¹ = y * a * y⁻¹ ↔ y⁻¹ * x ∈ Centraliser a
  cosets_eq_iff (x y : G) :
    (QuotientGroup.mk x : G ⧸ Centraliser a) = QuotientGroup.mk y ↔
      y⁻¹ * x ∈ Centraliser a
  cardinal_eq : #(Conjugates a) = #(G ⧸ Centraliser a)
  finite_iff : Finite (Conjugates a) ↔ (Centraliser a).FiniteIndex

private def certificateFromEquivalence (a : G)
    (e : (G ⧸ Centraliser a) ≃ Conjugates a)
    (rep : ∀ x : G, (e (QuotientGroup.mk x)).val = x * a * x⁻¹) :
    ClassSizeCertificate a where
  equivalence := e
  representative := rep
  conjugates_eq_iff x y := by
    rw [← rep x, ← rep y, ← Subtype.ext_iff, e.apply_eq_iff_eq, eq_comm]
    exact QuotientGroup.eq
  cosets_eq_iff x y := by rw [eq_comm, QuotientGroup.eq]
  cardinal_eq := Cardinal.mk_congr e.symm
  finite_iff := by
    rw [finiteIndex_iff_finite_quotient]
    exact ⟨fun h => letI := h; Finite.of_equiv _ e.symm,
      fun h => letI := h; Finite.of_equiv _ e⟩

noncomputable def classSizeByCosetBijection (a : G) : ClassSizeCertificate a :=
  certificateFromEquivalence a
    (CentreAndCentralisers.classCosetBijectionByConjugation a) (fun _ => rfl)

noncomputable def classSizeByOrbitStabiliser (a : G) : ClassSizeCertificate a :=
  certificateFromEquivalence a
    (CentreAndCentralisers.classCosetBijectionByOrbitStabiliser a)
    (Conjugation.conjugationOrbitClassEquivCentralizerCosets_symm_apply a)

/-- The order formulas for a finite group, proved by counting the left cosets of the centraliser. -/
theorem finiteClassSizeByLagrange [Finite G] (a : G) :
    Nat.card (Conjugates a) = (Centraliser a).index ∧
      Nat.card (Conjugates a) * Nat.card (Centraliser a) = Nat.card G ∧
      Nat.card (Conjugates a) = Nat.card G / Nat.card (Centraliser a) ∧
      Nat.card (Conjugates a) ∣ Nat.card G := by
  have size : Nat.card (Conjugates a) = (Centraliser a).index :=
    Nat.card_congr (classSizeByCosetBijection a).equivalence.symm
  have count : Nat.card (Conjugates a) * Nat.card (Centraliser a) = Nat.card G := by
    rw [size]
    exact (Centraliser a).index_mul_card
  refine ⟨size, count, ?_, ⟨_, count.symm⟩⟩
  rw [← count, Nat.mul_div_cancel _ Nat.card_pos]

/-- The order formulas for a finite group, from orbit–stabiliser for conjugation. -/
theorem finiteClassSizeByOrbitStabiliser [Finite G] (a : G) :
    Nat.card (Conjugates a) = (Centraliser a).index ∧
      Nat.card (Conjugates a) * Nat.card (Centraliser a) = Nat.card G ∧
      Nat.card (Conjugates a) = Nat.card G / Nat.card (Centraliser a) ∧
      Nat.card (Conjugates a) ∣ Nat.card G := by
  obtain ⟨size, count, divides⟩ := Conjugation.conjugationOrbitClassCardinalityDividesGroupOrder a
  refine ⟨size, count, ?_, divides⟩
  rw [← count, Nat.mul_div_cancel _ Nat.card_pos]

end Arche.Lessons.Cosets.ClassSize

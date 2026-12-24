import Mathlib
import Arche.Lessons.Cosets.NormalSubgroups

namespace Arche.Lessons.Cosets.Statements.NormalityOnGenerators

open Arche.Lessons.Cosets.NormalSubgroups (normalityConjugation normalityImage normalityConjugationOne normalityConjugationProduct normalityImageOne normalityImageProduct conjugationInclusionsGiveEquality containsConjugateOfGenerated normalizingConjugators normalityOnGeneratorsByNormalizer preservingProduct normalityOnGeneratorsByPositiveWords normalityOnGeneratorsWithFiniteOrder normalityOnGeneratorsWithInverses subgroupConjugateCard normalityOnGeneratorsOfFiniteSubgroup normalityOnGeneratorsOfFiniteIndex)

open Subgroup
open scoped Pointwise

variable {G : Type*} [Group G]

private abbrev subgroupConjugate (g : G) (H : Subgroup G) : Subgroup G :=
  H.map (MulAut.conj g).toMonoidHom

private theorem normalOfGeneratorsNormalize (H : Subgroup G) (T : Set G) (gen : closure T = ⊤)
    (test : ∀ t ∈ T, normalityImage t (H : Set G) = H) : H.Normal := by
  have large : closure T ≤ normalizingConjugators H := (Subgroup.closure_le _).mpr test
  rw [gen] at large
  constructor
  intro x hx g
  have eq : normalityImage g (H : Set G) = H :=
    large (mem_top g : g ∈ (⊤ : Subgroup G))
  change normalityConjugation g x ∈ (H : Set G)
  rw [← eq]
  exact ⟨x, hx, rfl⟩

/-- Source: grp.cosets.normality-on-generators. -/
theorem normalityOnGenerators (S T : Set G) (generates : closure T = ⊤) :
    let N := closure S
    (N.Normal ↔ ∀ t ∈ T, ∀ s ∈ S, t * s * t⁻¹ ∈ N ∧ t⁻¹ * s * t ∈ N) ∧
    ((∀ t ∈ T, ∀ s ∈ S, t * s * t⁻¹ ∈ N) →
      ((∀ t ∈ T, ∃ w : List G, (∀ a ∈ w, a ∈ T) ∧ w.prod = t⁻¹) → N.Normal) ∧
      ((∀ t ∈ T, IsOfFinOrder t) → N.Normal) ∧
      ((∀ t ∈ T, t⁻¹ ∈ T) → N.Normal) ∧
      (Finite G → N.Normal) ∧ (Finite N → N.Normal) ∧
      (Finite (G ⧸ N) → N.Normal)) := by
  refine ⟨?_, ?_⟩
  · simpa only [normalityConjugation, inv_inv] using normalityOnGeneratorsByNormalizer S T generates
  · intro test
    refine ⟨normalityOnGeneratorsByPositiveWords S T generates test,
      normalityOnGeneratorsWithFiniteOrder S T generates test,
      normalityOnGeneratorsWithInverses S T generates test, ?_, ?_, ?_⟩
    · intro h
      let : Finite G := h
      exact normalityOnGeneratorsWithFiniteOrder S T generates test
        (fun t _ => isOfFinOrder_of_finite t)
    · intro h
      let : Finite (closure S) := h
      exact normalityOnGeneratorsOfFiniteSubgroup S T generates test
    · intro h
      exact normalityOnGeneratorsOfFiniteIndex S T
        (index_ne_zero_iff_finite.mpr h) generates test

end Arche.Lessons.Cosets.Statements.NormalityOnGenerators

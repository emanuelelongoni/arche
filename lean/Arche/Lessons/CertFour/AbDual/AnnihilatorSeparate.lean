import Arche.Lessons.CertFour.AbDual.ExtensionCount
import Arche.Lessons.CertFour.AbDual.DoubleDualSeparate

namespace Arche.Lessons.CertFour.AbDual.AnnihilatorSeparate
open Shared

/-- An element outside `H` is seen by a character that is trivial on `H`. -/
theorem separate_from {G : Type*} [CommGroup G] [Finite G] (H : Subgroup G) (g : G) (hg : g ∉ H) :
    ∃ χ ∈ perp H, χ g ≠ 1 := by
  have h1 : (g : G ⧸ H) ≠ 1 := fun h => hg ((QuotientGroup.eq_one_iff g).1 h)
  obtain ⟨l, hl⟩ := (ExtensionOneElement.characterExtension (G ⧸ H)).2.2.2.1 _ h1
  refine ⟨l.comp (QuotientGroup.mk' H), fun h hh => ?_, hl⟩
  rw [MonoidHom.comp_apply, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff h).2 hh, map_one]

theorem coperp_perp {G : Type*} [CommGroup G] [Finite G] (H : Subgroup G) :
    coperp (perp H) = H := by
  apply le_antisymm
  · intro g hg
    by_contra hne
    obtain ⟨χ, hχ, h1⟩ := separate_from H g hne
    exact h1 (hg χ hχ)
  · exact fun h hh χ hχ => hχ h hh

/-- Source: `grp.abelian.annihilator-correspondence.proof-separate-in-the-quotient`. -/
theorem doubleAnnihilator (G : Type*) [CommGroup G] [Finite G] :
    (∀ H : Subgroup G, coperp (perp H) = H) ∧
      ∀ X : Subgroup (Dual G), perp (coperp X) = X := by
  refine ⟨coperp_perp, fun X => ?_⟩
  have : Finite (Dual G) := ExtensionCount.finite_dual G
  obtain ⟨e, he⟩ := DoubleDualSeparate.doubleDual G
  -- the annihilator of `X` in the double dual consists of the evaluations at elements of `X_⊥`
  have h1 : ∀ g : G, e g ∈ perp X ↔ g ∈ coperp X := fun g => by
    rw [mem_perp, mem_coperp]
    simp only [he]
  have h2 : ∀ χ : Dual G, χ ∈ coperp (perp X) ↔ χ ∈ perp (coperp X) := by
    intro χ
    rw [mem_perp, mem_coperp]
    constructor
    · intro h g hg
      rw [← he]
      exact h _ ((h1 g).2 hg)
    · intro h ξ hξ
      obtain ⟨g, rfl⟩ := e.surjective ξ
      rw [he]
      exact h g ((h1 g).1 hξ)
  ext χ
  rw [← h2, coperp_perp X]

end Arche.Lessons.CertFour.AbDual.AnnihilatorSeparate

import Arche.Lessons.Astra.ClaimsDevFldSymmetryLargerBaseWhatIsLeft1.RealBase
import Arche.Lessons.Astra.ClaimsDevFldSymmetryLargerBaseWhatIsLeft1.Classify
import Arche.Lessons.Astra.ClaimsDevFldSymmetryLargerBaseWhatIsLeft1.Normality
import Arche.Lessons.Astra.ClaimsDevFldSymmetryLargerBaseWhatIsLeft1.Extend
import Arche.Lessons.Astra.ClaimsDevFldSymmetryLargerBaseWhatIsLeft1.Disjoint

open IntermediateField
open Complex (I)
open Arche.Lessons.Astra.ClaimsDevFldSymmetryLargerBaseWhatIsLeft1
open Shared Extend
namespace Arche.Lessons.Astra.ClaimsDevFldSymmetryLargerBaseWhatIsLeft1.Test

/-- Ext fixes the generated field pointwise, equivalently all its generators. -/
theorem certificate (c : ℝ) (hc : 0 < c) (h4 : c^4 = 2) :
    let L := big c
    let F := L ⊔ ℚ⟮b⟯
    L ⊓ ℚ⟮b⟯ = ⊥ ∧ L ⊓ ℚ⟮d⟯ = ⊥ ∧ L ⊓ ℚ⟮b,d⟯ = ℚ⟮a⟯ ∧
    ∀ S : Set ℂ, S ⊆ core c ∪ {b,d} → ∀ reals : Bool,
      let E := adjoin ℚ (if reals then S ∪ Set.range Complex.ofReal else S)
      let B := adjoin ℚ (if reals then S ∪ {(c : ℂ), b} else S)
      (∀ σ : L ≃ₐ[ℚ] L, Ext L E (L ⊔ E) σ ↔ Ext L B F σ) ∧
      (L ⊓ E = ⊥ ∨ L ⊓ E = ℚ⟮a⟯ ∨ L ⊓ E = ℚ⟮I⟯ ∨ L ⊓ E = ℚ⟮I*a⟯ ∨
       L ⊓ E = ℚ⟮a,I⟯ ∨ L ⊓ E = ℚ⟮(c : ℂ)⟯ ∨ L ⊓ E = ℚ⟮I*c⟯ ∨ L ⊓ E = L) := by
  intro L F
  obtain ⟨h3,h6⟩ := Disjoint.outside c hc h4
  obtain ⟨hL,gL,hF,nF⟩ := Normality.fields c hc h4 h3
  have ha : a ∈ L := core_le c h4 (by simp [core])
  refine ⟨by simpa using simple3 L ⊥ bot_le h3, by simpa using simple6 L ⊥ bot_le h6,
    by rw [pair]; exact simple3 _ _ (adjoin_simple_le_iff.mpr ha) h3, ?_⟩
  intro S hs reals E B
  let T := if reals then S ∪ {(c : ℂ), b} else S
  have ht : T ⊆ core c ∪ {b,d} := by
    unfold T
    split
    · exact Set.union_subset hs (by simp [core, Set.insert_subset_iff])
    · exact hs
  have he : L ⊓ E = L ⊓ B := by
    unfold E B
    cases reals
    · rfl
    · exact RealBase.replace c hc h4 S hs
  constructor
  · intro σ
    have hl : L ≤ F := le_sup_left
    have hb : b ∈ F := (show ℚ⟮b⟯ ≤ F from le_sup_right) (mem_adjoin_simple_self _ _)
    have hB : B ≤ F := by
      apply adjoin_le_iff.mpr
      apply ht.trans
      apply Set.union_subset ((core_le c h4).trans hl)
      simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨hb, by rw [prod]; exact mul_mem (hl ha) hb⟩
    rw [ext_iff L E _ le_sup_left le_sup_right (Or.inl rfl),
        ext_iff L B _ hl hB (Or.inr ⟨hF,nF⟩)]
    have iffmem (x : L) : (x : ℂ) ∈ E ↔ (x : ℂ) ∈ B := by
      have h := SetLike.ext_iff.mp he (x : ℂ)
      simpa only [mem_inf, x.property, true_and] using h
    simp_rw [iffmem]
  · obtain ⟨U,hu,e⟩ := Shared.reduce c h4 h3 h6 T ht
    rw [he, show L ⊓ B = adjoin ℚ U from e]
    have p := Classify.classify c hc h4 U hu
    exact p.imp_right (Or.imp_right (Or.imp_right Or.inr))

end Arche.Lessons.Astra.ClaimsDevFldSymmetryLargerBaseWhatIsLeft1.Test

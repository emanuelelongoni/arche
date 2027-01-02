import Arche.Lessons.Products.Holomorph

namespace Arche.Lessons.Astra.ProductsHolomorph1.Translations

open Arche.Lessons.Products.Holomorph
open Arche.Lessons.Homomorphisms.Automorphisms
open scoped Pointwise

variable (G : Type*) [Group G]

abbrev LR := (holTwoTranslations G).range
abbrev innerPerms := (holInnerPermutation G).range
abbrev inside := (LR G).subgroupOf (HolLeftNormalizer G)

noncomputable def project : HolLeftNormalizer G →* outerAutomorphisms G :=
  (holProjectionToOuter G).comp (holomorphicNormalizerIso G).symm.toMonoidHom

lemma kernel : (project G).ker = inside G := by
  ext q
  obtain ⟨u,rfl⟩ := (holomorphicNormalizerIso G).surjective q
  change holProjectionToOuter G ((holomorphicNormalizerIso G).symm
    (holomorphicNormalizerIso G u)) = 1 ↔ holAffineRepresentation G u ∈ (holTwoTranslations G).range
  rw [MulEquiv.symm_apply_apply, ← holImageProjectionToOuterKernel]
  exact ⟨fun h => ⟨u,h,rfl⟩, fun ⟨v,hv,e⟩ => holAffineRepresentationInjective G e ▸ hv⟩

instance : (inside G).Normal := kernel G ▸ (inferInstance : (project G).ker.Normal)

lemma inner : innerPerms G ≤ HolAutomorphisms G :=
  fun _ ⟨g,hg⟩ => ⟨MulAut.conj g,hg⟩

theorem translations :
    (∀ g h x : G, holTwoTranslations G (g,h) x = g*x*h⁻¹) ∧
    (holTwoTranslations G).ker = holDiagonalCentre G ∧
    (↑(LR G) : Set (Equiv.Perm G)) = (↑(HolLeftTranslations G) : Set (Equiv.Perm G)) * (↑(HolRightTranslations G) : Set (Equiv.Perm G)) ∧
    Nonempty (((G × G) ⧸ holDiagonalCentre G) ≃* LR G) ∧
    (↑(LR G) : Set (Equiv.Perm G)) = (↑(HolLeftTranslations G) : Set (Equiv.Perm G)) * (↑(innerPerms G) : Set (Equiv.Perm G)) ∧
    (↑(LR G) : Set (Equiv.Perm G)) = (↑(HolRightTranslations G) : Set (Equiv.Perm G)) * (↑(innerPerms G) : Set (Equiv.Perm G)) ∧
    (HolLeftInNormalizer G).Normal ∧ (HolRightInNormalizer G).Normal ∧
    HolLeftInNormalizer G ⊓ (innerPerms G).subgroupOf (HolLeftNormalizer G) = ⊥ ∧
    HolRightInNormalizer G ⊓ (innerPerms G).subgroupOf (HolLeftNormalizer G) = ⊥ ∧
    LR G ≤ HolLeftNormalizer G ∧ (inside G).Normal ∧
    Nonempty ((HolLeftNormalizer G ⧸ inside G) ≃* outerAutomorphisms G) ∧
    (Finite G → Nat.card (LR G) = Nat.card G ^ 2 / Nat.card (Subgroup.center G)) := by
  have hL := holLeftNormalizerSemidirect G
  have hR := holRightNormalizerSemidirect G
  have hi : (innerPerms G).subgroupOf (HolLeftNormalizer G) ≤ HolAutInNormalizer G :=
    fun _ hx => inner G hx
  refine ⟨holTwoTranslationsApply G, holTwoTranslationsKernel G, ?_, ⟨holTwoTranslationsImageIso G⟩,
    ?_, ?_, hL.1, hR.1, bot_unique ((inf_le_inf_left _ hi).trans hL.2.1.le),
    bot_unique ((inf_le_inf_left _ hi).trans hR.2.1.le), ?_, inferInstance, ?_,
    fun _ => holTwoTranslationsCard G⟩
  · ext σ
    constructor
    · rintro ⟨⟨g,h⟩,rfl⟩
      exact ⟨_,⟨g,rfl⟩,_,⟨h,rfl⟩,rfl⟩
    · rintro ⟨_,⟨g,rfl⟩,_,⟨h,rfl⟩,rfl⟩
      exact ⟨(g,h),rfl⟩
  · ext σ
    constructor
    · rintro ⟨⟨g,h⟩,rfl⟩
      exact ⟨_,⟨g*h⁻¹,rfl⟩,_,⟨h,rfl⟩,(holTwoTranslationsLeftInner G g h).symm⟩
    · rintro ⟨_,⟨g,rfl⟩,_,⟨h,rfl⟩,rfl⟩
      refine ⟨(g*h,h),?_⟩
      rw [holTwoTranslationsLeftInner,mul_inv_cancel_right]
      rfl
  · ext σ
    constructor
    · rintro ⟨⟨g,h⟩,rfl⟩
      exact ⟨_,⟨h*g⁻¹,rfl⟩,_,⟨g,rfl⟩,(holTwoTranslationsRightInner G g h).symm⟩
    · rintro ⟨_,⟨h,rfl⟩,_,⟨g,rfl⟩,rfl⟩
      exact ⟨(g,h*g),by rw [holTwoTranslationsRightInner,mul_inv_cancel_right]⟩
  · rintro _ ⟨⟨g,h⟩,rfl⟩
    rw [holTwoTranslationsLeftInner]
    exact holAffineImageInNormalizer G ⟨_,rfl⟩
  · exact ⟨(QuotientGroup.quotientMulEquivOfEq (kernel G).symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective (project G)
        ((holProjectionToOuterSurjective G).comp (holomorphicNormalizerIso G).symm.surjective))⟩

end Arche.Lessons.Astra.ProductsHolomorph1.Translations

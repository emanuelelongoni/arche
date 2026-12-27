import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevFldSymmetryLargerBaseWhatIsLeft1.Extend

open IntermediateField

def Ext (L E F : IntermediateField ℚ ℂ) (σ : L ≃ₐ[ℚ] L) :=
  ∃ τ : F ≃ₐ[ℚ] F, (∀ x : L, ∀ y : F, (y : ℂ) = x → (τ y : ℂ) = σ x) ∧
    ∀ y : F, (y : ℂ) ∈ E → τ y = y

theorem ext_iff (L E F : IntermediateField ℚ ℂ) [FiniteDimensional ℚ L] [IsGalois ℚ L]
    (hL : L ≤ F) (hE : E ≤ F)
    (hf : F = L ⊔ E ∨ (FiniteDimensional ℚ F ∧ Normal ℚ F)) (σ : L ≃ₐ[ℚ] L) :
    Ext L E F σ ↔ ∀ x : L, (x : ℂ) ∈ E → σ x = x := by
  constructor
  · rintro ⟨τ, hτ, hfix⟩ x hx
    let y : F := ⟨x, hL x.property⟩
    exact Subtype.ext ((hτ x y rfl).symm.trans (congrArg F.val (hfix y hx)))
  intro hs
  let B : IntermediateField ℚ F := E.restrict hE
  have hg : IsGalois B F := by
    rcases hf with heq | ⟨hfin, hn⟩
    · have : IsGalois ℚ (L.restrict hL) := IsGalois.of_algEquiv (restrictAlgEquiv hL)
      have : FiniteDimensional ℚ (L.restrict hL) :=
        Module.Finite.equiv (restrictAlgEquiv hL).toLinearEquiv
      apply IsGalois.sup_right (L.restrict hL) B
      unfold B
      rw [← lift_inj, lift_top, lift_sup, lift_restrict hL, lift_restrict hE, heq]
    · have : IsGalois ℚ F := isGalois_iff.mpr ⟨inferInstance, hn⟩
      infer_instance
  let : Algebra L F := (inclusion hL).toAlgebra
  let ρ := restrictRestrictAlgEquivMapHom ℚ L B F
  have comm (τ : F ≃ₐ[B] F) (x : L) :
      algebraMap L F (ρ τ x) = τ (algebraMap L F x) :=
    (τ.restrictScalars ℚ).restrictNormal_commutes L x
  have hs' : σ ∈ ρ.range := by
    rw [← fixingSubgroup_fixedField ρ.range, IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    apply hs
    have hr : algebraMap L F x ∈ Set.range (algebraMap B F) := by
      apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
      intro τ
      rw [← comm, (mem_fixedField_iff _ _).mp hx (ρ τ) ⟨τ, rfl⟩]
    obtain ⟨b, hb⟩ := hr
    have hmem : algebraMap L F x ∈ B := hb ▸ b.property
    obtain ⟨e, he⟩ := hmem
    have heq : (e : ℂ) = x := congrArg F.val he
    exact heq ▸ e.property
  obtain ⟨τ, rfl⟩ := hs'
  refine ⟨τ.restrictScalars ℚ, ?_, ?_⟩
  · intro x y hy
    have he : y = algebraMap L F x := Subtype.ext hy
    subst y
    exact congrArg F.val (comm τ x).symm
  · intro y hy
    have hmem : y ∈ B := ⟨⟨y, hy⟩, Subtype.ext rfl⟩
    exact τ.commutes ⟨y, hmem⟩

end Arche.Lessons.Astra.ClaimsDevFldSymmetryLargerBaseWhatIsLeft1.Extend

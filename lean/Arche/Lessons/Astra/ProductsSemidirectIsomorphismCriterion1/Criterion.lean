import Arche.Lessons.Products.SemidirectIsomorphismCriterion

namespace Arche.Lessons.Astra.ProductsSemidirectIsomorphismCriterion1.Criterion
open Arche.Lessons.Products.SemidirectIsomorphismCriterion

variable {N H : Type*} [Group N] [Group H] (φ ψ : H →* MulAut N)
local notation "N₁" => (SemidirectProduct.inl : N →* (N ⋊[φ] H))
local notation "N₂" => (SemidirectProduct.inl : N →* (N ⋊[ψ] H))
local notation "H₁" => (SemidirectProduct.inr : H →* (N ⋊[φ] H))
local notation "H₂" => (SemidirectProduct.inr : H →* (N ⋊[ψ] H))

def Factors (θ : (N ⋊[φ] H) ≃* (N ⋊[ψ] H)) : Prop :=
  (N₁).range.map θ.toMonoidHom = (N₂).range ∧
  (H₁).range.map θ.toMonoidHom = (H₂).range

def Compatible (a : MulAut N) (b : MulAut H) :=
  ∀ h, ψ (b h) = a * φ h * a⁻¹

lemma compat (a : MulAut N) (b : MulAut H) :
    Compatible φ ψ a b ↔ ∀ h n, a (φ h n) = ψ (b h) (a n) := by
  constructor
  · intro e h n
    rw [e h]
    change _ = a (φ h (a.symm (a n)))
    rw [a.symm_apply_apply]
  · intro e h
    apply MulEquiv.ext
    intro n
    change _ = a (φ h (a.symm n))
    rw [e, a.apply_symm_apply]

lemma factors (θ : (N ⋊[φ] H) ≃* (N ⋊[ψ] H)) (a : MulAut N) (b : MulAut H)
    (form : ∀ n h, θ ⟨n,h⟩ = ⟨a n,b h⟩) : Factors φ ψ θ := by
  constructor
  · have eq (n : N) : θ (N₁ n) = N₂ (a n) := (form n 1).trans
      (SemidirectProduct.ext rfl (map_one b))
    apply le_antisymm
    · rintro _ ⟨_,⟨n,rfl⟩,rfl⟩
      exact ⟨_,(eq n).symm⟩
    · rintro _ ⟨n,rfl⟩
      obtain ⟨x,rfl⟩ := a.surjective n
      exact ⟨_,⟨x,rfl⟩,eq x⟩
  · have eq (h : H) : θ (H₁ h) = H₂ (b h) := (form 1 h).trans
      (SemidirectProduct.ext (map_one a) rfl)
    apply le_antisymm
    · rintro _ ⟨_,⟨h,rfl⟩,rfl⟩
      exact ⟨_,(eq h).symm⟩
    · rintro _ ⟨h,rfl⟩
      obtain ⟨x,rfl⟩ := b.surjective h
      exact ⟨_,⟨x,rfl⟩,eq x⟩

def Forward : Prop := ∀ a b, Compatible φ ψ a b →
  ∃ θ : (N ⋊[φ] H) ≃* (N ⋊[ψ] H), (∀ n h, θ ⟨n,h⟩ = ⟨a n,b h⟩) ∧ Factors φ ψ θ

theorem relabel : Forward φ ψ := by
  intro a b e
  have eq := criterionTwiceRelabelledAction φ ψ a b ((compat φ ψ a b).mp e)
  subst ψ
  let θ := (criterionRelabelBase φ a).trans (criterionRelabelActingGroup φ a b)
  exact ⟨θ,fun _ _ => rfl,factors _ _ θ a b (fun _ _ => rfl)⟩

theorem direct : Forward φ ψ ∧
    (∀ θ : (N ⋊[φ] H) ≃* (N ⋊[ψ] H), Factors φ ψ θ →
      ∃! ab : MulAut N × MulAut H, (∀ n h, θ ⟨n,h⟩ = ⟨ab.1 n,ab.2 h⟩) ∧
        Compatible φ ψ ab.1 ab.2) ∧
    (equivalentActions φ ψ ↔ ∃ θ : (N ⋊[φ] H) ≃* (N ⋊[ψ] H), Factors φ ψ θ) := by
  have f : Forward φ ψ := by
    intro a b e
    let θ := criterionIsoByFormula φ ψ a b ((compat φ ψ a b).mp e)
    exact ⟨θ,fun _ _ => rfl,factors _ _ θ a b (fun _ _ => rfl)⟩
  refine ⟨f,?_,?_⟩
  · rintro θ ⟨hl,hr⟩
    refine ⟨⟨criterionRecoverBase φ ψ θ hl,criterionRecoverComplement φ ψ θ hr⟩,
      ⟨criterionRecoverCoordinates φ ψ θ hl hr,
        (compat φ ψ _ _).mpr (criterionRecoverCompatibility φ ψ θ hl hr)⟩,?_⟩
    rintro ⟨a,b⟩ ⟨form,_⟩
    exact Prod.ext_iff.mpr (criterionRecoverUnique φ ψ θ hl hr a b form)
  · constructor
    · rintro ⟨a,b,h⟩
      obtain ⟨θ,_,hf⟩ := f a b ((compat φ ψ a b).mpr h)
      exact ⟨θ,hf⟩
    · rintro ⟨θ,hl,hr⟩
      exact ⟨_,_,criterionRecoverCompatibility φ ψ θ hl hr⟩

end Arche.Lessons.Astra.ProductsSemidirectIsomorphismCriterion1.Criterion

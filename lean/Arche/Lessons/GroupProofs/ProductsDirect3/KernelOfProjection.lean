import Arche.Lessons.GroupProofs.ProductsDirect3.Shared
import Mathlib.GroupTheory.QuotientGroup.Basic

set_option autoImplicit false

/-!
# The two factors inside a product: each is the kernel of a projection
-/

namespace Arche.Lessons.GroupProofs.ProductsDirect3.KernelOfProjection

open Arche.Lessons.GroupProofs.ProductsDirect3.Shared

variable (G H : Type*) [Group G] [Group H]

/-- `ι₁ : g ↦ (g, e)`. -/
def incl₁ : G →* G × H := MonoidHom.mk' (fun g => (g, 1)) fun _ _ => Prod.ext rfl (one_mul 1).symm

/-- `ι₂ : h ↦ (e, h)`. -/
def incl₂ : H →* G × H := MonoidHom.mk' (fun h => (1, h)) fun _ _ => Prod.ext (one_mul 1).symm rfl

/-- The four parts of `grp.products.factors-in-product`. -/
structure FactorsInProduct : Prop where
  /-- Part 1: the inclusions are injective with images `G × 1` and `1 × H`, which are isomorphic to
  `G` and `H` through them. -/
  injective₁ : Function.Injective (incl₁ G H)
  injective₂ : Function.Injective (incl₂ G H)
  range₁ : (incl₁ G H).range = leftFactor G H
  range₂ : (incl₂ G H).range = rightFactor G H
  iso₁ : ∃ e : G ≃* leftFactor G H, ∀ g, (e g : G × H) = (g, 1)
  iso₂ : ∃ e : H ≃* rightFactor G H, ∀ h, (e h : G × H) = (1, h)
  /-- Part 2. -/
  normal₁ : (leftFactor G H).Normal
  normal₂ : (rightFactor G H).Normal
  /-- Part 3. -/
  commute : ∀ x ∈ leftFactor G H, ∀ y ∈ rightFactor G H, x * y = y * x
  meet : leftFactor G H ⊓ rightFactor G H = ⊥
  factorisation : ∀ (g : G) (h : H), (g, h) = ((g, 1) : G × H) * (1, h) ∧
    ∀ x ∈ leftFactor G H, ∀ y ∈ rightFactor G H, (g, h) = x * y → x = (g, 1) ∧ y = (1, h)
  /-- Part 4, with the isomorphisms induced by the projections. -/
  quotient₁ : ∃ e : (G × H) ⧸ leftFactor G H ≃* H, ∀ p : G × H, e p = p.2
  quotient₂ : ∃ e : (G × H) ⧸ rightFactor G H ≃* G, ∀ p : G × H, e p = p.1

variable {G H}

theorem ker_snd : (MonoidHom.snd G H).ker = leftFactor G H :=
  Subgroup.ext fun _ => mem_leftFactor.symm

theorem ker_fst : (MonoidHom.fst G H).ker = rightFactor G H :=
  Subgroup.ext fun _ => mem_rightFactor.symm

instance : (leftFactor G H).Normal := ker_snd (G := G) (H := H) ▸ MonoidHom.normal_ker _

instance : (rightFactor G H).Normal := ker_fst (G := G) (H := H) ▸ MonoidHom.normal_ker _

/-- Certifies `grp.products.factors-in-product.proof-kernel-of-projection`. -/
theorem factors_in_product (G H : Type*) [Group G] [Group H] : FactorsInProduct G H := by
  have inj₁ : Function.Injective (incl₁ G H) :=
    (injective_iff_map_eq_one _).2 fun _ e => congrArg Prod.fst e
  have inj₂ : Function.Injective (incl₂ G H) :=
    (injective_iff_map_eq_one _).2 fun _ e => congrArg Prod.snd e
  have range₁ : (incl₁ G H).range = leftFactor G H := Subgroup.ext fun p =>
    ⟨fun ⟨g, e⟩ => ⟨g, e.symm⟩, fun ⟨g, e⟩ => ⟨g, e.symm⟩⟩
  have range₂ : (incl₂ G H).range = rightFactor G H := Subgroup.ext fun p =>
    ⟨fun ⟨g, e⟩ => ⟨g, e.symm⟩, fun ⟨g, e⟩ => ⟨g, e.symm⟩⟩
  have product (g : G) (h : H) : ((g, 1) : G × H) * (1, h) = (g, h) :=
    Prod.ext (mul_one g) (one_mul h)
  have product' (g : G) (h : H) : ((1, h) : G × H) * (g, 1) = (g, h) :=
    Prod.ext (one_mul g) (mul_one h)
  exact {
    injective₁ := inj₁
    injective₂ := inj₂
    range₁ := range₁
    range₂ := range₂
    iso₁ := ⟨(MonoidHom.ofInjective inj₁).trans (MulEquiv.subgroupCongr range₁), fun _ => rfl⟩
    iso₂ := ⟨(MonoidHom.ofInjective inj₂).trans (MulEquiv.subgroupCongr range₂), fun _ => rfl⟩
    normal₁ := inferInstance
    normal₂ := inferInstance
    commute := by
      rintro _ ⟨g, rfl⟩ _ ⟨h, rfl⟩
      rw [product, product']
    meet := (Subgroup.eq_bot_iff_forall _).2 fun p hp =>
      Prod.ext (mem_rightFactor.1 hp.2) (mem_leftFactor.1 hp.1)
    factorisation := fun g h => by
      refine ⟨(product g h).symm, ?_⟩
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ e
      rw [product, Prod.mk.injEq] at e
      exact ⟨by rw [e.1], by rw [e.2]⟩
    quotient₁ := ⟨(QuotientGroup.quotientMulEquivOfEq ker_snd.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective (MonoidHom.snd G H) fun h => ⟨(1, h), rfl⟩),
      fun _ => rfl⟩
    quotient₂ := ⟨(QuotientGroup.quotientMulEquivOfEq ker_fst.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective (MonoidHom.fst G H) fun g => ⟨(g, 1), rfl⟩),
      fun _ => rfl⟩ }

end Arche.Lessons.GroupProofs.ProductsDirect3.KernelOfProjection

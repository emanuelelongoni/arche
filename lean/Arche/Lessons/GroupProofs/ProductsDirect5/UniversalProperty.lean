import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.ULift

set_option autoImplicit false

/-!
# The universal property of the direct product of two groups
-/

namespace Arche.Lessons.GroupProofs.ProductsDirect5.UniversalProperty

universe u v w k l

/-- Certifies `grp.products.product-universal-property.proof-compose-with-projections`: the
projections are homomorphisms, and for homomorphisms `α`, `β` the map `x ↦ (α x, β x)` is a
homomorphism with these projections, the only one, and even the only map. So composing with the
projections is a bijection from homomorphisms to pairs of homomorphisms. -/
theorem maps_into_product {K G H : Type*} [Group K] [Group G] [Group H] :
    (∀ x y : G × H, (x * y).1 = x.1 * y.1 ∧ (x * y).2 = x.2 * y.2) ∧
    (∀ (α : K →* G) (β : K →* H), ∃ φ : K →* G × H, (∀ x, φ x = (α x, β x)) ∧
      ((MonoidHom.fst G H).comp φ = α ∧ (MonoidHom.snd G H).comp φ = β) ∧
      (∀ φ' : K →* G × H, (MonoidHom.fst G H).comp φ' = α → (MonoidHom.snd G H).comp φ' = β →
        φ' = φ) ∧
      ∀ f : K → G × H, (∀ x, (f x).1 = α x) → (∀ x, (f x).2 = β x) → f = φ) ∧
    Function.Bijective (fun φ : K →* G × H =>
      ((MonoidHom.fst G H).comp φ, (MonoidHom.snd G H).comp φ)) := by
  have projections : ∀ x y : G × H, (x * y).1 = x.1 * y.1 ∧ (x * y).2 = x.2 * y.2 :=
    fun _ _ => ⟨rfl, rfl⟩
  have main : ∀ (α : K →* G) (β : K →* H), ∃ φ : K →* G × H, (∀ x, φ x = (α x, β x)) ∧
      ((MonoidHom.fst G H).comp φ = α ∧ (MonoidHom.snd G H).comp φ = β) ∧
      (∀ φ' : K →* G × H, (MonoidHom.fst G H).comp φ' = α → (MonoidHom.snd G H).comp φ' = β →
        φ' = φ) ∧
      ∀ f : K → G × H, (∀ x, (f x).1 = α x) → (∀ x, (f x).2 = β x) → f = φ := by
    intro α β
    let φ : K →* G × H := MonoidHom.mk' (fun x => (α x, β x)) fun x y => by
      rw [map_mul, map_mul, Prod.mk_mul_mk]
    have unique : ∀ f : K → G × H, (∀ x, (f x).1 = α x) → (∀ x, (f x).2 = β x) → f = φ :=
      fun f h₁ h₂ => funext fun x => Prod.ext (h₁ x) (h₂ x)
    exact ⟨φ, fun _ => rfl, ⟨rfl, rfl⟩, fun φ' h₁ h₂ => DFunLike.coe_injective
      (unique φ' (DFunLike.congr_fun h₁) (DFunLike.congr_fun h₂)), unique⟩
  refine ⟨projections, main, fun φ φ' same => ?_, fun ⟨α, β⟩ => ?_⟩
  · obtain ⟨_, _, _, unique, _⟩ := main ((MonoidHom.fst G H).comp φ') ((MonoidHom.snd G H).comp φ')
    have ⟨h₁, h₂⟩ := Prod.mk.inj same
    exact (unique φ h₁ h₂).trans (unique φ' rfl rfl).symm
  · obtain ⟨φ, _, ⟨h₁, h₂⟩, _⟩ := main α β
    exact ⟨φ, Prod.ext h₁ h₂⟩

/-- The property of a product, tested on all groups `K` of one universe: every pair of
homomorphisms from `K` is `(q₁ ∘ ψ, q₂ ∘ ψ)` for exactly one homomorphism `ψ : K → P`. -/
def HasProductProperty {P : Type u} {G : Type v} {H : Type w} [Group P] [Group G] [Group H]
    (q₁ : P →* G) (q₂ : P →* H) : Prop :=
  ∀ (K : Type k) [Group K] (α : K →* G) (β : K →* H),
    ∃! ψ : K →* P, q₁.comp ψ = α ∧ q₂.comp ψ = β

/-- The property for a larger universe gives it for a smaller one. -/
theorem HasProductProperty.down {P : Type u} {G : Type v} {H : Type w} [Group P] [Group G]
    [Group H] {q₁ : P →* G} {q₂ : P →* H} (h : HasProductProperty.{u, v, w, max k l} q₁ q₂) :
    HasProductProperty.{u, v, w, k} q₁ q₂ := by
  intro K _ α β
  let up : K →* ULift.{l} K := (MulEquiv.ulift : ULift.{l} K ≃* K).symm.toMonoidHom
  let down : ULift.{l} K →* K := (MulEquiv.ulift : ULift.{l} K ≃* K).toMonoidHom
  obtain ⟨ψ, ⟨h₁, h₂⟩, unique⟩ := h (ULift.{l} K) (α.comp down) (β.comp down)
  refine ⟨ψ.comp up, ⟨?_, ?_⟩, fun χ hχ => ?_⟩
  · rw [← MonoidHom.comp_assoc, h₁]; rfl
  · rw [← MonoidHom.comp_assoc, h₂]; rfl
  · rw [← unique (χ.comp down) ⟨by rw [← hχ.1]; rfl, by rw [← hχ.2]; rfl⟩]; rfl

/-- Certifies `grp.products.product-universal-property.proof-uniqueness-by-two-maps`: if `P` with
`q₁`, `q₂` has the property of a product, then `x ↦ (q₁ x, q₂ x)` is an isomorphism onto `G × H`,
and it is the only homomorphism, so the only isomorphism, compatible with the projections. -/
theorem property_determines_product {P : Type u} {G : Type v} {H : Type w} [Group P] [Group G]
    [Group H] (q₁ : P →* G) (q₂ : P →* H)
    (property : HasProductProperty.{u, v, w, max u v w} q₁ q₂) :
    ∃ e : P ≃* G × H, (∀ x, e x = (q₁ x, q₂ x)) ∧
      ((MonoidHom.fst G H).comp e.toMonoidHom = q₁ ∧
        (MonoidHom.snd G H).comp e.toMonoidHom = q₂) ∧
      (∀ f : P →* G × H, (MonoidHom.fst G H).comp f = q₁ → (MonoidHom.snd G H).comp f = q₂ →
        f = e.toMonoidHom) ∧
      ∀ e' : P ≃* G × H, (∀ x, (e' x).1 = q₁ x) → (∀ x, (e' x).2 = q₂ x) → e' = e := by
  obtain ⟨θ, formula, ⟨θ₁, θ₂⟩, θunique, _⟩ := maps_into_product.2.1 q₁ q₂
  obtain ⟨ψ, ⟨ψ₁, ψ₂⟩, _⟩ := HasProductProperty.down.{u, v, w, max v w, u} property (G × H)
    (MonoidHom.fst G H) (MonoidHom.snd G H)
  have onProduct : θ.comp ψ = MonoidHom.id (G × H) := by
    obtain ⟨_, _, _, unique, _⟩ := maps_into_product.2.1 (MonoidHom.fst G H) (MonoidHom.snd G H)
    exact (unique (θ.comp ψ) (by rw [← MonoidHom.comp_assoc, θ₁, ψ₁])
      (by rw [← MonoidHom.comp_assoc, θ₂, ψ₂])).trans (unique (MonoidHom.id _) rfl rfl).symm
  have onP : ψ.comp θ = MonoidHom.id P :=
    (HasProductProperty.down.{u, v, w, u, max v w} property P q₁ q₂).unique
      ⟨by rw [← MonoidHom.comp_assoc, ψ₁, θ₁], by rw [← MonoidHom.comp_assoc, ψ₂, θ₂]⟩
      ⟨rfl, rfl⟩
  refine ⟨MonoidHom.toMulEquiv θ ψ onP onProduct, formula, ⟨θ₁, θ₂⟩, θunique, fun e' h₁ h₂ => ?_⟩
  exact MulEquiv.ext fun x => (Prod.ext (h₁ x) (h₂ x)).trans (formula x).symm

end Arche.Lessons.GroupProofs.ProductsDirect5.UniversalProperty

import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Algebra.Group.ULift
import Mathlib.Data.Set.Finite.Lattice

set_option autoImplicit false

/-!
# The universal property of the direct product of a family of groups
-/

namespace Arche.Lessons.GroupProofs.ProductsDirect5.FamilyUniversalProperty

universe u v w k l

variable {I : Type u} {G : I → Type v} [∀ i, Group (G i)]

/-- The direct sum: the families that differ from the identity in finitely many places. -/
def directSum (G : I → Type v) [∀ i, Group (G i)] : Subgroup (∀ i, G i) where
  carrier := {f | {i | f i ≠ 1}.Finite}
  one_mem' := by simp
  mul_mem' {f g} hf hg := (hf.union hg).subset fun i hi => by
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    exact hi (by rw [Pi.mul_apply, h.1, h.2, one_mul])
  inv_mem' {f} hf := by simpa using hf

/-- The property of a product, tested on all groups `K` of one universe: every family of
homomorphisms from `K` is `(qᵢ ∘ ψ)ᵢ` for exactly one homomorphism `ψ : K → P`. -/
def HasProductProperty {P : Type w} [Group P] (q : ∀ i, P →* G i) : Prop :=
  ∀ (K : Type k) [Group K] (α : ∀ i, K →* G i), ∃! ψ : K →* P, ∀ i, (q i).comp ψ = α i

/-- The property for a larger universe gives it for a smaller one. -/
theorem HasProductProperty.down {P : Type w} [Group P] {q : ∀ i, P →* G i}
    (h : HasProductProperty.{u, v, w, max k l} q) : HasProductProperty.{u, v, w, k} q := by
  intro K _ α
  let up : K →* ULift.{l} K := (MulEquiv.ulift : ULift.{l} K ≃* K).symm.toMonoidHom
  let down : ULift.{l} K →* K := (MulEquiv.ulift : ULift.{l} K ≃* K).toMonoidHom
  obtain ⟨ψ, h₁, unique⟩ := h (ULift.{l} K) fun i => (α i).comp down
  refine ⟨ψ.comp up, fun i => ?_, fun χ hχ => ?_⟩
  · rw [← MonoidHom.comp_assoc, h₁]; rfl
  · rw [← unique (χ.comp down) fun i => by rw [← hχ i]; rfl]; rfl

/-- The map with given coordinate maps. -/
def familyMap {K : Type*} [Group K] (α : ∀ i, K →* G i) : K →* ∀ i, G i :=
  MonoidHom.mk' (fun x i => α i x) fun x y => funext fun i => map_mul (α i) x y

/-- The product with its projections has the property. -/
theorem product_has_property :
    HasProductProperty.{u, v, max u v, k} (fun i => Pi.evalMonoidHom G i) := fun _ _ α =>
  ⟨familyMap α, fun _ => rfl, fun _ hψ => MonoidHom.ext fun x => funext fun i =>
    DFunLike.congr_fun (hψ i) x⟩

/-- A group with the property is the product, by exactly one compatible isomorphism. -/
theorem property_determines_product {P : Type w} [Group P] (q : ∀ i, P →* G i)
    (property : HasProductProperty.{u, v, w, max u v w} q) :
    ∃ e : P ≃* ∀ i, G i, (∀ x i, e x i = q i x) ∧
      ∀ f : P →* ∀ i, G i, (∀ i, (Pi.evalMonoidHom G i).comp f = q i) → f = e.toMonoidHom := by
  obtain ⟨θ, hθ, θunique⟩ := product_has_property P q
  obtain ⟨ψ, hψ, _⟩ := HasProductProperty.down.{u, v, w, max u v, w} property (∀ i, G i)
    fun i => Pi.evalMonoidHom G i
  have onProduct : θ.comp ψ = MonoidHom.id _ :=
    (product_has_property _ fun i => Pi.evalMonoidHom G i).unique
      (fun i => by rw [← MonoidHom.comp_assoc, hθ, hψ]) fun _ => rfl
  have onP : ψ.comp θ = MonoidHom.id P :=
    (HasProductProperty.down.{u, v, w, w, max u v} property P q).unique
      (fun i => by rw [← MonoidHom.comp_assoc, hψ, hθ]) fun _ => rfl
  exact ⟨MonoidHom.toMulEquiv θ ψ onP onProduct, fun x i => DFunLike.congr_fun (hθ i) x, θunique⟩

/-- If infinitely many factors are non-trivial, no map from the product to the direct sum is
compatible with the coordinates. -/
theorem no_map_to_direct_sum (infinite : {i | Nontrivial (G i)}.Infinite) :
    ¬ ∃ ψ : (∀ i, G i) → directSum G, ∀ f i, (ψ f : ∀ i, G i) i = f i := by
  classical
  rintro ⟨ψ, hψ⟩
  have choice : ∀ i, ∃ x : G i, Nontrivial (G i) → x ≠ 1 := fun i => by
    by_cases h : Nontrivial (G i)
    · obtain ⟨x, hx⟩ := exists_ne (1 : G i)
      exact ⟨x, fun _ => hx⟩
    · exact ⟨1, fun h' => absurd h' h⟩
  choose f hf using choice
  have same : (ψ f : ∀ i, G i) = f := funext (hψ f)
  have finite : {i | f i ≠ 1}.Finite := same ▸ (ψ f).2
  exact infinite (finite.subset fun i hi => hf i hi)

/-- Certifies `grp.products.product-universal-property-family.proof-compose-with-projections`:
existence, formula and uniqueness of the homomorphism with given coordinates; the resulting
bijection; when its image lies in the direct sum; the product is determined by the property; and the
restricted projections of the direct sum do not have it when infinitely many factors are
non-trivial. -/
theorem family_universal_property :
    (∀ (K : Type k) [Group K] (α : ∀ i, K →* G i),
      ∃ φ : K →* ∀ i, G i, (∀ x, φ x = fun i => α i x) ∧
        (∀ i, (Pi.evalMonoidHom G i).comp φ = α i) ∧
        (∀ ψ : K →* ∀ i, G i, (∀ i, (Pi.evalMonoidHom G i).comp ψ = α i) → ψ = φ) ∧
        ((∀ x, φ x ∈ directSum G) ↔ ∀ x, {i | α i x ≠ 1}.Finite)) ∧
    (∀ (K : Type k) [Group K], Function.Bijective
      fun (φ : K →* ∀ i, G i) (i : I) => (Pi.evalMonoidHom G i).comp φ) ∧
    (∀ {P : Type w} [Group P] (q : ∀ i, P →* G i),
      HasProductProperty.{u, v, w, max u v w} q →
      ∃ e : P ≃* ∀ i, G i, (∀ x i, e x i = q i x) ∧
        ∀ f : P →* ∀ i, G i, (∀ i, (Pi.evalMonoidHom G i).comp f = q i) → f = e.toMonoidHom) ∧
    ({i | Nontrivial (G i)}.Infinite →
      (¬ ∃ ψ : (∀ i, G i) → directSum G, ∀ f i, (ψ f : ∀ i, G i) i = f i) ∧
      ¬ HasProductProperty.{u, v, max u v, max u v}
        fun i => (Pi.evalMonoidHom G i).comp (directSum G).subtype) := by
  have unique : ∀ (K : Type k) [Group K] (α : ∀ i, K →* G i) (ψ : K →* ∀ i, G i),
      (∀ i, (Pi.evalMonoidHom G i).comp ψ = α i) → ψ = familyMap α := fun K _ α ψ hψ =>
    MonoidHom.ext fun x => funext fun i => DFunLike.congr_fun (hψ i) x
  refine ⟨fun K _ α => ⟨familyMap α, fun _ => rfl, fun _ => rfl, unique K α, Iff.rfl⟩,
    fun K _ => ⟨fun φ φ' same => ?_, fun α => ⟨familyMap α, rfl⟩⟩,
    fun q property => property_determines_product q property,
    fun infinite => ⟨no_map_to_direct_sum infinite, fun property => ?_⟩⟩
  · exact (unique K _ φ fun i => congrFun same i).trans (unique K _ φ' fun _ => rfl).symm
  · obtain ⟨ψ, hψ, _⟩ := property (∀ i, G i) fun i => Pi.evalMonoidHom G i
    exact no_map_to_direct_sum infinite ⟨ψ, fun f i => DFunLike.congr_fun (hψ i) f⟩

end Arche.Lessons.GroupProofs.ProductsDirect5.FamilyUniversalProperty

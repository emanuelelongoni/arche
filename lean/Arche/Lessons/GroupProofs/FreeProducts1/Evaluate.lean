import Arche.Lessons.GroupProofs.FreeProducts1.Diamond
import Mathlib.Algebra.Group.ULift
import Mathlib.Algebra.Group.Subgroup.Ker

/-! The group of reduced sequences is a free product, reduced expressions in any free product are
unique, and a free product is recognised by its reduced products. -/

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.FreeProducts1.Evaluate

open Relation Shared Diamond

universe u v w x
variable {I : Type u} {G : I → Type v} [∀ i, Group (G i)]

/-- The universal property of a free product, for test groups `K` in the universe `x`. -/
def IsFreeProduct {P : Type w} [Group P] (j : ∀ i, G i →* P) : Prop :=
  ∀ (K : Type x) [Group K] (f : ∀ i, G i →* K), ∃! F : P →* K, ∀ i, F.comp (j i) = f i

/-- The property for a larger universe contains that for a smaller one. -/
theorem IsFreeProduct.lower {P : Type w} [Group P] {j : ∀ i, G i →* P}
    (h : IsFreeProduct.{u, v, w, max x v u w} j) : IsFreeProduct.{u, v, w, x} j := by
  intro K _ f
  let e : ULift.{max u v w} K ≃* K := MulEquiv.ulift
  obtain ⟨F, hF, uF⟩ := h (ULift.{max u v w} K) fun i => e.symm.toMonoidHom.comp (f i)
  refine ⟨e.toMonoidHom.comp F, fun i => ?_, fun F' hF' => ?_⟩
  · rw [MonoidHom.comp_assoc, hF i]
    rfl
  · rw [← uF (e.symm.toMonoidHom.comp F') fun i => by rw [MonoidHom.comp_assoc, hF' i]]
    rfl

/-- The canonical maps into the group of reduced sequences. -/
noncomputable def iotaHom (i : I) : G i →* Red G :=
  MonoidHom.mk' (iota i) (isSequenceGroup.iota_mul i)

/-- The value of a sequence: the product of the images of its letters. -/
def val {K : Type w} [Group K] (f : ∀ i, G i →* K) (s : Sequence G) : K :=
  (s.map fun l => f l.1 l.2).prod

section
variable {K : Type w} [Group K] (f : ∀ i, G i →* K)

theorem val_append (p q : Sequence G) : val f (p ++ q) = val f p * val f q := by simp [val]

theorem val_step {s t : Sequence G} (h : Step s t) : val f s = val f t := by
  rcases h with ⟨p, r, q⟩
  rw [val_append, val_append, val_append, val_append]
  congr 2
  rcases r with ⟨i⟩ | ⟨i, g, k⟩ <;> simp [val]

theorem val_steps {s t : Sequence G} (h : Steps s t) : val f s = val f t := by
  induction h with
  | refl => rfl
  | tail _ h ih => exact ih.trans (val_step f h)

/-- The induced homomorphism: evaluate the terms of a reduced sequence in order. -/
noncomputable def eval : Red G →* K :=
  MonoidHom.mk' (fun r => val f r.1) fun r s => by
    rw [← val_steps f (isSequenceGroup.mul r s), val_append]

theorem eval_apply (r : Red G) : eval f r = val f r.1 := rfl

theorem eval_iota (i : I) : (eval f).comp (iotaHom i) = f i := by
  ext g
  change val f (iota i g).1 = f i g
  rw [← val_steps f (steps_iota i g)]
  simp [val]

/-- Two homomorphisms that agree on the factors are equal, since the factors generate. -/
theorem hom_ext {F F' : Red G →* K} (h : ∀ i, F.comp (iotaHom i) = F'.comp (iotaHom i)) :
    F = F' := by
  refine MonoidHom.eq_of_eqOn_dense isSequenceGroup.generate ?_
  intro z hz
  obtain ⟨i, g, rfl⟩ := Set.mem_iUnion.1 hz
  exact DFunLike.congr_fun (h i) g

theorem eval_unique {F : Red G →* K} (h : ∀ i, F.comp (iotaHom i) = f i) : F = eval f :=
  hom_ext fun i => (h i).trans (eval_iota f i).symm

end

/-- The group of reduced sequences is a free product. -/
theorem isFreeProduct_red : IsFreeProduct.{u, v, max u v, x} (iotaHom (G := G)) :=
  fun _ _ f => ⟨eval f, eval_iota f, fun _ h => eval_unique f h⟩

/-- A value is the image of the product of the terms. -/
theorem comp_val {P : Type w} {K : Type x} [Group P] [Group K] (F : P →* K) (j : ∀ i, G i →* P)
    (s : Sequence G) : F (val j s) = val (fun i => F.comp (j i)) s := by
  simp [val, map_list_prod, Function.comp_def]

section
variable {P : Type w} [Group P] {j : ∀ i, G i →* P}

/-- Uniqueness of free products, for the group of reduced sequences: the induced homomorphism into
any free product is an isomorphism. The inverse comes from the universal property of `P`, and both
composites are the identity by uniqueness. -/
theorem eval_bijective (h : IsFreeProduct.{u, v, w, max u v w} j) :
    Function.Bijective (eval j) := by
  obtain ⟨B, hB, -⟩ := IsFreeProduct.lower.{u, v, w, max u v} h (Red G) iotaHom
  have h₁ : B.comp (eval j) = MonoidHom.id _ := hom_ext fun i => by
    rw [MonoidHom.comp_assoc, eval_iota, hB i, MonoidHom.id_comp]
  have h₂ : (eval j).comp B = MonoidHom.id _ :=
    (IsFreeProduct.lower.{u, v, w, w} h P j).unique
      (fun i => by rw [MonoidHom.comp_assoc, hB i, eval_iota]) fun i => MonoidHom.id_comp _
  exact Function.bijective_iff_has_inverse.2
    ⟨B, fun z => DFunLike.congr_fun h₁ z, fun z => DFunLike.congr_fun h₂ z⟩

/-- The isomorphism onto any free product that respects the canonical maps. -/
noncomputable def iso (h : IsFreeProduct.{u, v, w, max u v w} j) : Red G ≃* P :=
  MulEquiv.ofBijective (eval j) (eval_bijective h)

theorem iso_iota (h : IsFreeProduct.{u, v, w, max u v w} j) (i : I) (g : G i) :
    iso h (iotaHom i g) = j i g := DFunLike.congr_fun (eval_iota j i) g

/-- A free product is generated by the images of the factors. -/
theorem generate (h : IsFreeProduct.{u, v, w, max u v w} j) :
    Subgroup.closure (⋃ i, Set.range (j i)) = ⊤ := by
  rw [eq_top_iff]
  rintro z -
  obtain ⟨r, rfl⟩ := (eval_bijective h).2 z
  refine list_prod_mem fun y hy => ?_
  obtain ⟨l, -, rfl⟩ := List.mem_map.1 hy
  exact Subgroup.subset_closure (Set.mem_iUnion.2 ⟨l.1, l.2, rfl⟩)

/-- In any free product the canonical maps are injective and every element is the product of exactly
one reduced sequence. -/
theorem normal_form (h : IsFreeProduct.{u, v, w, max u v w} j) :
    (∀ i, Function.Injective (j i)) ∧ ∀ z : P, ∃! r : Red G, val j r.1 = z := by
  refine ⟨fun i => ?_, (eval_bijective h).existsUnique⟩
  have := (iso h).injective.comp (iota_injective (G := G) i)
  exact fun a b hab => this ((iso_iota h i a).trans (hab.trans (iso_iota h i b).symm))

/-- If the induced homomorphism is bijective, its target is a free product. -/
theorem isFreeProduct_of_bijective (h : Function.Bijective (eval j)) :
    IsFreeProduct.{u, v, w, x} j := by
  intro L _ f
  let e : Red G ≃* P := MulEquiv.ofBijective (eval j) h
  have he : ∀ i, e.symm.toMonoidHom.comp (j i) = iotaHom i := fun i =>
    MonoidHom.ext fun g => e.symm_apply_eq.2 (DFunLike.congr_fun (eval_iota j i) g).symm
  refine ⟨(eval f).comp e.symm.toMonoidHom, fun i => ?_, fun k hk => ?_⟩
  · rw [MonoidHom.comp_assoc, he, eval_iota]
  · have : k.comp (eval j) = eval f := eval_unique f fun i => by
      rw [MonoidHom.comp_assoc, eval_iota, hk i]
    rw [← this]
    ext z
    exact congrArg k (e.apply_symm_apply z).symm

/-- The image of the induced homomorphism is the subgroup generated by the images of the factors. -/
theorem range_eval : (eval j).range = Subgroup.closure (⋃ i, Set.range (j i)) := by
  apply le_antisymm
  · rintro _ ⟨r, rfl⟩
    refine list_prod_mem fun y hy => ?_
    obtain ⟨l, -, rfl⟩ := List.mem_map.1 hy
    exact Subgroup.subset_closure (Set.mem_iUnion.2 ⟨l.1, l.2, rfl⟩)
  · rw [Subgroup.closure_le]
    rintro z hz
    obtain ⟨i, g, rfl⟩ := Set.mem_iUnion.1 hz
    exact ⟨iotaHom i g, DFunLike.congr_fun (eval_iota j i) g⟩

/-- The induced homomorphism is bijective exactly if the images generate and no non-empty reduced
sequence has the identity as its value. -/
theorem bijective_iff : Function.Bijective (eval j) ↔
    Subgroup.closure (⋃ i, Set.range (j i)) = ⊤ ∧ ∀ r : Red G, r.1 ≠ [] → val j r.1 ≠ 1 := by
  rw [Function.Bijective, and_comm, ← MonoidHom.range_eq_top, range_eval,
    injective_iff_map_eq_one]
  refine and_congr_right fun _ => forall_congr' fun r => ?_
  have : r = 1 ↔ r.1 = [] := by
    rw [isSequenceGroup.one, ← Subtype.val_inj]
    rfl
  rw [this, eval_apply]
  tauto

end

/-- `grp.free.free-product-normal-form.proof-evaluate-sequences`: evaluating the terms in order is the
only homomorphism on the group of reduced sequences that extends given homomorphisms on the factors;
in any free product the factors embed and reduced expressions exist and are unique; and a group with
homomorphisms from the factors is a free product exactly if the induced homomorphism is bijective,
which holds exactly if the images generate and non-empty reduced sequences have values other than the
identity. -/
theorem universal_property :
    (∀ (K : Type w) [Group K] (f : ∀ i, G i →* K), ∃ F : Red G →* K,
      (∀ r, F r = (r.1.map fun l => f l.1 l.2).prod) ∧ (∀ i, F.comp (iotaHom i) = f i) ∧
      ∀ F' : Red G →* K, (∀ i, F'.comp (iotaHom i) = f i) → F' = F) ∧
    (∀ (P : Type w) [Group P] (j : ∀ i, G i →* P), IsFreeProduct.{u, v, w, max u v w} j →
      (∀ i, Function.Injective (j i)) ∧
      ∀ z : P, ∃! r : Red G, (r.1.map fun l => j l.1 l.2).prod = z) ∧
    (∀ (K : Type w) [Group K] (f : ∀ i, G i →* K) (F : Red G →* K),
      (∀ i, F.comp (iotaHom i) = f i) →
      (IsFreeProduct.{u, v, w, max u v w} f ↔ Function.Bijective F) ∧
      (Function.Bijective F → IsFreeProduct.{u, v, w, x} f) ∧
      (Function.Bijective F ↔ Subgroup.closure (⋃ i, Set.range (f i)) = ⊤ ∧
        ∀ r : Red G, r.1 ≠ [] → (r.1.map fun l => f l.1 l.2).prod ≠ 1)) := by
  refine ⟨fun K _ f => ⟨eval f, fun _ => rfl, eval_iota f, fun _ h => eval_unique f h⟩,
    fun P _ j h => normal_form h, fun K _ f F hF => ?_⟩
  obtain rfl := eval_unique f hF
  exact ⟨⟨eval_bijective, isFreeProduct_of_bijective⟩, isFreeProduct_of_bijective, bijective_iff⟩

end Arche.Lessons.GroupProofs.FreeProducts1.Evaluate

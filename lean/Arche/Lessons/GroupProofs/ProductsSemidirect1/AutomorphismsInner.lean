import Arche.Lessons.Products.Holomorph

/-! In the holomorph every automorphism is a conjugation. -/

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.ProductsSemidirect1.AutomorphismsInner

open Arche.Lessons.Products.Holomorph SemidirectProduct

variable {G : Type*} [Group G]

/-- Formula (1): `(x, b)(g, id)(x, b)⁻¹ = ((c_x b)(g), id)`. -/
theorem conj_formula (x : G) (b : MulAut G) (g : G) :
    (⟨x, b⟩ : HolomorphGroup G) * ⟨g, 1⟩ * ⟨x, b⟩⁻¹ = ⟨(MulAut.conj x * b) g, 1⟩ := by
  have product : (⟨x, b⟩ : HolomorphGroup G) * ⟨g, 1⟩ = ⟨x * b g, b⟩ :=
    SemidirectProduct.ext rfl (mul_one b)
  have inverse : (⟨x, b⟩ : HolomorphGroup G)⁻¹ = ⟨b⁻¹ x⁻¹, b⁻¹⟩ := rfl
  rw [product, inverse]
  refine SemidirectProduct.ext ?_ (mul_inv_cancel b)
  change x * b g * b (b⁻¹ x⁻¹) = x * b g * x⁻¹
  rw [MulAut.apply_inv_self]

/-- Part 1 is the case `x = e`. -/
theorem part_one (a : MulAut G) (g : G) :
    (⟨1, a⟩ : HolomorphGroup G) * ⟨g, 1⟩ * ⟨1, a⟩⁻¹ = ⟨a g, 1⟩ := by
  rw [conj_formula, map_one, one_mul]

theorem mem_hat {K : Subgroup G} {k : G} :
    (⟨k, 1⟩ : HolomorphGroup G) ∈ K.map (inl : G →* HolomorphGroup G) ↔ k ∈ K :=
  Subgroup.mem_map_iff_mem inl_injective

theorem characteristic_iff (K : Subgroup G) :
    K.Characteristic ↔ (K.map (inl : G →* HolomorphGroup G)).Normal := by
  constructor
  · intro hK
    have inner : K.Normal := inferInstance
    refine ⟨?_⟩
    rintro _ ⟨k, hk, rfl⟩ ⟨x, b⟩
    have hb : b k ∈ K := by
      have := Subgroup.characteristic_iff_map_le.1 hK b
      exact this ⟨k, hk, rfl⟩
    have := mem_hat.2 (inner.conj_mem _ hb x)
    rwa [← show _ = (⟨x * b k * x⁻¹, 1⟩ : HolomorphGroup G) from conj_formula x b k] at this
  · intro hK
    have maps (b : MulAut G) {k : G} (hk : k ∈ K) : b k ∈ K := by
      have := hK.conj_mem _ (mem_hat.2 hk) ⟨1, b⟩
      rw [part_one] at this
      exact mem_hat.1 this
    rw [Subgroup.characteristic_iff_map_eq]
    intro b
    apply le_antisymm
    · rintro _ ⟨k, hk, rfl⟩; exact maps b hk
    · intro k hk
      exact ⟨b⁻¹ k, maps b⁻¹ hk, MulAut.apply_inv_self G b k⟩

/-- The class of `(g, id)` is the set of all `(a(g), id)`: `c_x b` runs through `Aut(G)`. -/
theorem class_eq (g : G) :
    conjugatesOf (⟨g, 1⟩ : HolomorphGroup G) = {u | ∃ a : MulAut G, u = ⟨a g, 1⟩} := by
  ext u
  constructor
  · intro h
    obtain ⟨⟨x, b⟩, rfl⟩ := isConj_iff.1 h
    exact ⟨MulAut.conj x * b, conj_formula x b g⟩
  · rintro ⟨a, rfl⟩
    exact isConj_iff.2 ⟨⟨1, a⟩, part_one a g⟩

/-- Certifies `grp.products.automorphisms-become-inner.proof-conjugate-by-one-a`. In order: the
conjugation formula, every automorphism as the restriction of an inner automorphism of `Hol(G)`,
characteristic subgroups, and conjugacy in the base with the classes that lie in it. -/
theorem conjugateByOneA (G : Type*) [Group G] :
    (∀ (a : MulAut G) (g : G),
      (⟨1, a⟩ : HolomorphGroup G) * ⟨g, 1⟩ * ⟨1, a⟩⁻¹ = ⟨a g, 1⟩) ∧
    (∀ a : MulAut G, ∃ u : HolomorphGroup G, ∀ g : G,
      MulAut.conj u (inl g) = inl (a g)) ∧
    (∀ K : Subgroup G, K.Characteristic ↔ (K.map (inl : G →* HolomorphGroup G)).Normal) ∧
    (∀ g h : G, IsConj (⟨g, 1⟩ : HolomorphGroup G) ⟨h, 1⟩ ↔ ∃ a : MulAut G, h = a g) ∧
    (∀ C : Set (HolomorphGroup G),
      ((∃ u, C = conjugatesOf u) ∧ C ⊆ Set.range (inl : G →* HolomorphGroup G)) ↔
        ∃ g : G, C = inl '' MulAction.orbit (MulAut G) g) := by
  have orbit (g : G) : conjugatesOf (⟨g, 1⟩ : HolomorphGroup G) =
      inl '' MulAction.orbit (MulAut G) g := by
    rw [class_eq]
    ext u
    constructor
    · rintro ⟨a, rfl⟩; exact ⟨a g, ⟨a, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩; exact ⟨a, rfl⟩
  refine ⟨part_one, fun a => ⟨⟨1, a⟩, part_one a⟩, characteristic_iff, fun g h => ?_, fun C => ?_⟩
  · change (⟨h, 1⟩ : HolomorphGroup G) ∈ conjugatesOf (⟨g, 1⟩ : HolomorphGroup G) ↔ _
    rw [class_eq]
    exact exists_congr fun a => ⟨congrArg SemidirectProduct.left, fun e => by rw [e]⟩
  · constructor
    · rintro ⟨⟨u, rfl⟩, h⟩
      obtain ⟨g, rfl⟩ := h mem_conjugatesOf_self
      exact ⟨g, orbit g⟩
    · rintro ⟨g, rfl⟩
      exact ⟨⟨_, (orbit g).symm⟩, Set.image_subset_range _ _⟩

end Arche.Lessons.GroupProofs.ProductsSemidirect1.AutomorphismsInner

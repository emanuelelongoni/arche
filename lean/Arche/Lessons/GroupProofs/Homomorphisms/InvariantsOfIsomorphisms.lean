import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.Tactic

/-!
# What an isomorphism preserves

The orders of elements, with two proofs; commutativity, cyclicity, the centre, the subgroups with their
orders, indices and normality, and the squares. Each converse applies the forward direction to the inverse.
Infinite orders and indices are compared by bijections.
-/

namespace Arche.Lessons.GroupProofs.Homomorphisms.InvariantsOfIsomorphisms

open Subgroup
open scoped Pointwise

/-! ## Orders of elements -/

/-- Orders are preserved: both finite and equal, or both infinite; and the elements of order `n` correspond.
Mathlib's `orderOf` is `0` for infinite order. -/
def PreservesOrders {G H : Type*} [Group G] [Group H] (f : G ≃* H) : Prop :=
  (∀ a : G, (IsOfFinOrder a ∧ IsOfFinOrder (f a) ∧ orderOf (f a) = orderOf a) ∨
    (¬ IsOfFinOrder a ∧ ¬ IsOfFinOrder (f a))) ∧
  ∀ n : ℕ, 0 < n → Set.BijOn f {a | orderOf a = n} {b | orderOf b = n}

/-- The second clause follows from equality of the orders, since `f` is bijective. -/
theorem preservesOrders_of_eq {G H : Type*} [Group G] [Group H] (f : G ≃* H)
    (h : ∀ a : G, orderOf (f a) = orderOf a) : PreservesOrders f := by
  constructor
  · intro a
    rw [← orderOf_pos_iff, ← orderOf_pos_iff, h a]
    by_cases ha : 0 < orderOf a
    · exact Or.inl ⟨ha, ha, rfl⟩
    · exact Or.inr ⟨ha, ha⟩
  · intro n _
    refine ⟨fun a ha => (h a).trans ha, f.injective.injOn, fun b hb => ?_⟩
    obtain ⟨a, rfl⟩ := f.surjective b
    exact ⟨a, (h a).symm.trans hb, rfl⟩

/-- `a ^ k = 1` and `f a ^ k = 1` for the same integers `k`. -/
theorem zpow_eq_one_iff_map {G H : Type*} [Group G] [Group H] (f : G ≃* H) (a : G) (k : ℤ) :
    a ^ k = 1 ↔ f a ^ k = 1 := by
  rw [← map_zpow]
  constructor
  · intro h
    rw [h, map_one]
  · intro h
    exact f.injective (h.trans (map_one f).symm)

/-- Part 2 of Proof A: the vanishing exponents agree, and they determine the order. -/
theorem orders_by_exponents {G H : Type*} [Group G] [Group H] (f : G ≃* H) : PreservesOrders f := by
  refine preservesOrders_of_eq f fun a => orderOf_eq_orderOf_iff.mpr fun k => ?_
  have := zpow_eq_one_iff_map f a k
  rw [zpow_natCast, zpow_natCast] at this
  exact this.symm

/-- The image of an element of finite order has finite order, dividing the first one. -/
theorem image_order_dvd {G H : Type*} [Group G] [Group H] (f : G →* H) {a : G} (ha : IsOfFinOrder a) :
    IsOfFinOrder (f a) ∧ orderOf (f a) ∣ orderOf a := by
  have h : f a ^ orderOf a = 1 := by rw [← map_pow, pow_orderOf_eq_one, map_one]
  exact ⟨isOfFinOrder_iff_pow_eq_one.mpr ⟨_, ha.orderOf_pos, h⟩, orderOf_dvd_of_pow_eq_one h⟩

/-- `grp.homs.isomorphism-invariants.proof-divisibility-both-ways`. The order of an image divides the order,
for `f` and for its inverse; two numbers that divide each other are equal, and an infinite order cannot
become finite. -/
theorem orders_by_divisibility {G H : Type*} [Group G] [Group H] (f : G ≃* H) : PreservesOrders f := by
  have back {a : G} (h : IsOfFinOrder (f a)) : IsOfFinOrder a ∧ orderOf a ∣ orderOf (f a) := by
    have := image_order_dvd f.symm.toMonoidHom h
    rwa [show f.symm.toMonoidHom (f a) = a from f.symm_apply_apply a] at this
  refine preservesOrders_of_eq f fun a => ?_
  by_cases ha : IsOfFinOrder a
  · obtain ⟨h₁, h₂⟩ := image_order_dvd f.toMonoidHom ha
    exact Nat.dvd_antisymm h₂ (back h₁).2
  · have hb : ¬ IsOfFinOrder (f a) := fun h => ha (back h).1
    rw [orderOf_eq_zero ha, orderOf_eq_zero hb]

/-! ## The other invariants, in one direction -/

section Forward

variable {G H : Type*} [Group G] [Group H] (f : G ≃* H)

include f in
theorem abelian_forward (h : ∀ a b : G, a * b = b * a) : ∀ x y : H, x * y = y * x := by
  intro x y
  obtain ⟨a, rfl⟩ := f.surjective x
  obtain ⟨b, rfl⟩ := f.surjective y
  rw [← map_mul, h a b, map_mul]

theorem generator_forward {a : G} (h : zpowers a = ⊤) : zpowers (f a) = ⊤ := by
  refine eq_top_iff.mpr fun y _ => ?_
  obtain ⟨x, rfl⟩ := f.surjective y
  obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp (h ▸ mem_top x)
  exact mem_zpowers_iff.mpr ⟨k, (map_zpow f a k).symm⟩

include f in
theorem cyclic_forward (h : IsCyclic G) : IsCyclic H := by
  obtain ⟨a, ha⟩ := isCyclic_iff_exists_zpowers_eq_top.mp h
  exact isCyclic_iff_exists_zpowers_eq_top.mpr ⟨f a, generator_forward f ha⟩

theorem centre_forward {z : G} (hz : z ∈ center G) : f z ∈ center H := by
  rw [mem_center_iff] at hz ⊢
  intro y
  obtain ⟨g, rfl⟩ := f.surjective y
  rw [← map_mul, hz g, map_mul]

/-- The image `f(L)` of a subgroup, with the closure laws carried across. -/
def image (L : Subgroup G) : Subgroup H where
  carrier := f '' L
  one_mem' := ⟨1, L.one_mem, map_one f⟩
  mul_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, L.mul_mem ha hb, map_mul f a b⟩
  inv_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨a⁻¹, L.inv_mem ha, map_inv f a⟩

theorem image_back (L : Subgroup G) : image f.symm (image f L) = L := by
  refine SetLike.coe_injective ?_
  change f.symm '' (f '' (L : Set G)) = L
  rw [← Set.image_comp]
  simp

theorem image_forth (M : Subgroup H) : image f (image f.symm M) = M := image_back f.symm M

theorem image_bijective : Function.Bijective (image f) :=
  Function.bijective_iff_has_inverse.mpr ⟨image f.symm, image_back f, image_forth f⟩

/-- `f(aL) = f(a) f(L)`. -/
theorem image_coset (L : Subgroup G) (a : G) :
    f '' (a • (L : Set G)) = f a • (image f L : Set H) := by
  ext y
  constructor
  · rintro ⟨_, ⟨l, hl, rfl⟩, rfl⟩
    exact ⟨f l, ⟨l, hl, rfl⟩, (map_mul f a l).symm⟩
  · rintro ⟨_, ⟨l, hl, rfl⟩, rfl⟩
    exact ⟨a * l, ⟨l, hl, rfl⟩, map_mul f a l⟩

/-- Two elements lie in the same coset of `L` exactly when their images lie in the same coset of `f(L)`,
because `f` is injective on subsets. -/
theorem same_coset (L : Subgroup G) (a b : G) :
    (a : G ⧸ L) = b ↔ (f a : H ⧸ image f L) = f b := by
  rw [QuotientGroup.eq, QuotientGroup.eq, ← leftCoset_eq_iff, ← leftCoset_eq_iff, ← image_coset,
    ← image_coset]
  exact f.injective.image_injective.eq_iff.symm

/-- The rule `aL ↦ f(a) f(L)` is a bijection of coset spaces. -/
theorem coset_bijection (L : Subgroup G) :
    ∃ e : G ⧸ L ≃ H ⧸ image f L, ∀ a : G, e (a : G ⧸ L) = (f a : H ⧸ image f L) := by
  let φ : G ⧸ L → H ⧸ image f L := Quotient.lift (fun a : G => (f a : H ⧸ image f L)) fun a b h =>
    (same_coset f L a b).mp (Quotient.sound h)
  refine ⟨Equiv.ofBijective φ ⟨fun p q h => ?_, fun q => ?_⟩, fun _ => rfl⟩
  · obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective p
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q
    exact (same_coset f L a b).mpr h
  · obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q
    refine ⟨(f.symm h : G ⧸ L), ?_⟩
    change (f (f.symm h) : H ⧸ image f L) = h
    rw [f.apply_symm_apply]

theorem normal_forward {L : Subgroup G} (h : L.Normal) : (image f L).Normal where
  conj_mem := by
    rintro _ ⟨l, hl, rfl⟩ y
    obtain ⟨g, rfl⟩ := f.surjective y
    exact ⟨g * l * g⁻¹, h.conj_mem l hl g, by rw [map_mul, map_mul, map_inv]⟩

theorem normal_iff (L : Subgroup G) : (image f L).Normal ↔ L.Normal := by
  refine ⟨fun h => ?_, normal_forward f⟩
  have := normal_forward f.symm h
  rwa [image_back] at this

/-- The bijection `L → f(L)`. -/
noncomputable def subgroupEquiv : Subgroup G ≃ Subgroup H := Equiv.ofBijective _ (image_bijective f)

/-- `L` and `f(L)` have the same number of elements, because `f` is injective. -/
noncomputable def elementsEquiv (L : Subgroup G) : L ≃ image f L :=
  Equiv.Set.image f L f.injective

end Forward

/-- `grp.homs.isomorphism-invariants.proof-transport-each-property`. The six parts in the order of the prose;
sizes are compared by bijections, so that infinite groups, subgroups and indices are covered. -/
theorem isomorphism_invariants {G H : Type*} [Group G] [Group H] (f : G ≃* H) :
    (Nonempty (G ≃ H) ∧ Nat.card G = Nat.card H) ∧
    PreservesOrders f ∧
    (((∀ a b : G, a * b = b * a) ↔ ∀ x y : H, x * y = y * x) ∧ (IsCyclic G ↔ IsCyclic H) ∧
      ∀ a : G, zpowers a = ⊤ → zpowers (f a) = ⊤) ∧
    f '' (center G : Set G) = center H ∧
    ((∀ L : Subgroup G, ∃ M : Subgroup H, (M : Set H) = f '' (L : Set G) ∧
        (Nonempty (L ≃ M) ∧ Nat.card M = Nat.card L) ∧
        (Nonempty (G ⧸ L ≃ H ⧸ M) ∧ M.index = L.index) ∧ (M.Normal ↔ L.Normal)) ∧
      (∃ Φ : Subgroup G ≃ Subgroup H, ∀ L, (Φ L : Set H) = f '' (L : Set G)) ∧
      (∀ X : Type*, Nonempty ({L : Subgroup G // Nonempty (L ≃ X)} ≃
        {M : Subgroup H // Nonempty (M ≃ X)})) ∧
      ∀ n : ℕ, 0 < n → Nonempty ({L : Subgroup G // Nat.card L = n} ≃
        {M : Subgroup H // Nat.card M = n})) ∧
    f '' {x | ∃ g : G, x = g ^ 2} = {y | ∃ h : H, y = h ^ 2} := by
  refine ⟨⟨⟨f.toEquiv⟩, Nat.card_congr f.toEquiv⟩, orders_by_exponents f,
    ⟨⟨abelian_forward f, abelian_forward f.symm⟩, ⟨cyclic_forward f, cyclic_forward f.symm⟩,
      fun a => generator_forward f⟩, ?_, ⟨fun L => ?_, ⟨subgroupEquiv f, fun _ => rfl⟩, fun X => ?_,
      fun n _ => ?_⟩, ?_⟩
  · refine Set.Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact centre_forward f hz
    · exact ⟨f.symm y, centre_forward f.symm hy, f.apply_symm_apply y⟩
  · obtain ⟨e, -⟩ := coset_bijection f L
    exact ⟨image f L, rfl, ⟨⟨elementsEquiv f L⟩, (Nat.card_congr (elementsEquiv f L)).symm⟩,
      ⟨⟨e⟩, (Nat.card_congr e).symm⟩, normal_iff f L⟩
  · refine ⟨(subgroupEquiv f).subtypeEquiv fun L => ⟨?_, ?_⟩⟩
    · rintro ⟨e⟩
      exact ⟨(elementsEquiv f L).symm.trans e⟩
    · rintro ⟨e⟩
      exact ⟨(elementsEquiv f L).trans e⟩
  · refine ⟨(subgroupEquiv f).subtypeEquiv fun L => ?_⟩
    rw [Nat.card_congr (elementsEquiv f L)]
    rfl
  · ext y
    constructor
    · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
      exact ⟨f g, map_pow f g 2⟩
    · rintro ⟨h, rfl⟩
      obtain ⟨g, rfl⟩ := f.surjective h
      exact ⟨g ^ 2, ⟨g, rfl⟩, map_pow f g 2⟩

end Arche.Lessons.GroupProofs.Homomorphisms.InvariantsOfIsomorphisms

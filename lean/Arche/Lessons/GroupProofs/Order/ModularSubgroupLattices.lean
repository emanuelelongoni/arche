import Arche.Lessons.GroupProofs.Cosets.IndexTwoParityRule
import Arche.Lessons.GroupProofs.Order.NormalSubgroupLattice
import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.Order.Sublattice
import Mathlib.Order.ModularLattice
import Mathlib.Tactic

/-!
# Modular lattices, and lattices of permuting subgroups

The modular law, its behaviour under duality and for sublattices, and the theorem that a sublattice of
the lattice of subgroups whose members permute is modular: by Dedekind's law for every group, and by
the product formula for finite groups. The quaternion group of order eight is `QuaternionGroup 2`.
-/

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.Order.ModularSubgroupLattices

open scoped Pointwise
open NormalSubgroupLattice (join_eq_product normal_permutes)

/-- The modular law. -/
def IsModular (L : Type*) [Lattice L] : Prop :=
  ∀ x y z : L, x ≤ z → x ⊔ (y ⊓ z) = (x ⊔ y) ⊓ z

/-- The interval `[a, b]` as a sublattice. -/
def interval {L : Type*} [Lattice L] (a b : L) : Sublattice L where
  carrier := Set.Icc a b
  supClosed' _ hx _ hy := ⟨hx.1.trans le_sup_left, sup_le hx.2 hy.2⟩
  infClosed' _ hx _ hy := ⟨le_inf hx.1 hy.1, inf_le_left.trans hx.2⟩

/-- The normal subgroups as a sublattice of the lattice of subgroups. -/
def normalSubgroups (G : Type*) [Group G] : Sublattice (Subgroup G) where
  carrier := {H | H.Normal}
  supClosed' _ hM _ hN := NormalSubgroupLattice.join_normal hM hN
  infClosed' M hM N hN := by
    have hM' : M.Normal := hM
    have hN' : N.Normal := hN
    exact ⟨fun x hx g => ⟨hM'.conj_mem x hx.1 g, hN'.conj_mem x hx.2 g⟩⟩

theorem mem_normalSubgroups {G : Type*} [Group G] {H : Subgroup G} :
    H ∈ normalSubgroups G ↔ H.Normal := Iff.rfl

/-- Any two members of the set of subgroups permute. -/
def Permute {G : Type*} [Group G] (S : Set (Subgroup G)) : Prop :=
  ∀ H ∈ S, ∀ K ∈ S, (H : Set G) * K = (K : Set G) * H

/-! ## Statements 1 and 2 -/

/-- One inequality of the modular law holds in every lattice. -/
theorem modular_inequality {L : Type*} [Lattice L] (x y z : L) (h : x ≤ z) :
    x ⊔ (y ⊓ z) ≤ (x ⊔ y) ⊓ z :=
  sup_le (le_inf le_sup_left h) (inf_le_inf_right z le_sup_right)

theorem modular_iff_reverse (L : Type*) [Lattice L] :
    IsModular L ↔ ∀ x y z : L, x ≤ z → (x ⊔ y) ⊓ z ≤ x ⊔ (y ⊓ z) :=
  ⟨fun h x y z hxz => (h x y z hxz).ge,
    fun h x y z hxz => le_antisymm (modular_inequality x y z hxz) (h x y z hxz)⟩

/-- In the dual the two operations are exchanged and the law reads the same after renaming. -/
theorem modular_dual {L : Type*} [Lattice L] (h : IsModular L) : IsModular Lᵒᵈ := by
  intro x y z hxz
  change OrderDual.ofDual x ⊓ (OrderDual.ofDual y ⊔ OrderDual.ofDual z) =
    (OrderDual.ofDual x ⊓ OrderDual.ofDual y) ⊔ OrderDual.ofDual z
  have := h (OrderDual.ofDual z) (OrderDual.ofDual y) (OrderDual.ofDual x) hxz
  rw [inf_comm, sup_comm (OrderDual.ofDual y), ← this, sup_comm, inf_comm (OrderDual.ofDual y)]

theorem modular_iff_dual (L : Type*) [Lattice L] : IsModular L ↔ IsModular Lᵒᵈ :=
  ⟨modular_dual, fun h => modular_dual (L := Lᵒᵈ) h⟩

/-- Each instance of the law in a sublattice is an instance in the lattice. -/
theorem modular_sublattice {L : Type*} [Lattice L] (h : IsModular L) (K : Sublattice L) :
    IsModular K := fun x y z hxz => Subtype.ext (h x y z hxz)

/-! ## Statement 3 by Dedekind's law -/

variable {G : Type*} [Group G]

/-- Dedekind's law, by following one element. -/
theorem dedekind (H K L : Subgroup G) (hHL : H ≤ L) :
    (H : Set G) * ((K ⊓ L : Subgroup G) : Set G) = ((H : Set G) * K) ∩ L := by
  ext x
  constructor
  · rintro ⟨h, hh, k, hk, rfl⟩
    exact ⟨⟨h, hh, k, hk.1, rfl⟩, L.mul_mem (hHL hh) hk.2⟩
  · rintro ⟨⟨h, hh, k, hk, rfl⟩, hx⟩
    refine ⟨h, hh, k, ⟨hk, ?_⟩, rfl⟩
    have : h⁻¹ * (h * k) ∈ L := L.mul_mem (L.inv_mem (hHL hh)) hx
    rwa [inv_mul_cancel_left] at this

/-- In a sublattice of permuting subgroups both sides of the modular law are products, and they agree
by Dedekind's law. -/
theorem modular_of_permute (S : Sublattice (Subgroup G)) (hS : Permute (S : Set (Subgroup G))) :
    IsModular S := by
  rintro ⟨H, hH⟩ ⟨K, hK⟩ ⟨L, hL⟩ hHL
  refine Subtype.ext (SetLike.coe_injective ?_)
  have hKL : K ⊓ L ∈ S := S.infClosed' hK hL
  change ((H ⊔ (K ⊓ L) : Subgroup G) : Set G) = ((H ⊔ K : Subgroup G) : Set G) ∩ L
  rw [join_eq_product _ _ (hS H hH _ hKL), join_eq_product _ _ (hS H hH K hK), dedekind H K L hHL]

theorem normal_modular (G : Type*) [Group G] : IsModular (normalSubgroups G) :=
  modular_of_permute _ fun M _ N hN => normal_permutes M N (mem_normalSubgroups.1 hN)

/-- If every subgroup is normal, the lattice of all subgroups is the lattice of normal subgroups. -/
theorem all_modular_of_normal (h : ∀ H : Subgroup G, H.Normal) : IsModular (Subgroup G) :=
  fun H K L hHL => congrArg Subtype.val
    (normal_modular G ⟨H, mem_normalSubgroups.2 (h H)⟩ ⟨K, mem_normalSubgroups.2 (h K)⟩
      ⟨L, mem_normalSubgroups.2 (h L)⟩ hHL)

/-- The cited theorem on the quaternion group: each conjugate of `x` is `x` or its inverse, so every
subgroup is normal. -/
theorem quaternion_normal (H : Subgroup (QuaternionGroup 2)) : H.Normal := by
  have key : ∀ g x : QuaternionGroup 2, g * x * g⁻¹ = x ∨ g * x * g⁻¹ = x⁻¹ := by decide
  refine ⟨fun x hx g => ?_⟩
  rcases key g x with h | h
  · rw [h]
    exact hx
  · rw [h]
    exact H.inv_mem hx

/-- `grp.order.modular-lattice.proof-dedekind-law-for-products`. The three statements of the theorem
on modular lattices, and the reading of the law for subgroups of which the first two permute. -/
theorem modular_lattices :
    -- 1
    (∀ (L : Type*) [Lattice L], (∀ x y z : L, x ≤ z → x ⊔ (y ⊓ z) ≤ (x ⊔ y) ⊓ z) ∧
      (IsModular L ↔ ∀ x y z : L, x ≤ z → (x ⊔ y) ⊓ z ≤ x ⊔ (y ⊓ z))) ∧
    -- 2
    (∀ (L : Type*) [Lattice L], (IsModular L ↔ IsModular Lᵒᵈ) ∧
      (IsModular L → (∀ K : Sublattice L, IsModular K) ∧ ∀ a b : L, IsModular (interval a b))) ∧
    -- 3
    (∀ (G : Type*) [Group G],
      (∀ S : Sublattice (Subgroup G), Permute (S : Set (Subgroup G)) →
        (∀ H ∈ S, ∀ K ∈ S, ((H ⊔ K : Subgroup G) : Set G) = (H : Set G) * K) ∧ IsModular S) ∧
      IsModular (normalSubgroups G) ∧
      ((∀ H : Subgroup G, H.Normal) → IsModular (Subgroup G)) ∧
      ((∀ a b : G, a * b = b * a) → IsModular (Subgroup G)) ∧
      (∀ H K L : Subgroup G, H ≤ L → (H : Set G) * K = (K : Set G) * H →
        Subgroup.closure ((H : Set G) ∪ (K ⊓ L : Subgroup G)) =
          Subgroup.closure ((H : Set G) ∪ K) ⊓ L)) ∧
    IsModular (Subgroup (QuaternionGroup 2)) := by
  refine ⟨fun L _ => ⟨modular_inequality, modular_iff_reverse L⟩,
    fun L _ => ⟨modular_iff_dual L, fun h => ⟨modular_sublattice h, fun a b =>
      modular_sublattice h (interval a b)⟩⟩,
    fun G _ => ⟨fun S hS => ⟨fun H hH K hK => join_eq_product H K (hS H hH K hK),
      modular_of_permute S hS⟩, normal_modular G, all_modular_of_normal, fun hab => ?_, ?_⟩,
    all_modular_of_normal quaternion_normal⟩
  · refine all_modular_of_normal fun H => ⟨fun x hx g => ?_⟩
    rwa [hab g x, mul_inv_cancel_right]
  · intro H K L hHL hHK
    rw [← Subgroup.sup_eq_closure, ← Subgroup.sup_eq_closure]
    refine le_antisymm (modular_inequality H K L hHL) fun x hx => ?_
    have hx' : x ∈ ((H : Set G) * K) ∩ L := ⟨join_eq_product H K hHK ▸ hx.1, hx.2⟩
    rw [← dedekind H K L hHL] at hx'
    obtain ⟨h, hh, k, hk, rfl⟩ := hx'
    exact (H ⊔ K ⊓ L).mul_mem ((le_sup_left : H ≤ _) hh) ((le_sup_right : K ⊓ L ≤ _) hk)

/-! ## Finite groups, by the product formula -/

/-- `grp.order.modular-lattice.proof-count-with-the-product-formula`. In a finite group, a sublattice
of permuting subgroups is modular. The two sides `A ≤ B` of the law have the same intersection with
`K` and the same product with `K`, so the product formula gives them the same order. -/
theorem modular_finite (G : Type*) [Group G] [Finite G] (S : Sublattice (Subgroup G))
    (hS : Permute (S : Set (Subgroup G))) : IsModular S := by
  rintro ⟨H, hH⟩ ⟨K, hK⟩ ⟨L, hL⟩ hHL
  replace hHL : H ≤ L := hHL
  have hKL : K ⊓ L ∈ S := S.infClosed' hK hL
  let A : Subgroup G := H ⊔ (K ⊓ L)
  let B : Subgroup G := (H ⊔ K) ⊓ L
  refine Subtype.ext (show A = B from ?_)
  have hA : (A : Set G) = (H : Set G) * ((K ⊓ L : Subgroup G) : Set G) :=
    join_eq_product _ _ (hS H hH _ hKL)
  have hB : (B : Set G) = ((H : Set G) * K) ∩ L := by
    change ((H ⊔ K : Subgroup G) : Set G) ∩ L = _
    rw [join_eq_product _ _ (hS H hH K hK)]
  have hAB : A ≤ B := modular_inequality H K L hHL
  -- the intersections with `K`
  have h1 : K ⊓ L ≤ A ⊓ K := le_inf le_sup_right inf_le_left
  have h2 : A ⊓ K ≤ B ⊓ K := inf_le_inf_right K hAB
  have h3 : B ⊓ K ≤ K ⊓ L := le_inf inf_le_right (inf_le_left.trans inf_le_right)
  have hinf : A ⊓ K = B ⊓ K := le_antisymm h2 (h3.trans h1)
  -- the products with `K`
  have hKK : (K : Set G) * K = K := coe_mul_coe K
  have hKLK : ((K ⊓ L : Subgroup G) : Set G) * K = K := by
    refine Set.Subset.antisymm ?_ fun k hk => ⟨1, (K ⊓ L).one_mem, k, hk, one_mul k⟩
    rintro _ ⟨x, hx, k, hk, rfl⟩
    exact K.mul_mem hx.1 hk
  have hAK : (A : Set G) * K = (H : Set G) * K := by rw [hA, mul_assoc, hKLK]
  have hBK : (B : Set G) * K = (H : Set G) * K := by
    refine Set.Subset.antisymm ?_ (hAK ▸ Set.mul_subset_mul_right hAB)
    calc (B : Set G) * K ⊆ (H : Set G) * K * K :=
          Set.mul_subset_mul_right (hB ▸ Set.inter_subset_left)
      _ = (H : Set G) * K := by rw [mul_assoc, hKK]
  -- the product formula
  have hcard : Nat.card A = Nat.card B := by
    have e1 := Cosets.IndexTwoParityRule.product_formula A K
    have e2 := Cosets.IndexTwoParityRule.product_formula B K
    rw [hAK, hinf] at e1
    rw [hBK] at e2
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (e1.trans e2.symm)
  exact Subgroup.eq_of_le_of_card_ge hAB hcard.ge

end Arche.Lessons.GroupProofs.Order.ModularSubgroupLattices

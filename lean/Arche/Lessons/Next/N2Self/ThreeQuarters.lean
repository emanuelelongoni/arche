import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Tactic

/-!
# An automorphism that inverts more than three quarters of the elements
-/

namespace Arche.Lessons.Next.N2Self.ThreeQuarters

open Subgroup

variable {G : Type*} [Group G]

/-- The set `S` of the elements that `f` inverts. -/
def S (f : MulAut G) : Set G := {x | f x = x⁻¹}

/-- By Lagrange's theorem a subgroup with more than half of the elements is the whole group. -/
theorem eq_top_of_half [Finite G] (H : Subgroup G) (h : Nat.card G < 2 * Nat.card H) : H = ⊤ := by
  have hl := H.card_mul_index
  have hG : 0 < Nat.card G := Nat.card_pos
  rw [← index_eq_one]
  have h0 : H.index ≠ 0 := fun h0 => by rw [h0] at hl; omega
  by_contra h1
  have h2 : 2 ≤ H.index := by omega
  have := Nat.mul_le_mul_left (Nat.card H) h2
  omega

/-- Two sets with more than three quarters of the elements have more than half in common. -/
theorem overlap {G : Type*} [Finite G] (T U : Set G) (hT : 3 * Nat.card G < 4 * T.ncard)
    (hU : 3 * Nat.card G < 4 * U.ncard) : Nat.card G < 2 * (T ∩ U).ncard := by
  have h1 := Set.ncard_union_add_ncard_inter T U
  have h2 : (T ∪ U).ncard ≤ Nat.card G := Set.ncard_le_card _
  omega

/-- Step 1. Every element of `S` is central. -/
theorem step1 [Finite G] (f : MulAut G) (h : 3 * Nat.card G < 4 * (S f).ncard) (x : G)
    (hx : x ∈ S f) : x ∈ center G := by
  -- `x⁻¹S` has as many elements as `S`
  have hcard : ((fun s => x⁻¹ * s) '' S f).ncard = (S f).ncard :=
    Set.ncard_image_of_injective _ (mul_right_injective x⁻¹)
  have hhalf := overlap (S f) ((fun s => x⁻¹ * s) '' S f) h (by rw [hcard]; exact h)
  -- the common elements commute with `x`
  have hsub : S f ∩ (fun s => x⁻¹ * s) '' S f ⊆ (centralizer {x} : Subgroup G) := by
    rintro y ⟨hy, s, hs, hsy⟩
    have hxy : x * y ∈ S f := by
      have : x * y = s := by rw [← hsy]; exact mul_inv_cancel_left x s
      rwa [this]
    have e : y⁻¹ * x⁻¹ = x⁻¹ * y⁻¹ := by
      calc y⁻¹ * x⁻¹ = (x * y)⁻¹ := (mul_inv_rev x y).symm
        _ = f (x * y) := (show f (x * y) = (x * y)⁻¹ from hxy).symm
        _ = f x * f y := map_mul f x y
        _ = x⁻¹ * y⁻¹ := by rw [show f x = x⁻¹ from hx, show f y = y⁻¹ from hy]
    have e' : x * y = y * x := by
      have := congrArg (·⁻¹) e
      simpa only [mul_inv_rev, inv_inv] using this
    exact mem_centralizer_singleton_iff.mpr e'.symm
  have hC : Nat.card G < 2 * Nat.card (centralizer {x} : Subgroup G) := by
    have h3 : (S f ∩ (fun s => x⁻¹ * s) '' S f).ncard ≤
        ((centralizer {x} : Subgroup G) : Set G).ncard := Set.ncard_le_ncard hsub
    have h4 : ((centralizer {x} : Subgroup G) : Set G).ncard =
        Nat.card (centralizer {x} : Subgroup G) := rfl
    omega
  have htop := eq_top_of_half _ hC
  rw [mem_center_iff]
  intro y
  exact mem_centralizer_singleton_iff.mp (htop ▸ mem_top y : y ∈ centralizer {x})

/-- Step 2, first half. The group is abelian. -/
theorem abelian [Finite G] (f : MulAut G) (h : 3 * Nat.card G < 4 * (S f).ncard) (x y : G) :
    x * y = y * x := by
  have h1 : (S f).ncard ≤ ((center G : Subgroup G) : Set G).ncard :=
    Set.ncard_le_ncard fun x hx => step1 f h x hx
  have h2 : ((center G : Subgroup G) : Set G).ncard = Nat.card (center G) := rfl
  have htop : center G = ⊤ := eq_top_of_half _ (by omega)
  exact (mem_center_iff.mp (htop ▸ mem_top x : x ∈ center G) y).symm

/-- Step 2, second half. In an abelian group `S` is a subgroup. -/
def subgroupS (f : MulAut G) (hab : ∀ x y : G, x * y = y * x) : Subgroup G where
  carrier := S f
  one_mem' := by simp [S]
  mul_mem' {x y} hx hy := by
    change f (x * y) = (x * y)⁻¹
    rw [map_mul, show f x = x⁻¹ from hx, show f y = y⁻¹ from hy, hab x y, mul_inv_rev]
  inv_mem' {x} hx := by
    change f x⁻¹ = x⁻¹⁻¹
    rw [map_inv, show f x = x⁻¹ from hx]

/-- In the group of the square the identity inverts six of the eight elements. -/
theorem square : Nat.card (DihedralGroup 4) = 8 ∧ (S (1 : MulAut (DihedralGroup 4))).ncard = 6 ∧
    ¬ ∀ x y : DihedralGroup 4, x * y = y * x := by
  refine ⟨by simp [Nat.card_eq_fintype_card, DihedralGroup.card], ?_, by decide⟩
  have : S (1 : MulAut (DihedralGroup 4)) =
      ((Finset.univ.filter fun x : DihedralGroup 4 => x = x⁻¹ : Finset _) : Set _) := by
    ext x
    simp [S]
  rw [this, Set.ncard_coe_finset]
  decide

/-- Certifies `grp.self.three-quarters.proof`. If an automorphism `f` of a finite group inverts more
than three quarters of the elements, then the group is abelian and `f` inverts every element. Exactly
three quarters are not enough: in the group of the square, which has eight elements and is not abelian,
the identity inverts exactly six. -/
theorem threeQuarters :
    (∀ (G : Type*) [Group G] [Finite G] (f : MulAut G),
      3 * Nat.card G < 4 * {x : G | f x = x⁻¹}.ncard →
        (∀ x y : G, x * y = y * x) ∧ ∀ x : G, f x = x⁻¹) ∧
    (Nat.card (DihedralGroup 4) = 8 ∧
      {x : DihedralGroup 4 | (1 : MulAut (DihedralGroup 4)) x = x⁻¹}.ncard = 6 ∧
      ¬ ∀ x y : DihedralGroup 4, x * y = y * x) := by
  refine ⟨fun G _ _ f h => ?_, square⟩
  have hab := abelian f h
  refine ⟨hab, fun x => ?_⟩
  have hc : Nat.card (subgroupS f hab) = (S f).ncard := rfl
  have h' : 3 * Nat.card G < 4 * (S f).ncard := h
  have htop : subgroupS f hab = ⊤ := eq_top_of_half _ (by omega)
  exact (htop ▸ mem_top x : x ∈ subgroupS f hab)

end Arche.Lessons.Next.N2Self.ThreeQuarters

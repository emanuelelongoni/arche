import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.Scalar
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic

set_option autoImplicit false

open Pointwise

namespace Arche.Developments.LagrangeEqualCosets.Check01

/-!
Certificate for the check `dev.grp.cosets.lagrange.equal-cosets.check-01`.

For three pairs `(G, H)` it certifies the number of distinct left cosets of `H` in `G` and the
number of elements of each coset: `H = ⟨4⟩` in `ZMod 12` (4 cosets of 3 elements), `H = A₃` in
`S₃ = Equiv.Perm (Fin 3)` (2 cosets of 3 elements) and `H = ⊥` in `S₃` (6 cosets of 1 element).
Left cosets are the pointwise translates `g • (H : Set G)` (`g +ᵥ (H : Set G)` additively).
-/

/-- Left cosets `g • H` and `g' • H` are equal iff `g⁻¹ * g' ∈ H`. -/
theorem coset_eq_iff {G : Type} [Group G] (H : Subgroup G) (g g' : G) :
    g • (H : Set G) = g' • (H : Set G) ↔ g⁻¹ * g' ∈ H := by
  constructor
  · intro e
    have : g' ∈ g • (H : Set G) := by
      rw [e]; exact ⟨1, H.one_mem, by simp⟩
    obtain ⟨k, hk, rfl⟩ := this
    simpa using hk
  · intro m
    ext x
    simp only [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul, SetLike.mem_coe]
    constructor
    · intro hx
      have := H.mul_mem (H.inv_mem m) hx
      simpa [mul_assoc] using this
    · intro hx
      have := H.mul_mem m hx
      simpa [mul_assoc] using this

/-- Additive version of `coset_eq_iff`. -/
theorem add_coset_eq_iff {G : Type} [AddGroup G] (H : AddSubgroup G) (g g' : G) :
    g +ᵥ (H : Set G) = g' +ᵥ (H : Set G) ↔ -g + g' ∈ H := by
  constructor
  · intro e
    have : g' ∈ g +ᵥ (H : Set G) := by
      rw [e]; exact ⟨0, H.zero_mem, by simp⟩
    obtain ⟨k, hk, rfl⟩ := this
    simpa using hk
  · intro m
    ext x
    simp only [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, SetLike.mem_coe]
    constructor
    · intro hx
      have := H.add_mem (H.neg_mem m) hx
      simpa [add_assoc] using this
    · intro hx
      have := H.add_mem m hx
      simpa [add_assoc] using this

/-- The number of distinct left cosets is the index. -/
theorem card_range {G : Type} [Group G] (H : Subgroup G) :
    Nat.card (Set.range (fun g : G => g • (H : Set G))) = H.index := by
  classical
  let f : G → Set G := fun g => g • (H : Set G)
  let q : G ⧸ H → Set G := Quotient.lift f (fun a b hab => by
    exact (coset_eq_iff H a b).2 (QuotientGroup.leftRel_apply.1 hab))
  have hq : Function.Injective q := by
    intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro a b e
    exact Quotient.sound (QuotientGroup.leftRel_apply.2 ((coset_eq_iff H a b).1 e))
  have hr : Set.range q = Set.range f := by
    ext s; constructor
    · rintro ⟨a, rfl⟩; exact Quotient.inductionOn a (fun a => ⟨a, rfl⟩)
    · rintro ⟨a, rfl⟩; exact ⟨(a : G ⧸ H), rfl⟩
  rw [← hr, Nat.card_range_of_injective hq, Subgroup.index]

/-- Additive version of `card_range`. -/
theorem add_card_range {G : Type} [AddGroup G] (H : AddSubgroup G) :
    Nat.card (Set.range (fun g : G => g +ᵥ (H : Set G))) = H.index := by
  classical
  let f : G → Set G := fun g => g +ᵥ (H : Set G)
  let q : G ⧸ H → Set G := Quotient.lift f (fun a b hab => by
    exact (add_coset_eq_iff H a b).2 (QuotientAddGroup.leftRel_apply.1 hab))
  have hq : Function.Injective q := by
    intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro a b e
    exact Quotient.sound (QuotientAddGroup.leftRel_apply.2 ((add_coset_eq_iff H a b).1 e))
  have hr : Set.range q = Set.range f := by
    ext s; constructor
    · rintro ⟨a, rfl⟩; exact Quotient.inductionOn a (fun a => ⟨a, rfl⟩)
    · rintro ⟨a, rfl⟩; exact ⟨(a : G ⧸ H), rfl⟩
  rw [← hr, Nat.card_range_of_injective hq, AddSubgroup.index]

/-- Every left coset has as many elements as `H`. -/
theorem ncard_coset {G : Type} [Group G] (H : Subgroup G) (g : G) :
    (g • (H : Set G)).ncard = Nat.card H := by
  have : g • (H : Set G) = (fun x => g * x) '' (H : Set G) := rfl
  rw [this, Set.ncard_image_of_injective _ (mul_right_injective g), ← Nat.card_coe_set_eq]
  rfl

/-- Additive version of `ncard_coset`. -/
theorem add_ncard_coset {G : Type} [AddGroup G] (H : AddSubgroup G) (g : G) :
    (g +ᵥ (H : Set G)).ncard = Nat.card H := by
  have : g +ᵥ (H : Set G) = (fun x => g + x) '' (H : Set G) := rfl
  rw [this, Set.ncard_image_of_injective _ (add_right_injective g), ← Nat.card_coe_set_eq]
  rfl

/-- Members of `⟨4⟩ ≤ ZMod 12`. -/
theorem mem_Z12 (x : ZMod 12) :
    x ∈ AddSubgroup.zmultiples (4 : ZMod 12) ↔ x = 0 ∨ x = 4 ∨ x = 8 := by
  rw [AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨k, rfl⟩
    rw [zsmul_eq_mul]
    generalize (k : ZMod 12) = c
    revert c; decide
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨2, by decide⟩

/-- Members of `A₃`. -/
theorem mem_A3 (x : Equiv.Perm (Fin 3)) :
    x ∈ alternatingGroup (Fin 3) ↔ x = 1 ∨ x = finRotate 3 ∨ x = (finRotate 3)⁻¹ := by
  rw [Equiv.Perm.mem_alternatingGroup]
  revert x; decide

/-- `⟨4⟩ ≤ ZMod 12` has three elements. -/
theorem card_Z12 : Nat.card (AddSubgroup.zmultiples (4 : ZMod 12)) = 3 := by
  have hs : ((AddSubgroup.zmultiples (4 : ZMod 12) : AddSubgroup (ZMod 12)) : Set (ZMod 12)) =
      ((({0, 4, 8} : Finset (ZMod 12))) : Set (ZMod 12)) := by
    ext x; simp only [SetLike.mem_coe, mem_Z12]; simp
  show Nat.card ((AddSubgroup.zmultiples (4 : ZMod 12) : AddSubgroup (ZMod 12)) : Set (ZMod 12)) = 3
  rw [hs, Nat.card_coe_set_eq, Set.ncard_coe_finset]; decide

/-- `A₃` has three elements. -/
theorem card_A3 : Nat.card (alternatingGroup (Fin 3)) = 3 := by
  have hs : ((alternatingGroup (Fin 3) : Subgroup (Equiv.Perm (Fin 3))) :
      Set (Equiv.Perm (Fin 3))) =
      ((({1, finRotate 3, (finRotate 3)⁻¹} : Finset (Equiv.Perm (Fin 3)))) :
        Set (Equiv.Perm (Fin 3))) := by
    ext x; simp only [SetLike.mem_coe, mem_A3]; simp
  show Nat.card ((alternatingGroup (Fin 3) : Subgroup (Equiv.Perm (Fin 3))) :
      Set (Equiv.Perm (Fin 3))) = 3
  rw [hs, Nat.card_coe_set_eq, Set.ncard_coe_finset]; decide

/-- `S₃` has six elements. -/
theorem card_perm : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
  simp [Nat.card_eq_fintype_card, Fintype.card_perm, Nat.factorial]

/-- The full certificate: parts (a), (b), (c) of the check. -/
theorem certificate :
    ((∀ x : ZMod 12, x ∈ AddSubgroup.zmultiples (4 : ZMod 12) ↔ x = 0 ∨ x = 4 ∨ x = 8) ∧
      Nat.card (Set.range (fun g : ZMod 12 =>
        g +ᵥ ((AddSubgroup.zmultiples (4 : ZMod 12) : AddSubgroup (ZMod 12)) : Set (ZMod 12)))) = 4 ∧
      ∀ g : ZMod 12,
        (g +ᵥ ((AddSubgroup.zmultiples (4 : ZMod 12) : AddSubgroup (ZMod 12)) :
          Set (ZMod 12))).ncard = 3) ∧
    ((∀ x : Equiv.Perm (Fin 3),
        x ∈ alternatingGroup (Fin 3) ↔ x = 1 ∨ x = finRotate 3 ∨ x = (finRotate 3)⁻¹) ∧
      Nat.card (Set.range (fun g : Equiv.Perm (Fin 3) =>
        g • ((alternatingGroup (Fin 3) : Subgroup (Equiv.Perm (Fin 3))) :
          Set (Equiv.Perm (Fin 3))))) = 2 ∧
      ∀ g : Equiv.Perm (Fin 3),
        (g • ((alternatingGroup (Fin 3) : Subgroup (Equiv.Perm (Fin 3))) :
          Set (Equiv.Perm (Fin 3)))).ncard = 3) ∧
    (Nat.card (Set.range (fun g : Equiv.Perm (Fin 3) =>
        g • (((⊥ : Subgroup (Equiv.Perm (Fin 3)))) : Set (Equiv.Perm (Fin 3))))) = 6 ∧
      ∀ g : Equiv.Perm (Fin 3),
        (g • (((⊥ : Subgroup (Equiv.Perm (Fin 3)))) : Set (Equiv.Perm (Fin 3)))).ncard = 1) := by
  refine ⟨⟨mem_Z12, ?_, fun g => ?_⟩, ⟨mem_A3, ?_, fun g => ?_⟩, ⟨?_, fun g => ?_⟩⟩
  · rw [add_card_range]
    have h := (AddSubgroup.zmultiples (4 : ZMod 12)).index_mul_card
    rw [card_Z12, Nat.card_zmod] at h
    omega
  · rw [add_ncard_coset, card_Z12]
  · rw [card_range]
    have h := (alternatingGroup (Fin 3)).index_mul_card
    rw [card_A3, card_perm] at h
    omega
  · rw [ncard_coset, card_A3]
  · rw [card_range, Subgroup.index_bot, card_perm]
  · rw [ncard_coset, Subgroup.card_bot]

end Arche.Developments.LagrangeEqualCosets.Check01

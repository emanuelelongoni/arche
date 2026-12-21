import Arche.Lessons.Cosets.SubgroupProducts

set_option autoImplicit false

open Pointwise

namespace Arche.Developments.ProductFormulaSize.Check07

/-!
Certificate for the check `dev.grp.cosets.product-formula.size.check-07`.

Claims:
1. If `|G| = 30`, `H ≤ G` has order `6` and `K ≤ G` has order `10`, then `|H ∩ K| = 2`.
2. Under the same hypotheses `|HK| = 30` and `HK = G`.
3. The question is not vacuous: in `DihedralGroup 15` there are subgroups `H`, `K` of orders
   `6` and `10` whose intersection is exactly `{1, sr 0}`.
-/

open Arche.Lessons.Cosets.SubgroupProducts

theorem intersection_card {G : Type} [Group G] (hG : Nat.card G = 30)
    (H K : Subgroup G) (hH : Nat.card H = 6) (hK : Nat.card K = 10) :
    Nat.card (H ⊓ K : Subgroup G) = 2 := by
  have hfin : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have low := (intersectionLowerBoundByFitsInGroup H K).1
  have d1 : Nat.card (H ⊓ K : Subgroup G) ∣ Nat.card H :=
    Subgroup.card_dvd_of_le inf_le_left
  have d2 : Nat.card (H ⊓ K : Subgroup G) ∣ Nat.card K :=
    Subgroup.card_dvd_of_le inf_le_right
  rw [hH, hK, hG] at *
  generalize Nat.card (H ⊓ K : Subgroup G) = c at *
  have : c ∣ 2 := by
    have := Nat.dvd_gcd d1 d2
    simpa using this
  have := Nat.le_of_dvd (by norm_num) this
  omega

theorem product_size {G : Type} [Group G] (hG : Nat.card G = 30)
    (H K : Subgroup G) (hH : Nat.card H = 6) (hK : Nat.card K = 10) :
    ((H : Set G) * (K : Set G)).ncard = 30 ∧ (H : Set G) * (K : Set G) = Set.univ := by
  have hfin : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have c := intersection_card hG H K hH hK
  constructor
  · have := (productCountByCosets H K).1
    rw [c, hH, hK] at this
    omega
  · rw [factorisationIffCount]
    rw [c, hH, hK, hG]

/-- Membership predicate for the subgroup of `DihedralGroup 15` with `5 ∣ i`. -/
def P5 : DihedralGroup 15 → Prop
  | .r i => 5 ∣ i.val
  | .sr i => 5 ∣ i.val

/-- Membership predicate for the subgroup of `DihedralGroup 15` with `3 ∣ i`. -/
def P3 : DihedralGroup 15 → Prop
  | .r i => 3 ∣ i.val
  | .sr i => 3 ∣ i.val

instance : DecidablePred P5 := fun g => by cases g <;> unfold P5 <;> infer_instance
instance : DecidablePred P3 := fun g => by cases g <;> unfold P3 <;> infer_instance

def H5 : Subgroup (DihedralGroup 15) where
  carrier := {g | P5 g}
  one_mem' := by decide
  mul_mem' := by
    intro a b ha hb
    revert a b
    decide +kernel
  inv_mem' := by
    intro a ha
    revert a
    decide +kernel

def K3 : Subgroup (DihedralGroup 15) where
  carrier := {g | P3 g}
  one_mem' := by decide
  mul_mem' := by
    intro a b ha hb
    revert a b
    decide +kernel
  inv_mem' := by
    intro a ha
    revert a
    decide +kernel

theorem H5_card : Nat.card H5 = 6 := by
  have e : Nat.card H5 = Nat.card {g : DihedralGroup 15 // P5 g} := rfl
  rw [e, Nat.card_eq_fintype_card]
  show Fintype.card {g : DihedralGroup 15 // P5 g} = 6
  decide +kernel

theorem K3_card : Nat.card K3 = 10 := by
  have e : Nat.card K3 = Nat.card {g : DihedralGroup 15 // P3 g} := rfl
  rw [e, Nat.card_eq_fintype_card]
  show Fintype.card {g : DihedralGroup 15 // P3 g} = 10
  decide +kernel

theorem inf_carrier : ((H5 ⊓ K3 : Subgroup (DihedralGroup 15)) : Set (DihedralGroup 15)) =
    {1, DihedralGroup.sr 0} := by
  ext g
  have key : ∀ g : DihedralGroup 15, (P5 g ∧ P3 g) ↔ (g = 1 ∨ g = DihedralGroup.sr 0) := by
    decide +kernel
  exact key g

theorem inf_card : Nat.card (H5 ⊓ K3 : Subgroup (DihedralGroup 15)) = 2 := by
  have : Nat.card (H5 ⊓ K3 : Subgroup (DihedralGroup 15)) =
      Nat.card (({1, DihedralGroup.sr 0} : Set (DihedralGroup 15))) := by
    rw [← inf_carrier]; rfl
  rw [this, Nat.card_coe_set_eq, Set.ncard_pair]
  decide

theorem certificate :
    (∀ (G : Type) [Group G], Nat.card G = 30 →
      ∀ H K : Subgroup G, Nat.card H = 6 → Nat.card K = 10 →
        Nat.card (H ⊓ K : Subgroup G) = 2) ∧
    (∀ (G : Type) [Group G], Nat.card G = 30 →
      ∀ H K : Subgroup G, Nat.card H = 6 → Nat.card K = 10 →
        ((H : Set G) * (K : Set G)).ncard = 30 ∧ (H : Set G) * (K : Set G) = Set.univ) ∧
    (Nat.card (DihedralGroup 15) = 30 ∧
      ∃ H K : Subgroup (DihedralGroup 15), Nat.card H = 6 ∧ Nat.card K = 10 ∧
        ((H ⊓ K : Subgroup (DihedralGroup 15)) : Set (DihedralGroup 15)) =
          {1, DihedralGroup.sr 0} ∧
        Nat.card (H ⊓ K : Subgroup (DihedralGroup 15)) = 2) :=
  ⟨fun G _ hG H K hH hK => intersection_card hG H K hH hK,
   fun G _ hG H K hH hK => product_size hG H K hH hK,
   ⟨by rw [DihedralGroup.nat_card],
    H5, K3, H5_card, K3_card, inf_carrier, inf_card⟩⟩

end Arche.Developments.ProductFormulaSize.Check07

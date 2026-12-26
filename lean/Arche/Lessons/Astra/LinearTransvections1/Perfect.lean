import Arche.Lessons.Astra.LinearTransvections1.Generate
import Arche.Lessons.Astra.LinearTransvections1.Relations
import Arche.Lessons.First.W3Natural.Groups
import Arche.Lessons.CertFour.LinIwasawa.SmallFields

namespace Arche.Lessons.Astra.LinearTransvections1.Perfect
open Matrix Relations
open Matrix.SpecialLinearGroup (toGL)
open Arche.Lessons.CertFour.LinIwasawa
open scoped MatrixGroups commutatorElement

variable {F : Type*} [Field F] {n : ℕ}

private lemma sufficient (H : Subgroup SL(n+1,F))
    (h : ∀ (i j : Fin (n+1)) (e : i ≠ j) (a : F), E e a ∈ H) : H = ⊤ := by
  apply top_unique
  rw [← (Generate.byRows n F).1.1, Subgroup.closure_le]
  rintro _ ⟨⟨i,j,e,a⟩,rfl⟩
  exact h i j e a

private lemma derived (x y : SL(n,F)) : ⁅x,y⁆ ∈ commutator SL(n,F) :=
  Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

private theorem sl (h : 3 ≤ n+1 ∨ ∃ a : F, a ≠ 0 ∧ a^2 ≠ 1) :
    commutator SL(n+1,F) = ⊤ := by
  apply sufficient
  intro i j e c
  rcases h with h | ⟨a,ha,hs⟩
  · obtain ⟨k,ki,kj⟩ := ENat.exists_ne_ne_of_three_le
      (by simpa [ENat.card_eq_coe_fintype_card] using h) i j
    simpa only [chain ki.symm kj e, mul_one] using derived (E ki.symm c) (E kj 1)
  · let D := SpecialLinearGroup.diag2n e a ha
    let x := c / (a^2-1)
    have he : ⁅D,E e x⁆ = E e c := by
      apply SpecialLinearGroup.toGL_injective
      rw [map_commutatorElement, diagComm _ _ (SpecialLinearGroup.diag2n_coe e a ha)]
      simp only [if_pos, if_neg e.symm, inv_inv, ← sq, x, mul_div_cancel₀ _ (sub_ne_zero.mpr hs)]
    exact he ▸ derived D (E e x)

private theorem gl (h : 3 ≤ n+1 ∨ ∃ a : F, a ≠ 0 ∧ a ≠ 1) :
    commutator (GL (Fin (n+1)) F) =
      (toGL : SL(n+1,F) →* GL (Fin (n+1)) F).range := by
  refine le_antisymm ?_ ?_
  · rw [SpecialLinearGroup.range_toGL_eq_ker_det]
    exact Group.Abelianization.commutator_le_ker _
  · have full : (commutator (GL (Fin (n+1)) F)).comap toGL = ⊤ := by
      apply sufficient
      intro i j e c
      rw [Subgroup.mem_comap]
      rcases h with h | ⟨a,ha,hs⟩
      · obtain ⟨k,ki,kj⟩ := ENat.exists_ne_ne_of_three_le
          (by simpa [ENat.card_eq_coe_fintype_card] using h) i j
        have t : ⁅toGL (E ki.symm c),toGL (E kj 1)⁆ = toGL (E e c) := by
          rw [← map_commutatorElement, chain ki.symm kj e, mul_one]
        rw [← t]
        exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
      · let d : Fin (n+1) → Fˣ := fun k => if k = i then Units.mk0 a ha else 1
        let D := GeneralLinearGroup.diagonal d
        have t := diagComm D (fun k => (d k : F)) rfl e (c / (a-1))
        simp only [d, if_pos, if_neg e.symm, Units.val_mk0, Units.val_one, inv_one,
          mul_one, mul_div_cancel₀ _ (sub_ne_zero.mpr hs)] at t
        rw [← t]
        exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    rintro _ ⟨x,rfl⟩
    exact show x ∈ (commutator (GL (Fin (n+1)) F)).comap toGL from full.symm ▸ Subgroup.mem_top x

#check SmallFields.two
#check Subgroup.index_map_eq
#check Matrix.SpecialLinearGroup.mem_center_iff
#check Nat.card_le_card_of_injective
#check Group.Abelianization.commutator_le_ker
#check map_commutator_of_surjective
#check map_commutatorElement
#check SpecialLinearGroup.diag2n_coe
#check Arche.Lessons.First.W3Natural.Groups.derived
#check Matrix.specialLinearGroup
#check Nat.card_pos_iff
#check Nat.one_lt_card
#check Fintype.one_lt_card


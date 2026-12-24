import Mathlib
import Arche.Lessons.IterationOne.StabilizerSlip
namespace Arche.Lessons.IterationOne.OrbitAssertions
open StabilizerSlip
open MulAction
abbrev R := Multiplicative (ZMod 4)

/-- x.grp.actions.orbit-counting.06.solution -/
theorem assertions (G X : Type*) [Group G] [MulAction G X] [Finite X] [Fintype G] :
    (∑ g : G, f G X g) = N G X * Fintype.card G ∧
    (N R R = 1 ∧ ∀ g : R, f R R g = (if g = 1 then 4 else 0) ∧ f R R g ≠ N R R) ∧
    (Nat.Prime 2 ∧ Nat.card C = 2^1 ∧ N C C = 1 ∧ ¬ N C C ≡ Nat.card C [MOD 2]) ∧
    (N G X = 1 → ∀ H : Subgroup G, N H X ≤ H.index) := by
  refine ⟨average G X,?_,?_,?_⟩
  · have a := average R R
    have fix : ∀ g : R, f R R g = if g = 1 then 4 else 0 := by
      simp_rw [StabilizerSlip.count]
      decide
    simp_rw [fix] at a
    have t : N R R = 1 := by
      rw [show Fintype.card R = 4 by decide] at a
      simp at a
      omega
    refine ⟨t, fun g => ⟨fix g,?_⟩⟩
    rw [fix,t]
    split <;> decide
  · have a := average C C
    simp_rw [StabilizerSlip.count] at a
    rw [show (∑ g : C, (Finset.univ.filter fun x : C => g • x = x).card) = 2 by decide,
      show Fintype.card C = 2 by decide] at a
    have t : N C C = 1 := by omega
    rw [t,Nat.card_eq_fintype_card]
    decide
  · intro trans H
    classical
    let _ := Fintype.ofFinite H
    have h := average H X
    have g := average G X
    rw [trans,one_mul] at g
    apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := H))
    rw [← h, ← Nat.card_eq_fintype_card, H.index_mul_card, Nat.card_eq_fintype_card, ← g]
    change (∑ h : H, f G X h.val) ≤ _
    rw [← Finset.sum_image (f := f G X) (g := fun h : H => h.val)
      (Subtype.val_injective.injOn)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; omega)
end Arche.Lessons.IterationOne.OrbitAssertions

import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLingQuantityExceptionsThirtyPercentLocals1.Counts

open Set

variable {α : Type*}

abbrev Word (α : Type*) := Set α → Set α → Bool

def rev (Q : Word α) : Word α := fun A B => Q B A
def C (α : Type*) : Set (Word α) := {Q | ∀ A B, Q A B = Q A (A ∩ B)}
def R (α : Type*) : Set (Word α) := {Q | rev Q ∈ C α}

abbrev Input (α : Type*) := {p : Set α × Set α // p.2 ⊆ p.1}
abbrev State := {p : Bool × Bool // p.2 = true → p.1 = true}

noncomputable def states : Input α ≃ (α → State) := by
  classical
  exact {
    toFun := fun p x => ⟨(decide (x ∈ p.val.1), decide (x ∈ p.val.2)), by
      simpa using (show x ∈ p.val.2 → x ∈ p.val.1 from fun h => p.property h)⟩
    invFun := fun f => ⟨({x | (f x).val.1}, {x | (f x).val.2}), fun x => (f x).property⟩
    left_inv := by intro p; ext <;> simp
    right_inv := by intro f; funext x; ext <;> simp
  }

def restricted : (Input α → Bool) ≃ ↥(C α) where
  toFun g := ⟨fun A B => g ⟨(A,A ∩ B), inter_subset_left⟩, by
    intro A B
    simp [← inter_assoc]⟩
  invFun Q p := Q.val p.val.1 p.val.2
  left_inv g := by
    funext p
    congr 1
    exact Subtype.ext (Prod.ext rfl (inter_eq_right.mpr p.property))
  right_inv Q := Subtype.ext (funext fun A => funext fun B => (Q.property A B).symm)

def reversal : ↥(C α) ≃ ↥(R α) where
  toFun Q := ⟨rev Q.val, Q.property⟩
  invFun Q := ⟨rev Q.val, Q.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def diagonal : (Set α → Bool) ≃ ↥(C α ∩ R α) where
  toFun g := ⟨fun A B => g (A ∩ B), by
    constructor
    · intro A B
      simp [← inter_assoc]
    · intro A B
      simp [rev, inter_assoc, inter_comm A B]⟩
  invFun Q A := Q.val A A
  left_inv g := by funext A; simp
  right_inv Q := by
    apply Subtype.ext
    funext A B
    have h := Q.property.2 (A ∩ B) A
    change Q.val A (A ∩ B) = Q.val (A ∩ B ∩ A) (A ∩ B) at h
    rw [inter_eq_left.mpr (inter_subset_left : A ∩ B ⊆ A)] at h
    exact ((Q.property.1 A B).trans h).symm

theorem certificate (α : Type*) [Fintype α] (n : Fintype.card α = 2) :
    (C α).ncard = 512 ∧ (R α).ncard = 512 ∧ (C α ∩ R α).ncard = 16 ∧
    (C α ∪ R α).ncard = 1008 ∧ Nat.card (Word α) = 65536 ∧
    60 * (C α ∪ R α).ncard < Nat.card (Word α) := by
  classical
  have s : Fintype.card State = 3 := by decide
  have i : Fintype.card (Input α) = 9 := by
    rw [Fintype.card_congr states, Fintype.card_fun, s, n]
  have c : (C α).ncard = 512 := by
    rw [← Nat.card_coe_set_eq, Nat.card_congr restricted.symm, Nat.card_eq_fintype_card,
      Fintype.card_fun, i]
    decide
  have r : (R α).ncard = 512 := by
    rw [← Nat.card_coe_set_eq, Nat.card_congr reversal.symm, Nat.card_coe_set_eq, c]
  have b : (C α ∩ R α).ncard = 16 := by
    rw [← Nat.card_coe_set_eq, Nat.card_congr diagonal.symm, Nat.card_eq_fintype_card,
      Fintype.card_fun, Fintype.card_set, n]
    decide
  have u := Set.ncard_union_add_ncard_inter (C α) (R α)
  have t : Nat.card (Word α) = 65536 := by
    rw [Nat.card_eq_fintype_card]
    simp [Word, Fintype.card_fun, n]
  exact ⟨c, r, b, by omega, t, by omega⟩

end Arche.Lessons.Astra.ClaimsDevLingQuantityExceptionsThirtyPercentLocals1.Counts

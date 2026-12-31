import Mathlib

namespace Trial

open scoped Pointwise
open Multiplicative

abbrev V4 : Type := Multiplicative (ZMod 2 × ZMod 2)

def a : V4 := ofAdd (1, 0)
def b : V4 := ofAdd (0, 1)
def ab : V4 := ofAdd (1, 1)

def X : Subgroup V4 where
  carrier := {1, ab}
  mul_mem' := by decide
  one_mem' := by decide
  inv_mem' := by decide

def Y : Subgroup V4 where
  carrier := {1, a}
  mul_mem' := by decide
  one_mem' := by decide
  inv_mem' := by decide

def Z : Subgroup V4 where
  carrier := {1, b}
  mul_mem' := by decide
  one_mem' := by decide
  inv_mem' := by decide

lemma YZ_univ : (Y : Set V4) * (Z : Set V4) = Set.univ := by
  ext x
  have hx : x = 1 ∨ x = a ∨ x = b ∨ x = ab := by revert x; decide
  constructor
  · intro; trivial
  · intro
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨1, by decide, 1, by decide, by simp⟩
    · exact ⟨a, by decide, 1, by decide, by simp⟩
    · exact ⟨1, by decide, b, by decide, by simp⟩
    · refine ⟨a, by decide, b, by decide, ?_⟩
      simp [a, b, ab, ofAdd]

lemma X_cap_YZ : (X : Set V4) ∩ ((Y : Set V4) * (Z : Set V4)) = (X : Set V4) := by
  rw [YZ_univ]; simp

lemma X_cap_Y : (X ⊓ Y : Set V4) = ({1} : Set V4) := by
  ext x; constructor
  · intro hx
    have : x = 1 ∨ x = ab := by simpa [X] using hx.1
    have : x = 1 ∨ x = a := by simpa [Y] using hx.2
    aesop
  · intro hx
    simp only [Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨by decide, by decide⟩

lemma X_cap_Z : (X ⊓ Z : Set V4) = ({1} : Set V4) := by
  ext x; constructor
  · intro hx
    have : x = 1 ∨ x = ab := by simpa [X] using hx.1
    have : x = 1 ∨ x = b := by simpa [Z] using hx.2
    aesop
  · intro hx
    simp only [Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨by decide, by decide⟩

lemma right_side_one :
    ((X ⊓ Y : Subgroup V4) : Set V4) * ((X ⊓ Z : Subgroup V4) : Set V4) = ({1} : Set V4) := by
  rw [show ((X ⊓ Y : Subgroup V4) : Set V4) = ({1} : Set V4) from X_cap_Y,
      show ((X ⊓ Z : Subgroup V4) : Set V4) = ({1} : Set V4) from X_cap_Z]
  ext x
  constructor
  · rintro ⟨y, hy, z, hz, rfl⟩
    simp only [Set.mem_singleton_iff] at hy hz ⊢
    simp [hy, hz]
  · intro hx
    simp only [Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨1, rfl, 1, rfl, mul_one 1⟩

lemma sides_ne :
    (X : Set V4) ∩ ((Y : Set V4) * (Z : Set V4)) ≠
      ((X ⊓ Y : Subgroup V4) : Set V4) * ((X ⊓ Z : Subgroup V4) : Set V4) := by
  rw [X_cap_YZ, right_side_one]
  intro h
  have : ab ∈ ({1} : Set V4) := by
    have : ab ∈ (X : Set V4) := by decide
    rwa [h] at this
  simp [ab, ofAdd] at this

lemma card_X : Nat.card X = 2 := by
  rw [Nat.card_eq_fintype_card]; decide

lemma card_Y : Nat.card Y = 2 := by
  rw [Nat.card_eq_fintype_card]; decide

lemma card_Z : Nat.card Z = 2 := by
  rw [Nat.card_eq_fintype_card]; decide

/-- Dedekind: if `Z ≤ X` then `X ∩ YZ = (X ∩ Y) Z`. -/
lemma dedekind {G : Type*} [Group G] (X Y Z : Subgroup G) (hZX : Z ≤ X) :
    (X : Set G) ∩ ((Y : Set G) * (Z : Set G)) =
      ((X ⊓ Y : Subgroup G) : Set G) * (Z : Set G) :=
  (Subgroup.inf_mul_assoc X Y Z hZX).symm

def falseClaim : Prop :=
  ∀ (G : Type) [Group G] (X Y Z : Subgroup G),
    (X : Set G) ∩ ((Y : Set G) * (Z : Set G)) =
      ((X ⊓ Y : Subgroup G) : Set G) * ((X ⊓ Z : Subgroup G) : Set G)

theorem main :
    IsKleinFour V4 ∧
    orderOf a = 2 ∧ orderOf b = 2 ∧ orderOf ab = 2 ∧
    a * b = ab ∧ a * b = b * a ∧
    Nat.card X = 2 ∧ Nat.card Y = 2 ∧ Nat.card Z = 2 ∧
    (Y : Set V4) * (Z : Set V4) = Set.univ ∧
    (X : Set V4) ∩ ((Y : Set V4) * (Z : Set V4)) = (X : Set V4) ∧
    (X ⊓ Y : Set V4) = ({1} : Set V4) ∧
    (X ⊓ Z : Set V4) = ({1} : Set V4) ∧
    ((X ⊓ Y : Subgroup V4) : Set V4) * ((X ⊓ Z : Subgroup V4) : Set V4) = ({1} : Set V4) ∧
    (X : Set V4) ∩ ((Y : Set V4) * (Z : Set V4)) ≠
      ((X ⊓ Y : Subgroup V4) : Set V4) * ((X ⊓ Z : Subgroup V4) : Set V4) ∧
    (∀ {G : Type} [Group G] (X Y Z : Subgroup G),
      Z ≤ X →
        (X : Set G) ∩ ((Y : Set G) * (Z : Set G)) =
          ((X ⊓ Y : Subgroup G) : Set G) * (Z : Set G)) ∧
    ¬ falseClaim := by
  refine ⟨inferInstance, ?_, ?_, ?_, ?_, ?_, card_X, card_Y, card_Z, YZ_univ, X_cap_YZ,
    X_cap_Y, X_cap_Z, right_side_one, sides_ne, dedekind, ?_⟩
  · rw [orderOf_eq_iff (by decide : 0 < 2)]; constructor
    · decide
    · intro m hm h; interval_cases m <;> simp [a, ofAdd] at h
  · rw [orderOf_eq_iff (by decide : 0 < 2)]; constructor
    · decide
    · intro m hm h; interval_cases m <;> simp [b, ofAdd] at h
  · rw [orderOf_eq_iff (by decide : 0 < 2)]; constructor
    · decide
    · intro m hm h; interval_cases m <;> simp [ab, ofAdd] at h
  · simp [a, b, ab, ofAdd]
  · simp [a, b, ofAdd]
  · intro h
    have := h V4 X Y Z
    exact sides_ne this

end Trial

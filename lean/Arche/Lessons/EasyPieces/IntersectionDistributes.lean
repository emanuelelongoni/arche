import Mathlib

/-! Certificate of `grp.homs.false-intersection-distributes.witness`. Written in Cursor, read against the text by two Opus 5.6 readers. -/

namespace Arche.Lessons.EasyPieces.IntersectionDistributes

open scoped Pointwise
open Multiplicative

abbrev V4 : Type := Multiplicative (ZMod 2 × ZMod 2)

def a : V4 := ofAdd (1, 0)
def b : V4 := ofAdd (0, 1)
def ab : V4 := ofAdd (1, 1)

lemma a_mul_b : a * b = ab := (ofAdd_add (1, 0) (0, 1)).symm
lemma a_mul_b_comm : a * b = b * a := by
  simp [a, b, mul_comm]
lemma a_ne_one : a ≠ 1 := by
  intro h; have := congrArg toAdd h; simp [a] at this
lemma b_ne_one : b ≠ 1 := by
  intro h; have := congrArg toAdd h; simp [b] at this
lemma ab_ne_one : ab ≠ 1 := by
  intro h; have := congrArg toAdd h; simp [ab] at this
lemma ab_ne_a : ab ≠ a := by
  intro h; have := congrArg toAdd h; simp [ab, a] at this
lemma ab_ne_b : ab ≠ b := by
  intro h; have := congrArg toAdd h; simp [ab, b] at this
lemma a_ne_b : a ≠ b := by
  intro h; have := congrArg toAdd h; simp [a, b] at this

lemma ofAdd_sq_one (x : ZMod 2 × ZMod 2) : ofAdd x ^ 2 = (1 : V4) := by
  rw [pow_two, ← ofAdd_add]
  have : x + x = 0 := by
    cases x with | mk i j =>
    change (i + i, j + j) = (0, 0)
    simp [CharTwo.add_self_eq_zero]
  rw [this, ofAdd_zero]

lemma a_sq : a ^ 2 = 1 := ofAdd_sq_one _
lemma b_sq : b ^ 2 = 1 := ofAdd_sq_one _
lemma ab_sq : ab ^ 2 = 1 := ofAdd_sq_one _

lemma orderOf_a : orderOf a = 2 :=
  orderOf_eq_prime a_sq a_ne_one
lemma orderOf_b : orderOf b = 2 :=
  orderOf_eq_prime b_sq b_ne_one
lemma orderOf_ab : orderOf ab = 2 :=
  orderOf_eq_prime ab_sq ab_ne_one

def X : Subgroup V4 := .zpowers ab
def Y : Subgroup V4 := .zpowers a
def Z : Subgroup V4 := .zpowers b

lemma mem_zpowers_of_order_two {G : Type*} [Group G] [DecidableEq G] [Finite G] {g x : G}
    (h : orderOf g = 2) : x ∈ Subgroup.zpowers g ↔ x = 1 ∨ x = g := by
  rw [mem_zpowers_iff_mem_range_orderOf, h, Finset.mem_image]
  constructor
  · rintro ⟨n, hn, rfl⟩
    have : n = 0 ∨ n = 1 := by
      have : n < 2 := Finset.mem_range.mp hn
      omega
    rcases this with rfl | rfl
    · simp
    · simp
  · rintro (rfl | rfl)
    · exact ⟨0, Finset.mem_range.mpr (by decide : 0 < 2), pow_zero _⟩
    · exact ⟨1, Finset.mem_range.mpr (by decide : 1 < 2), pow_one _⟩

lemma mem_X {x : V4} : x ∈ X ↔ x = 1 ∨ x = ab :=
  mem_zpowers_of_order_two orderOf_ab
lemma mem_Y {x : V4} : x ∈ Y ↔ x = 1 ∨ x = a :=
  mem_zpowers_of_order_two orderOf_a
lemma mem_Z {x : V4} : x ∈ Z ↔ x = 1 ∨ x = b :=
  mem_zpowers_of_order_two orderOf_b

lemma V4_cases (x : V4) : x = 1 ∨ x = a ∨ x = b ∨ x = ab := by
  revert x; decide

lemma YZ_univ : (Y : Set V4) * (Z : Set V4) = Set.univ := by
  ext x
  constructor
  · intro; trivial
  · intro
    rcases V4_cases x with rfl | rfl | rfl | rfl
    · exact ⟨1, Subgroup.one_mem _, 1, Subgroup.one_mem _, (mul_one 1).symm⟩
    · exact ⟨a, Subgroup.mem_zpowers _, 1, Subgroup.one_mem _, (mul_one a).symm⟩
    · exact ⟨1, Subgroup.one_mem _, b, Subgroup.mem_zpowers _, (one_mul b).symm⟩
    · exact ⟨a, Subgroup.mem_zpowers _, b, Subgroup.mem_zpowers _, a_mul_b.symm⟩

lemma X_cap_YZ : (X : Set V4) ∩ ((Y : Set V4) * (Z : Set V4)) = (X : Set V4) := by
  rw [YZ_univ, Set.inter_univ]

lemma X_cap_Y : (X ⊓ Y : Set V4) = ({1} : Set V4) := by
  ext x
  constructor
  · intro hx
    have hxX : x ∈ X := hx.1
    have hxY : x ∈ Y := hx.2
    rcases mem_X.mp hxX with h | h
    · exact h
    · rcases mem_Y.mp hxY with h' | h'
      · exact (ab_ne_one (h.symm.trans h')).elim
      · exact (ab_ne_a (h.symm.trans h')).elim
  · rintro rfl
    exact ⟨Subgroup.one_mem _, Subgroup.one_mem _⟩

lemma X_cap_Z : (X ⊓ Z : Set V4) = ({1} : Set V4) := by
  ext x
  constructor
  · intro hx
    have hxX : x ∈ X := hx.1
    have hxZ : x ∈ Z := hx.2
    rcases mem_X.mp hxX with h | h
    · exact h
    · rcases mem_Z.mp hxZ with h' | h'
      · exact (ab_ne_one (h.symm.trans h')).elim
      · exact (ab_ne_b (h.symm.trans h')).elim
  · rintro rfl
    exact ⟨Subgroup.one_mem _, Subgroup.one_mem _⟩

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
    have : ab ∈ (X : Set V4) := Subgroup.mem_zpowers ab
    rwa [h] at this
  exact ab_ne_one (Set.mem_singleton_iff.mp this)

lemma card_X : Nat.card X = 2 := by simp only [X, Nat.card_zpowers, orderOf_ab]
lemma card_Y : Nat.card Y = 2 := by simp only [Y, Nat.card_zpowers, orderOf_a]
lemma card_Z : Nat.card Z = 2 := by simp only [Z, Nat.card_zpowers, orderOf_b]

lemma dedekind {G : Type*} [Group G] (X Y Z : Subgroup G) (hZX : Z ≤ X) :
    (X : Set G) ∩ ((Y : Set G) * (Z : Set G)) =
      ((X ⊓ Y : Subgroup G) : Set G) * (Z : Set G) :=
  (Subgroup.inf_mul_assoc X Y Z hZX).symm

def falseClaim : Prop :=
  ∀ (G : Type) [Group G] (X Y Z : Subgroup G),
    (X : Set G) ∩ ((Y : Set G) * (Z : Set G)) =
      ((X ⊓ Y : Subgroup G) : Set G) * ((X ⊓ Z : Subgroup G) : Set G)

lemma carrier_X : (X : Set V4) = {1, ab} := by
  ext x; rw [Set.mem_insert_iff, Set.mem_singleton_iff, ← mem_X]; rfl
lemma carrier_Y : (Y : Set V4) = {1, a} := by
  ext x; rw [Set.mem_insert_iff, Set.mem_singleton_iff, ← mem_Y]; rfl
lemma carrier_Z : (Z : Set V4) = {1, b} := by
  ext x; rw [Set.mem_insert_iff, Set.mem_singleton_iff, ← mem_Z]; rfl

theorem main :
    IsKleinFour V4 ∧
    (∀ x : V4, x = 1 ∨ x = a ∨ x = b ∨ x = ab) ∧
    orderOf a = 2 ∧ orderOf b = 2 ∧ orderOf ab = 2 ∧
    a * b = ab ∧ a * b = b * a ∧
    (X : Set V4) = {1, ab} ∧ (Y : Set V4) = {1, a} ∧ (Z : Set V4) = {1, b} ∧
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
  refine ⟨inferInstance, V4_cases, orderOf_a, orderOf_b, orderOf_ab, a_mul_b, a_mul_b_comm,
    carrier_X, carrier_Y, carrier_Z, card_X, card_Y, card_Z, YZ_univ, X_cap_YZ, X_cap_Y, X_cap_Z,
    right_side_one, sides_ne, dedekind, ?_⟩
  intro h
  exact sides_ne (h V4 X Y Z)

end Arche.Lessons.EasyPieces.IntersectionDistributes

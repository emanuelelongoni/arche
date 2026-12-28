import Arche.Lessons.Next.N1Cancel.FiniteRings
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement

set_option autoImplicit false

namespace Arche.Developments.NineAtMost.Claim7

/-!
Certificate for the claim `m7` of `dev.ring.cancel.few-divisors.nine-at-most`, the problem "The ring
of the beginning". The ring is not assumed to be finite or commutative.
-/

open Arche.Lessons.Next.N1Cancel.FiniteRings

section

variable {G : Type*} [AddCommGroup G] {u v : G}

/-- A subgroup inside `{0, u, v}` with an element other than `0` has two or three elements, and if it
has three, it is `{0, u, v}`. -/
theorem size (H : AddSubgroup G) (hH : ∀ x ∈ H, x = 0 ∨ x = u ∨ x = v) (h0 : ∃ x ∈ H, x ≠ 0) :
    Nat.card H = 2 ∨ (Nat.card H = 3 ∧ u ∈ H ∧ v ∈ H) := by
  classical
  have sub : (H : Set G) ⊆ (({0, u, v} : Finset G) : Set G) := fun x hx => by
    simpa using hH x hx
  have fin : (H : Set G).Finite := (Finset.finite_toSet _).subset sub
  have card : Nat.card H = (H : Set G).ncard := rfl
  have le : (H : Set G).ncard ≤ 3 :=
    (Set.ncard_le_ncard sub (Finset.finite_toSet _)).trans
      (by rw [Set.ncard_coe_finset]; exact Finset.card_le_three)
  have two : 1 < (H : Set G).ncard := by
    obtain ⟨x, hx, hx0⟩ := h0
    exact (Set.one_lt_ncard fin).mpr ⟨x, hx, 0, H.zero_mem, hx0⟩
  by_cases h3 : (H : Set G).ncard = 3
  · right
    have eq : (H : Set G) = (({0, u, v} : Finset G) : Set G) :=
      Set.eq_of_subset_of_ncard_le sub
        (by rw [Set.ncard_coe_finset, h3]; exact Finset.card_le_three) (Finset.finite_toSet _)
    refine ⟨h3, ?_, ?_⟩
    · change u ∈ (H : Set G)
      rw [eq]; simp
    · change v ∈ (H : Set G)
      rw [eq]; simp
  · left
    omega

/-- Two such subgroups cannot have two and three elements: an element other than `0` of the first
would vanish when taken twice and when taken three times. -/
theorem not_two_three (H L : AddSubgroup G) (hH : ∀ x ∈ H, x = 0 ∨ x = u ∨ x = v)
    (h0 : ∃ x ∈ H, x ≠ 0) (h2 : Nat.card H = 2) (h3 : Nat.card L = 3) (hu : u ∈ L) (hv : v ∈ L) :
    False := by
  obtain ⟨x, hx, hx0⟩ := h0
  have hxL : x ∈ L := by
    rcases hH x hx with rfl | rfl | rfl
    · exact absurd rfl hx0
    · exact hu
    · exact hv
  have e2 : 2 • x = 0 := by
    have := card_nsmul_eq_zero' (x := (⟨x, hx⟩ : H))
    rw [h2] at this
    exact congrArg Subtype.val this
  have e3 : 3 • x = 0 := by
    have := card_nsmul_eq_zero' (x := (⟨x, hxL⟩ : L))
    rw [h3] at this
    exact congrArg Subtype.val this
  apply hx0
  rw [succ_nsmul, e2, zero_add] at e3
  exact e3

end

/-- A ring with exactly two left zero divisors has four or nine elements. -/
theorem four_or_nine (R : Type*) [Ring R] (h : {a : R | IsLeftZeroDivisor a}.ncard = 2) :
    Nat.card R = 4 ∨ Nat.card R = 9 := by
  have := (few_left (by norm_num) h).1
  obtain ⟨u, v, -, huv⟩ := Set.ncard_eq_two.mp h
  have mem : ∀ x : R, IsLeftZeroDivisor x → x = u ∨ x = v := fun x hx => by
    have : x ∈ {a : R | IsLeftZeroDivisor a} := hx
    rw [huv] at this
    simpa using this
  have hu : IsLeftZeroDivisor u := by
    have : u ∈ ({u, v} : Set R) := Or.inl rfl
    rwa [← huv] at this
  obtain ⟨hu0, b, hb0, hub⟩ := hu
  obtain ⟨-, y, hy0, hyu⟩ : IsRightZeroDivisor u := by
    by_contra hr
    exact unit_not_left (unit_of_not_right hu0 hr) ⟨hu0, b, hb0, hub⟩
  let f : R →+ R := AddMonoidHom.mulRight u
  have hK : ∀ x ∈ f.ker, x = 0 ∨ x = u ∨ x = v := fun x hx => by
    by_cases hx0 : x = 0
    · exact Or.inl hx0
    · exact Or.inr (mem x ⟨hx0, u, hu0, hx⟩)
  have hI : ∀ x ∈ f.range, x = 0 ∨ x = u ∨ x = v := by
    rintro _ ⟨z, rfl⟩
    by_cases hx0 : f z = 0
    · exact Or.inl hx0
    · exact Or.inr (mem _ ⟨hx0, b, hb0, by
        change z * u * b = 0
        rw [mul_assoc, hub, mul_zero]⟩)
  have hK0 : ∃ x ∈ f.ker, x ≠ 0 := ⟨y, hyu, hy0⟩
  have hI0 : ∃ x ∈ f.range, x ≠ 0 := ⟨u, ⟨1, one_mul u⟩, hu0⟩
  have count : Nat.card f.ker * Nat.card f.range = Nat.card R := by
    rw [← AddSubgroup.index_ker, AddSubgroup.card_mul_index]
  rcases size f.ker hK hK0 with k2 | ⟨k3, ku, kv⟩ <;>
    rcases size f.range hI hI0 with i2 | ⟨i3, iu, iv⟩
  · left; rw [← count, k2, i2]
  · exact (not_two_three _ _ hK hK0 k2 i3 iu iv).elim
  · exact (not_two_three _ _ hI hI0 i2 k3 ku kv).elim
  · right; rw [← count, k3, i3]

/-- The claim `m7`. -/
theorem certificate :
    (∀ (R : Type*) [Ring R], {a : R | IsLeftZeroDivisor a}.ncard = 2 →
      Nat.card R = 4 ∨ Nat.card R = 9) ∧
    -- `ℤ/9` has nine elements and exactly the zero divisors `3` and `6`
    (Nat.card (ZMod 9) = 9 ∧ {a : ZMod 9 | IsLeftZeroDivisor a} = {3, 6} ∧
      {a : ZMod 9 | IsLeftZeroDivisor a}.ncard = 2) ∧
    -- the pairs of bits have four elements and exactly the zero divisors `(1, 0)` and `(0, 1)`
    (Nat.card (ZMod 2 × ZMod 2) = 4 ∧
      {a : ZMod 2 × ZMod 2 | IsLeftZeroDivisor a} = {(1, 0), (0, 1)} ∧
      {a : ZMod 2 × ZMod 2 | IsLeftZeroDivisor a}.ncard = 2) := by
  have h9 : {a : ZMod 9 | IsLeftZeroDivisor a} = {3, 6} := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, IsLeftZeroDivisor]
    revert a
    decide
  have h4 : {a : ZMod 2 × ZMod 2 | IsLeftZeroDivisor a} = {(1, 0), (0, 1)} := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, IsLeftZeroDivisor]
    revert a
    decide
  refine ⟨four_or_nine, ⟨Nat.card_zmod 9, h9, ?_⟩, by simp, h4, ?_⟩
  · rw [h9, Set.ncard_pair (by decide)]
  · rw [h4, Set.ncard_pair (by decide)]

end Arche.Developments.NineAtMost.Claim7

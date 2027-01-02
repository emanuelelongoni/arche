import Arche.Developments.WhatOneMayForget.Claim1
import Arche.Lessons.First.W2Structures.Clock

set_option autoImplicit false

namespace Arche.Developments.WhatOneMayForget.Claim4

/-!
Certificate for the claim `m4` of `dev.alg.structures.quotient.what-one-may-forget`, stated in the
section "Where the heap of zero knows too little".

`count n` is the number of digits of `n` from the certificate of `m1`; 0 has one digit. A congruence
`Cong` is an equivalence relation that respects every key.
-/

open Arche.Lessons.UniversalAlgebra.Free
open Arche.Lessons.First.W2Structures.IrreducibleGroups Arche.Lessons.First.W2Structures.Clock
open Arche.Developments.WhatOneMayForget.Claim1

/-- One key with two places. -/
def oneKey : Signature := ⟨Unit, fun _ => 2⟩

/-- A chain with the key "the larger of two elements". -/
def larger (L : Type) [LinearOrder L] : Alg oneKey where
  carrier := L
  op _ a := max (show L from a (0 : Fin 2)) (show L from a (1 : Fin 2))

/-- A map that keeps the order respects "the larger one". This is the argument of the page. -/
def ofMono {K L : Type} [LinearOrder K] [LinearOrder L] (f : K → L) (hf : Monotone f) :
    Hom (larger K) (larger L) := ⟨f, fun _ _ => hf.map_max⟩

/-- 0 for the numbers below 10, and 1 for all others. -/
def big (n : ℕ) : ℕ := if n < 10 then 0 else 1

theorem big_mono : Monotone big := by
  intro a b h
  unfold big
  split_ifs <;> omega

theorem big_eq (a b : ℕ) : big a = big b ↔ (a < 10 ↔ b < 10) := by
  unfold big
  split_ifs with h k k <;> simp [h, k]

/-- The numbers with one digit. -/
theorem count_one (n : ℕ) : count n = 1 ↔ n < 10 := by
  rw [count_eq, Nat.add_eq_right, Nat.log_eq_zero_iff]
  omega

/-- The numbers with `k + 2` digits. -/
theorem count_more (k n : ℕ) : count n = k + 2 ↔ 10 ^ (k + 1) ≤ n ∧ n < 10 ^ (k + 2) := by
  rw [count_eq, show k + 2 = (k + 1) + 1 from rfl, Nat.add_right_cancel_iff,
    Nat.log_eq_iff (Or.inl (Nat.succ_ne_zero k))]

/-- The number of numbers with one digit is 10. -/
theorem size_one : {n | count n = 1}.ncard = 10 := by
  rw [show {n | count n = 1} = (Finset.range 10 : Set ℕ) by ext n; simp [count_one],
    Set.ncard_coe_finset, Finset.card_range]

/-- The number of numbers with `k ≥ 2` digits. -/
theorem size_more (k : ℕ) (hk : 2 ≤ k) : {n | count n = k}.ncard = 9 * 10 ^ (k - 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [show {n | count n = j + 2} = (Finset.Ico (10 ^ (j + 1)) (10 ^ (j + 2)) : Set ℕ) by
    ext n; simp [count_more], Set.ncard_coe_finset, Nat.card_Ico, show j + 2 - 1 = j + 1 from rfl,
    pow_succ 10 (j + 1)]
  omega

/-- The claim `m4`. -/
theorem certificate :
    -- "the same number of digits" is a congruence `α`, and "both below 10 or both not" is a
    -- congruence `β`, on the natural numbers with the key "the larger of two numbers"
    (∃ α β : Cong (larger ℕ), (∀ a b : ℕ, α.rel a b ↔ count a = count b) ∧
      (∀ a b : ℕ, β.rel a b ↔ (a < 10 ↔ b < 10)) ∧
      -- the classes of `α` are the sets of the numbers with `k` digits, for `k = 1, 2, 3, ...`
      {S : Set ℕ | ∃ a : ℕ, S = {b | α.rel a b}} = {S | ∃ k, 1 ≤ k ∧ S = {n | count n = k}} ∧
      -- they have 10, 90, 900, ... elements
      {n | count n = 1}.ncard = 10 ∧ {n | count n = 2}.ncard = 90 ∧ {n | count n = 3}.ncard = 900 ∧
      (∀ k, 2 ≤ k → {n | count n = k}.ncard = 9 * 10 ^ (k - 1)) ∧
      -- `β` has the two classes `{0, ..., 9}` and all other numbers
      {S : Set ℕ | ∃ a : ℕ, S = {b | β.rel a b}} = {{n | n ≤ 9}, {n | n ≤ 9}ᶜ} ∧
      -- the class of 0 is `{0, ..., 9}` for both, and they are different
      {b : ℕ | α.rel (0 : ℕ) b} = {n | n ≤ 9} ∧ {b : ℕ | β.rel (0 : ℕ) b} = {n | n ≤ 9} ∧
      α ≠ β) ∧
    -- on the integers "the difference is a multiple of 10" is a congruence for `+`, change of sign
    -- and 0, and each class is the class of 0 moved along
    ∃ γ : Cong (abAlg ℤ), (∀ a b : ℤ, γ.rel a b ↔ ∃ k, a - b = 10 * k) ∧
      ∀ a : ℤ, {b : ℤ | γ.rel a b} = (fun n => a + n) '' {b : ℤ | γ.rel (0 : ℤ) b} := by
  have c0 : count 0 = 1 := rfl
  have b0 (a : ℕ) (ha : a < 10) :
      {b : ℕ | (ker (ofMono big big_mono)).rel a b} = {n | n ≤ 9} := by
    ext b
    refine (big_eq a b).trans ?_
    simp only [ha, true_iff, Set.mem_ofPred_eq]
    omega
  have b1 (a : ℕ) (ha : ¬ a < 10) :
      {b : ℕ | (ker (ofMono big big_mono)).rel a b} = {n | n ≤ 9}ᶜ := by
    ext b
    refine (big_eq a b).trans ?_
    simp only [ha, false_iff, Set.mem_compl_iff, Set.mem_ofPred_eq]
    omega
  refine ⟨⟨ker (ofMono count count_mono), ker (ofMono big big_mono), fun _ _ => Iff.rfl, big_eq, ?_,
    size_one, size_more 2 le_rfl, size_more 3 (by norm_num), size_more, ?_, ?_, b0 0 (by norm_num),
    ?_⟩, diff 10, fun _ _ => Iff.rfl, cl_translate _⟩
  · ext S
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨count a, by rw [count_eq]; omega, Set.ext fun b => eq_comm (a := count a)⟩
    · rintro ⟨k, hk, rfl⟩
      have : ∃ a, count a = k := by
        rcases k with _ | _ | k
        · omega
        · exact ⟨0, c0⟩
        · exact ⟨10 ^ (k + 1), (count_more k _).mpr
            ⟨le_rfl, Nat.pow_lt_pow_right (by norm_num) (by omega)⟩⟩
      obtain ⟨a, rfl⟩ := this
      exact ⟨a, Set.ext fun b => eq_comm (b := count a)⟩
  · ext S
    constructor
    · rintro ⟨a, rfl⟩
      by_cases ha : a < 10
      · exact Or.inl (b0 a ha)
      · exact Or.inr (b1 a ha)
    · rintro (rfl | rfl)
      exacts [⟨0, (b0 0 (by norm_num)).symm⟩, ⟨10, (b1 10 (by norm_num)).symm⟩]
  · ext b
    change count 0 = count b ↔ b ≤ 9
    rw [c0, eq_comm, count_one]
    omega
  · -- 10 and 100 are told apart by the number of digits only
    intro e
    have h : (ker (ofMono big big_mono)).rel (10 : ℕ) (100 : ℕ) := (big_eq 10 100).mpr (by norm_num)
    rw [← e] at h
    have h' : count 10 = count 100 := h
    rw [(count_more 0 10).mpr (by norm_num), (count_more 1 100).mpr (by norm_num)] at h'
    exact absurd h' (by norm_num)

end Arche.Developments.WhatOneMayForget.Claim4

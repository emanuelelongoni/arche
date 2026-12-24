import Mathlib
import Arche.Lessons.ArithmeticFunctions.IrreducibleFactor

noncomputable section
namespace Arche.Lessons.ArithmeticFunctions.IrreducibleBinary
open Polynomial Finset IrreducibleFactor
open scoped Classical
local notation "R" => ZMod 2
local notation "T" => Polynomial (ZMod 2)

lemma values :
    N R 1 = 2 ∧ N R 2 = 1 ∧ N R 3 = 2 ∧ N R 4 = 3 ∧ N R 5 = 6 ∧ N R 6 = 9 := by
  have e1 := divisorCount (ZMod 2) 1 (by decide)
  rw [show Nat.divisors 1 = {1} by decide, ZMod.card] at e1
  norm_num at e1
  have e2 := divisorCount (ZMod 2) 2 (by decide)
  rw [show Nat.divisors 2 = {1, 2} by decide, ZMod.card] at e2
  norm_num at e2
  have e3 := divisorCount (ZMod 2) 3 (by decide)
  rw [show Nat.divisors 3 = {1, 3} by decide, ZMod.card] at e3
  norm_num at e3
  have e4 := divisorCount (ZMod 2) 4 (by decide)
  rw [show Nat.divisors 4 = {1, 2, 4} by decide, ZMod.card] at e4
  norm_num at e4
  have e5 := divisorCount (ZMod 2) 5 (by decide)
  rw [show Nat.divisors 5 = {1, 5} by decide, ZMod.card] at e5
  norm_num at e5
  have e6 := divisorCount (ZMod 2) 6 (by decide)
  rw [show Nat.divisors 6 = {1, 2, 3, 6} by decide, ZMod.card] at e6
  norm_num at e6
  omega

lemma bit (b : R) : b = 0 ∨ b = 1 := by revert b; decide

lemma shape {n : ℕ} {P : T} (hp : P ∈ I R n) :
    P = (∑ i ∈ range n, C (P.coeff i) * X ^ i) + X ^ n := by
  obtain ⟨⟨hm, hd⟩, _⟩ := (memI R _ _).mp hp
  have top : P.coeff n = 1 := hd ▸ (show P.coeff P.natDegree = 1 from hm)
  conv => lhs; rw [P.as_sum_range_C_mul_X_pow, hd, sum_range_succ, top, map_one, one_mul]

lemma ends {n : ℕ} {P : T} (hp : P ∈ I R n) (hn : n ≠ 1) :
    P.coeff 0 = 1 ∧ P.eval 1 ≠ 0 := by
  obtain ⟨⟨_, hd⟩, hi⟩ := (memI R _ _).mp hp
  have nr (x : R) : P.eval x ≠ 0 := hi.not_isRoot_of_natDegree_ne_one (hd ▸ hn)
  exact ⟨(bit _).resolve_left (by simpa only [coeff_zero_eq_eval_zero] using nr 0), nr 1⟩

lemma one : I R 1 = {X, X + 1} := by
  apply eq_of_subset_of_card_le
  · intro P hp
    have e := shape hp
    rcases bit (P.coeff 0) with h | h <;> simp [h] at e <;> simp [e, add_comm]
  · change _ ≤ N R 1
    rw [values.1]
    exact (card_insert_le _ _).trans (by simp)

lemma two : I R 2 = {X^2 + X + 1} := by
  apply eq_of_subset_of_card_le
  · intro P hp
    have e := shape hp
    obtain ⟨z, h⟩ := ends hp (by decide)
    simp [sum_range_succ, z] at e
    rw [e] at h
    rcases bit (P.coeff 1) with a | a
    · simp [a] at h
      exact (h (by decide)).elim
    · rw [mem_singleton, e, a, map_one]; ring
  · change _ ≤ N R 2
    rw [values.2.1, card_singleton]

lemma three : I R 3 = {X^3 + X + 1, X^3 + X^2 + 1} := by
  apply eq_of_subset_of_card_le
  · intro P hp
    have e := shape hp
    obtain ⟨z, h⟩ := ends hp (by decide)
    simp [sum_range_succ, z] at e
    rw [e] at h
    simp only [mem_insert, mem_singleton]
    rcases bit (P.coeff 1) with a | a <;> rcases bit (P.coeff 2) with b | b <;>
      simp [a, b] at h e
    · exact (h (by decide)).elim
    · right; rw [e]; ring
    · left; rw [e]; ring
    · exact (h (by decide)).elim
  · change _ ≤ N R 3
    rw [values.2.2.1]
    exact (card_insert_le _ _).trans (by simp)

lemma char : (2 : T) = 0 := by
  simpa only [map_ofNat, map_zero] using congrArg (C : R →+* T) (by decide : (2 : R) = 0)

lemma four : I R 4 = {X^4 + X + 1, X^4 + X^3 + 1, X^4 + X^3 + X^2 + X + 1} := by
  apply eq_of_subset_of_card_le
  · intro P hp
    have e := shape hp
    obtain ⟨z, h⟩ := ends hp (by decide)
    simp [sum_range_succ, z] at e
    rw [e] at h
    simp only [mem_insert, mem_singleton]
    rcases bit (P.coeff 1) with a | a <;> rcases bit (P.coeff 2) with b | b <;>
      rcases bit (P.coeff 3) with c | c <;> simp [a, b, c] at h e
    · exact (h (by decide)).elim
    · right; left; rw [e]; ring
    · have hi := ((memI R _ _).mp hp).2
      have sq : P = (X^2 + X + 1) * (X^2 + X + 1) := by
        rw [e]
        linear_combination -(X^3 + X^2 + X) * char
      have unit := (or_self_iff.mp (hi.isUnit_or_isUnit sq))
      exact (hi.not_isUnit (sq.symm ▸ unit.mul unit)).elim
    · exact (h (by decide)).elim
    · left; rw [e]; ring
    · exact (h (by decide)).elim
    · exact (h (by decide)).elim
    · right; right; rw [e]; ring
  · change _ ≤ N R 4
    rw [values.2.2.2.1]
    refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
    exact (card_insert_le _ _).trans (by simp)

lemma factorization :
    (X^16 - X : T) = X * (X+1) * (X^2+X+1) * (X^4+X+1) *
      (X^4+X^3+1) * (X^4+X^3+X^2+X+1) := by
  linear_combination -(X + 2*X^2 + 4*X^3 + 6*X^4 + 9*X^5 + 13*X^6 + 16*X^7 +
    17*X^8 + 17*X^9 + 16*X^10 + 13*X^11 + 9*X^12 + 6*X^13 + 4*X^14 + 2*X^15) * char

/-- nt.functions.eg-irreducible-binary. Counts, complete lists and product. -/
theorem binary :
    (N R 1 = 2 ∧ N R 2 = 1 ∧ N R 3 = 2 ∧ N R 4 = 3 ∧ N R 5 = 6 ∧ N R 6 = 9) ∧
    I R 1 = {X, X + 1} ∧ I R 2 = {X^2 + X + 1} ∧
    I R 3 = {X^3 + X + 1, X^3 + X^2 + 1} ∧
    I R 4 = {X^4 + X + 1, X^4 + X^3 + 1, X^4 + X^3 + X^2 + X + 1} ∧
    (X^16 - X : T) = X * (X+1) * (X^2+X+1) * (X^4+X+1) *
      (X^4+X^3+1) * (X^4+X^3+X^2+X+1) :=
  ⟨values, one, two, three, four, factorization⟩

end Arche.Lessons.ArithmeticFunctions.IrreducibleBinary

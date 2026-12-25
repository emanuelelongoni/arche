import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Arche.Developments.RemaindersKeep.Claim1

/-!
Certificate for the claim `m1` of `dev.nt.division.linear-congruence.what-remainders-keep`,
stated in the opening and in the two pauses of "Keep the remainder".

A number is given by the list of its digits, units first. `a ≡ b [ZMOD m]` says that `m` divides
`b - a`.
-/

/-- The value `c₀ + c₁ b + c₂ b² + ...` of the list `c₀, c₁, c₂, ...` in base `b`. -/
def value (b : ℤ) (L : List ℤ) : ℤ := ∑ i : Fin L.length, L[i] * b ^ (i : ℕ)

/-- The alternating sum `c₀ - c₁ + c₂ - ...` of the list `c₀, c₁, c₂, ...`. -/
def alternating (L : List ℤ) : ℤ := ∑ i : Fin L.length, (-1) ^ (i : ℕ) * L[i]

/-- The digits of the natural number `N` in base `b`, units first, as integers. -/
def digits (b N : ℕ) : List ℤ := (Nat.digits b N).map (fun d : ℕ => (d : ℤ))

theorem value_nil (b : ℤ) : value b [] = 0 := by simp [value]

theorem value_cons (b a : ℤ) (L : List ℤ) : value b (a :: L) = a + b * value b L := by
  unfold value
  rw [Finset.mul_sum]
  refine (Fin.sum_univ_succ (n := L.length) _).trans ?_
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp [pow_succ]
    ring

theorem alternating_nil : alternating [] = 0 := by simp [alternating]

theorem alternating_cons (a : ℤ) (L : List ℤ) : alternating (a :: L) = a - alternating L := by
  unfold alternating
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  refine (Fin.sum_univ_succ (n := L.length) _).trans ?_
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp [pow_succ]

/-- The digits of `N` have the value `N`. -/
theorem value_digits (b N : ℕ) : value b (digits b N) = N := by
  have h : ∀ L : List ℕ, value b (L.map (fun d : ℕ => (d : ℤ))) = (Nat.ofDigits b L : ℕ) := by
    intro L
    induction L with
    | nil => simp [value_nil]
    | cons a L ih => rw [List.map_cons, value_cons, ih, Nat.ofDigits_cons]; push_cast; ring
  rw [digits, h, Nat.ofDigits_digits]

/-- If `m` divides `b - 1`, the value is congruent to the sum. -/
theorem value_modEq_sum {b m : ℤ} (h : m ∣ b - 1) (L : List ℤ) : value b L ≡ L.sum [ZMOD m] := by
  induction L with
  | nil => simp [value_nil]
  | cons a L ih =>
    rw [value_cons, List.sum_cons]
    have hb : b ≡ 1 [ZMOD m] := (Int.modEq_iff_dvd.2 h).symm
    simpa using (hb.mul ih).add_left a

/-- If `m` divides `b + 1`, the value is congruent to the alternating sum. -/
theorem value_modEq_alternating {b m : ℤ} (h : m ∣ b + 1) (L : List ℤ) :
    value b L ≡ alternating L [ZMOD m] := by
  induction L with
  | nil => simp [value_nil, alternating_nil]
  | cons a L ih =>
    rw [value_cons, alternating_cons]
    have hb : b ≡ -1 [ZMOD m] := (Int.modEq_iff_dvd.2 (by simpa using h)).symm
    simpa [sub_eq_add_neg] using (hb.mul ih).add_left a

/-- An exchange of two neighbours changes the alternating sum by `2 (v - u)`, up to the sign. -/
theorem alternating_exchange (A B : List ℤ) (u v : ℤ) :
    alternating (A ++ v :: u :: B) - alternating (A ++ u :: v :: B) = 2 * (v - u) ∨
    alternating (A ++ v :: u :: B) - alternating (A ++ u :: v :: B) = -(2 * (v - u)) := by
  induction A with
  | nil => left; simp only [List.nil_append, alternating_cons]; ring
  | cons a A ih => simp only [List.cons_append, alternating_cons]; omega

/-- The claim `m1`. -/
theorem certificate :
    -- the digits of a natural number have this number as their value
    (∀ N : ℕ, value 10 (digits 10 N) = N) ∧
    -- the value is congruent to the sum of the digits modulo 9
    (∀ L : List ℤ, value 10 L ≡ L.sum [ZMOD 9]) ∧
    -- and to the alternating sum modulo 11
    (∀ L : List ℤ, value 10 L ≡ alternating L [ZMOD 11]) ∧
    -- the correct product
    (4271 * 386 = 1648606) ∧
    -- the alternating sums of 4271, 386 and 1648660
    (alternating (digits 10 4271) = -8 ∧ alternating (digits 10 386) = 1 ∧
      alternating (digits 10 1648660) = -9) ∧
    -- their plain sums
    ((digits 10 4271).sum = 14 ∧ (digits 10 386).sum = 17 ∧ (digits 10 1648660).sum = 31) ∧
    -- the two comparisons
    ((-8 : ℤ) * 1 - (-9) = 1 ∧ ¬ (11 : ℤ) ∣ 1 ∧ (14 : ℤ) * 17 - 31 = 23 * 9) ∧
    -- two different neighbouring digits `u`, `v` are exchanged: the alternating sum changes by a
    -- number that is not a multiple of 11, and the plain sum does not change
    (∀ (A B : List ℤ) (u v : ℤ), 0 ≤ u → u ≤ 9 → 0 ≤ v → v ≤ 9 → u ≠ v →
      ¬ (11 : ℤ) ∣ alternating (A ++ v :: u :: B) - alternating (A ++ u :: v :: B) ∧
      (A ++ v :: u :: B).sum = (A ++ u :: v :: B).sum) ∧
    -- an integer congruent to an even one modulo 10 is even
    (∀ a b : ℤ, a ≡ b [ZMOD 10] → Even b → Even a) ∧
    -- 1 and 16 are congruent modulo 15 (and only one of them is even)
    ((1 : ℤ) ≡ 16 [ZMOD 15] ∧ ¬ Even (1 : ℤ) ∧ Even (16 : ℤ)) := by
  refine ⟨fun N => by exact_mod_cast value_digits 10 N, value_modEq_sum (by norm_num),
    value_modEq_alternating (by norm_num), by norm_num, ?_, ?_, by norm_num, ?_, ?_, by decide⟩
  · simp [digits, alternating_cons, alternating_nil]
  · simp [digits]
  · intro A B u v hu hu' hv hv' huv
    refine ⟨?_, by simp; ring⟩
    rcases alternating_exchange A B u v with h | h <;> rw [h] <;> omega
  · intro a b h hb
    rw [Int.even_iff] at hb ⊢
    unfold Int.ModEq at h
    omega

end Arche.Developments.RemaindersKeep.Claim1

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic

/-!
Certificate for `nt.computation.power`: powers by repeated squaring, and the lower bound for the
number of multiplications. The set has only an associative multiplication, so the powers `a ^ n`
with `n ≥ 1` are defined here, without a neutral element.
-/

namespace Arche.Lessons.Computation.Power

open Finset

variable {S : Type*} [Semigroup S]

/-- The power `a ^ n` for `n ≥ 1`. (The value at `0` has no meaning and is never used.) -/
def pw (a : S) : ℕ → S
  | 0 => a
  | 1 => a
  | n + 2 => pw a (n + 1) * a

lemma pw_succ (a : S) {n : ℕ} (hn : 1 ≤ n) : pw a (n + 1) = pw a n * a := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rfl

/-- Associativity gives the law of exponents. -/
lemma pw_add (a : S) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) : pw a (m + n) = pw a m * pw a n := by
  induction n, hn using Nat.le_induction with
  | base => exact pw_succ a hm
  | succ n hn ih => rw [← add_assoc, pw_succ a (by omega), ih, pw_succ a hn, mul_assoc]

/-! ### The procedure -/

/-- The element `z` together with the multiplications made so far. -/
structure State (S : Type*) where
  z : S
  squarings : ℕ
  others : ℕ

/-- One round: replace `z` by `z * z`, and then by `z * a` if the digit is `1`. -/
def round (a : S) (s : State S) (b : Bool) : State S :=
  if b then ⟨s.z * s.z * a, s.squarings + 1, s.others + 1⟩
  else ⟨s.z * s.z, s.squarings + 1, s.others⟩

/-- The procedure: start with `z = a` and use the digits after the first one, from the left. -/
def run (a : S) (digits : List Bool) : State S := digits.foldl (round a) ⟨a, 0, 0⟩

/-- The digits `b (k-1), …, b 0`, in this order. -/
def after (b : ℕ → Bool) (k : ℕ) : List Bool := (List.range k).reverse.map b

/-- The number whose binary digits are `1` followed by the list. -/
def number (digits : List Bool) : ℕ := digits.foldl (fun N b => 2 * N + b.toNat) 1

lemma after_succ (b : ℕ → Bool) (k : ℕ) : after b (k + 1) = b k :: after b k := by
  simp [after, List.range_succ]

/-- Step 1. One more digit does to the exponent what it does to the binary number. As the list is
arbitrary, this describes `z` after every initial piece `b_k … b_i` of the digits. -/
theorem step_one (a : S) (digits : List Bool) : (run a digits).z = pw a (number digits) := by
  suffices h : ∀ (l : List Bool) (s : State S) (N : ℕ), 1 ≤ N → s.z = pw a N →
      (l.foldl (round a) s).z = pw a (l.foldl (fun N b => 2 * N + b.toNat) N) from
    h digits _ 1 le_rfl rfl
  intro l
  induction l with
  | nil => intro s N _ h; exact h
  | cons b l ih =>
    intro s N hN h
    refine ih _ _ (by show 1 ≤ 2 * N + b.toNat; omega) ?_
    have square : s.z * s.z = pw a (2 * N) := by rw [h, two_mul, pw_add a hN hN]
    cases b
    · simpa [round] using square
    · simp only [round, ite_true, square, Bool.toNat_true]
      exact (pw_succ a (by omega)).symm

/-- The number with the digits `b k = 1, b (k-1), …, b 0` is the sum of the `b i * 2 ^ i`. -/
lemma number_after (b : ℕ → Bool) (k : ℕ) (hk : b k = true) :
    number (after b k) = ∑ i ∈ range (k + 1), (b i).toNat * 2 ^ i := by
  suffices h : ∀ (k N : ℕ), (after b k).foldl (fun N b => 2 * N + b.toNat) N
      = N * 2 ^ k + ∑ i ∈ range k, (b i).toNat * 2 ^ i by
    rw [number, h, sum_range_succ, hk, Bool.toNat_true, add_comm]
  intro k
  induction k with
  | zero => intro N; simp [after]
  | succ k ih => intro N; rw [after_succ, List.foldl_cons, ih, sum_range_succ]; ring

/-- Step 2, the count: one squaring and at most one other multiplication for each digit. -/
theorem step_two (a : S) (digits : List Bool) :
    (run a digits).squarings = digits.length ∧ (run a digits).others ≤ digits.length := by
  suffices h : ∀ (l : List Bool) (s : State S),
      (l.foldl (round a) s).squarings = s.squarings + l.length ∧
      (l.foldl (round a) s).others ≤ s.others + l.length by
    simpa [run] using h digits ⟨a, 0, 0⟩
  intro l
  induction l with
  | nil => intro s; simp
  | cons b l ih =>
    intro s
    obtain ⟨h1, h2⟩ := ih (round a s b)
    rw [List.foldl_cons, List.length_cons]
    cases b <;> simp only [round, ite_true, Bool.false_eq_true, ite_false] at h1 h2 ⊢ <;> omega

/-- `2 ^ k ≤ n < 2 ^ (k+1)` for a number with the digits `b k = 1, …, b 0`. -/
lemma size (b : ℕ → Bool) (k : ℕ) (hk : b k = true) :
    2 ^ k ≤ ∑ i ∈ range (k + 1), (b i).toNat * 2 ^ i ∧
      ∑ i ∈ range (k + 1), (b i).toNat * 2 ^ i < 2 ^ (k + 1) := by
  have small : ∀ j, ∑ i ∈ range j, (b i).toNat * 2 ^ i < 2 ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [sum_range_succ, pow_succ]
      have : (b j).toNat * 2 ^ j ≤ 1 * 2 ^ j := Nat.mul_le_mul_right _ (Bool.toNat_le _)
      omega
  refine ⟨?_, small _⟩
  rw [sum_range_succ, hk, Bool.toNat_true, one_mul]
  exact Nat.le_add_left _ _

/-- Every `n ≥ 1` has such binary digits. -/
theorem digits_exist {n : ℕ} (hn : 1 ≤ n) : ∃ (k : ℕ) (b : ℕ → Bool), b k = true ∧
    n = ∑ i ∈ range (k + 1), (b i).toNat * 2 ^ i := by
  have cut : ∀ j, ∑ i ∈ range j, (n.testBit i).toNat * 2 ^ i = n % 2 ^ j := by
    intro j
    induction j with
    | zero => simp [Nat.mod_one]
    | succ j ih =>
      rw [sum_range_succ, ih, Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
      rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ j) with h | h <;> simp [h]
  have full := cut (Nat.log 2 n + 1)
  rw [Nat.mod_eq_of_lt (Nat.lt_pow_succ_log_self one_lt_two n)] at full
  refine ⟨Nat.log 2 n, n.testBit, ?_, full.symm⟩
  by_contra h
  rw [Bool.not_eq_true] at h
  rw [sum_range_succ, h, Bool.toNat_false, zero_mul, add_zero, cut] at full
  have := Nat.mod_lt n (pow_pos two_pos (Nat.log 2 n))
  have := Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  omega

/-- `nt.computation.power.proof`, part (a). -/
theorem power_a (a : S) (n k : ℕ) (b : ℕ → Bool) (hk : b k = true)
    (hn : n = ∑ i ∈ range (k + 1), (b i).toNat * 2 ^ i) :
    k = ⌊Real.logb 2 n⌋₊ ∧
    (run a (after b k)).z = pw a n ∧
    (run a (after b k)).squarings = k ∧
    (run a (after b k)).others ≤ k ∧
    ((run a (after b k)).squarings + (run a (after b k)).others : ℝ) ≤ 2 * Real.logb 2 n := by
  obtain ⟨low, high⟩ := size b k hk
  rw [← hn] at low high
  have npos : 0 < n := lt_of_lt_of_le (by positivity) low
  have len : (after b k).length = k := by simp [after]
  obtain ⟨c1, c2⟩ := step_two a (after b k)
  rw [len] at c1 c2
  have klog : (k : ℝ) ≤ Real.logb 2 n := by
    rw [Real.le_logb_iff_rpow_le one_lt_two (by exact_mod_cast npos), Real.rpow_natCast]
    exact_mod_cast low
  have logk : Real.logb 2 n < k + 1 := by
    rw [Real.logb_lt_iff_lt_rpow one_lt_two (by exact_mod_cast npos)]
    exact_mod_cast high
  refine ⟨((Nat.floor_eq_iff (le_trans (Nat.cast_nonneg k) klog)).2 ⟨klog, logk⟩).symm,
    ?_, c1, c2, ?_⟩
  · rw [step_one, number_after b k hk, ← hn]
  · have h2 : ((run a (after b k)).others : ℝ) ≤ k := by exact_mod_cast c2
    rw [c1]
    linarith

/-! ### The lower bound -/

/-- A sequence of `J` multiplications that starts with `a` alone: `x 0 = a`, and `x j`, the result
of the `j`-th multiplication, is a product of two elements found before. -/
def Found (a : S) (J : ℕ) (x : ℕ → S) : Prop :=
  x 0 = a ∧ ∀ j, 1 ≤ j → j ≤ J → ∃ i < j, ∃ i' < j, x j = x i * x i'

/-- Step 3, `nt.computation.power.proof`, part (b), the range of the exponents. The elements found
with at most `j` multiplications are `x 0, …, x j`. -/
theorem power_b_range (a : S) {J : ℕ} {x : ℕ → S} (hx : Found a J x) :
    ∀ j ≤ J, ∀ i ≤ j, ∃ m, 1 ≤ m ∧ m ≤ 2 ^ j ∧ x i = pw a m := by
  intro j
  induction j with
  | zero =>
    intro _ i hi
    obtain rfl : i = 0 := by omega
    exact ⟨1, le_rfl, by simp, hx.1⟩
  | succ j ih =>
    intro hj i hi
    rcases Nat.lt_or_ge i (j + 1) with h | h
    · obtain ⟨m, h1, h2, h3⟩ := ih (by omega) i (by omega)
      exact ⟨m, h1, h2.trans (Nat.pow_le_pow_right two_pos (by omega)), h3⟩
    · obtain rfl : i = j + 1 := by omega
      obtain ⟨u, hu, v, hv, huv⟩ := hx.2 (j + 1) (by omega) hj
      obtain ⟨m, h1, h2, h3⟩ := ih (by omega) u (by omega)
      obtain ⟨m', h1', h2', h3'⟩ := ih (by omega) v (by omega)
      refine ⟨m + m', by omega, by rw [pow_succ]; omega, ?_⟩
      rw [huv, h3, h3', pw_add a h1 h1']

/-- `nt.computation.power.proof`, part (b), the lower bound: if `a, …, a ^ n` are different from
each other and from all later powers, then `a ^ n` needs at least `log₂ n` multiplications. -/
theorem power_b_bound (a : S) {n : ℕ} (hn : 1 ≤ n)
    (different : ∀ i m, 1 ≤ i → i ≤ n → i < m → pw a i ≠ pw a m)
    {J : ℕ} {x : ℕ → S} (hx : Found a J x) {i : ℕ} (hi : i ≤ J) (found : x i = pw a n) :
    Real.logb 2 n ≤ J := by
  obtain ⟨m, h1, h2, h3⟩ := power_b_range a hx J le_rfl i hi
  have hm : m = n := by
    rcases lt_trichotomy m n with h | h | h
    · exact absurd (h3.symm.trans found) (different m n h1 h.le h)
    · exact h
    · exact absurd (found.symm.trans h3) (different n m hn le_rfl h)
  rw [hm] at h2
  rw [Real.logb_le_iff_le_rpow one_lt_two (by exact_mod_cast hn), Real.rpow_natCast]
  exact_mod_cast h2

/-- `nt.computation.power.proof`: both parts together, for every `n ≥ 1`. -/
theorem power (a : S) (n : ℕ) (hn : 1 ≤ n) :
    ((∃ (k : ℕ) (b : ℕ → Bool), b k = true ∧ n = ∑ i ∈ range (k + 1), (b i).toNat * 2 ^ i) ∧
      ∀ (k : ℕ) (b : ℕ → Bool), b k = true → n = ∑ i ∈ range (k + 1), (b i).toNat * 2 ^ i →
        k = ⌊Real.logb 2 n⌋₊ ∧ (run a (after b k)).z = pw a n ∧
        (run a (after b k)).squarings = k ∧ (run a (after b k)).others ≤ k ∧
        ((run a (after b k)).squarings + (run a (after b k)).others : ℝ) ≤ 2 * Real.logb 2 n) ∧
    (∀ (J : ℕ) (x : ℕ → S), Found a J x →
      (∀ j ≤ J, ∀ i ≤ j, ∃ m, 1 ≤ m ∧ m ≤ 2 ^ j ∧ x i = pw a m) ∧
      ((∀ i m, 1 ≤ i → i ≤ n → i < m → pw a i ≠ pw a m) →
        ∀ i ≤ J, x i = pw a n → Real.logb 2 n ≤ J)) :=
  ⟨⟨digits_exist hn, fun k b hk h => power_a a n k b hk h⟩, fun _ _ hx =>
    ⟨power_b_range a hx, fun different _ hi found => power_b_bound a hn different hx hi found⟩⟩

/-- The example `13 = 1101₂` of the statement: `z` is `a`, `a³`, `a⁶`, `a¹³`, with three squarings
and two other multiplications. -/
example (a : S) : (run a []).z = pw a 1 ∧ (run a [true]).z = pw a 3 ∧
    (run a [true, false]).z = pw a 6 ∧ (run a [true, false, true]).z = pw a 13 ∧
    (run a [true, false, true]).squarings = 3 ∧ (run a [true, false, true]).others = 2 :=
  ⟨step_one a _, step_one a _, step_one a _, step_one a _, rfl, rfl⟩

end Arche.Lessons.Computation.Power

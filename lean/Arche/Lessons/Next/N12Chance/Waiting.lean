import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Waiting times

A countable probability space (`prob.chance.discrete`), the mean of a whole number read from its
tails, and the game with the win `2 ^ n`.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N12Chance.Waiting
open Finset
open scoped ENNReal

/-- Outcomes with weights whose sum is one. The sum in `[0, ∞]` is the least upper bound of the
finite sums. -/
structure Space (Ω : Type) where
  w : Ω → ℝ≥0∞
  total : ∑' i, w i = 1

variable {Ω : Type} (p : Space Ω)

/-- The probability of an event. -/
def P (A : Set Ω) : ℝ≥0∞ := ∑' i, A.indicator p.w i

/-- The expectation of a variable with values in `[0, ∞]`. -/
def mean (X : Ω → ℝ≥0∞) : ℝ≥0∞ := ∑' i, X i * p.w i

/-- Step 1. The number `N` is the sum of the numbers `c_n`, which are `1` for `n ≤ N`. -/
theorem column (N : ℕ) : (N : ℝ≥0∞) = ∑' n : ℕ, if n + 1 ≤ N then 1 else 0 := by
  rw [tsum_eq_sum (s := range N) fun n hn => ite_eq_right (by simpa using hn),
    sum_congr rfl fun n hn => ite_eq_left (Nat.succ_le_of_lt (mem_range.mp hn))]
  simp

/-- `prob.chance.tail-sum.proof`. The index `n` of the sums runs from `0`, so the first sum has the
terms `P(N ≥ 1), P(N ≥ 2), …`. -/
theorem tail_sum (N : Ω → ℕ) :
    mean p (fun i => N i) = ∑' n : ℕ, P p {i | n + 1 ≤ N i} ∧
    mean p (fun i => N i) = ∑' n : ℕ, P p {i | n < N i} := by
  have first : mean p (fun i => N i) = ∑' n : ℕ, P p {i | n + 1 ≤ N i} := by
    calc mean p (fun i => N i)
        = ∑' i, ∑' n : ℕ, (if n + 1 ≤ N i then 1 else 0) * p.w i := by
          refine tsum_congr fun i => ?_
          rw [ENNReal.tsum_mul_right, ← column]
      _ = ∑' n : ℕ, ∑' i, (if n + 1 ≤ N i then 1 else 0) * p.w i := tsum_comm
      _ = _ := by
          refine tsum_congr fun n => tsum_congr fun i => ?_
          simp [Set.indicator_apply]
  -- `N ≥ n` means the same as `N > n - 1`
  exact ⟨first, first⟩

/-! ## Sums from a place on -/

theorem sum_from (f : ℕ → ℝ≥0∞) (m : ℕ) :
    ∑' k, (if m ≤ k then f k else 0) = ∑' j, f (m + j) := by
  rw [← (add_right_injective m).tsum_eq (f := fun k => if m ≤ k then f k else 0)]
  · simp
  · intro k hk
    have : m ≤ k := by by_contra h; simp [h] at hk
    exact ⟨k - m, by simp; omega⟩

theorem halves (m : ℕ) : ∑' j, (2⁻¹ : ℝ≥0∞) ^ (m + j + 1) = 2⁻¹ ^ m := by
  simp_rw [add_assoc, pow_add _ m]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv,
    ENNReal.inv_mul_cancel (by simp) (by simp), mul_one]

/-- The first `b` terms and the others. -/
theorem split (f : ℕ → ℝ≥0∞) (b : ℕ) : ∑ k ∈ range b, f k + ∑' j, f (j + b) = ∑' k, f k :=
  Summable.sum_add_tsum_nat_add' CompleteLattice.summable

/-- Words of any length, with one weight for each letter. -/
theorem sum_words {α : Type} [Fintype α] (c : α → ℝ≥0∞) (g : ℕ → ℝ≥0∞) :
    ∑' l : List α, (l.map c).prod * g l.length = ∑' m, (∑ x, c x) ^ m * g m := by
  rw [← List.equivSigmaTuple.symm.tsum_eq, tsum_sigma']
  refine tsum_congr fun m => ?_
  rw [tsum_fintype, Fintype.sum_pow, sum_mul]
  refine sum_congr rfl fun f _ => ?_
  simp [List.equivSigmaTuple, List.map_ofFn, List.prod_ofFn]

/-- The first head. The outcome `k` says that the first head comes at toss `k + 1`; its weight is
`2 ^ (-(k + 1))`. -/
def firstHead : Space ℕ where
  w k := 2⁻¹ ^ (k + 1)
  total := by simpa using halves 0

theorem cancel (n : ℕ) : (2 : ℝ≥0∞) ^ n * 2⁻¹ ^ n = 1 := by
  rw [← mul_pow, ENNReal.mul_inv_cancel (by simp) (by simp), one_pow]

/-! ## The game -/

/-- The win, if the first head comes at toss `k + 1`. -/
def win (k : ℕ) : ℝ≥0∞ := 2 ^ (k + 1)

/-- What a bank with `2 ^ b` coins pays. -/
def paid (b k : ℕ) : ℝ≥0∞ := min (win k) (2 ^ b)

theorem mean_win : mean firstHead win = ∞ := by
  -- every term is one
  have (k : ℕ) : win k * firstHead.w k = 1 := cancel (k + 1)
  simp only [mean, this]
  exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero

theorem mean_paid (b : ℕ) : mean firstHead (paid b) = b + 1 := by
  have small (k : ℕ) (h : k < b) : paid b k * firstHead.w k = 1 := by
    rw [paid, win, min_eq_left (pow_le_pow_right₀ (by norm_num) h)]
    exact cancel (k + 1)
  have large (j : ℕ) : paid b (j + b) = 2 ^ b := by
    rw [paid, win, min_eq_right (pow_le_pow_right₀ (by norm_num) (by omega))]
  rw [mean, ← split _ b,
    sum_congr rfl fun k hk => small k (mem_range.mp hk)]
  simp_rw [large]
  rw [ENNReal.tsum_mul_left]
  have : ∑' j, firstHead.w (j + b) = 2⁻¹ ^ b := by
    rw [← halves b]
    exact tsum_congr fun j => by rw [firstHead, add_comm j b]
  rw [this, cancel]
  simp

theorem win_small : P firstHead {k | win k ≤ 16} = 1 - 2⁻¹ ^ 4 ∧
    (1 - 2⁻¹ ^ 4 : ℝ≥0∞) = 15 / 16 := by
  have e (k : ℕ) : win k ≤ 16 ↔ k ∈ range 4 := by
    have : win k ≤ 16 ↔ 2 ^ (k + 1) ≤ 2 ^ 4 := by rw [win]; norm_cast
    rw [this, Nat.pow_le_pow_iff_right (by norm_num), mem_range]
    omega
  have whole := split firstHead.w 4
  have rest : ∑' j, firstHead.w (j + 4) = 2⁻¹ ^ 4 := by
    rw [← halves 4]
    exact tsum_congr fun j => by rw [firstHead, add_comm j 4]
  rw [rest, firstHead.total] at whole
  constructor
  · rw [P, tsum_eq_sum (s := range 4) fun k hk => Set.indicator_of_notMem (by simpa [e] using hk) _,
      sum_congr rfl fun k hk => Set.indicator_of_mem ((e k).mpr hk) _]
    exact ENNReal.eq_sub_of_add_eq (by simp) whole
  · rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by finiteness),
      ENNReal.toReal_sub_of_le (pow_le_one₀ (by simp) (by simp)) (by simp)]
    norm_num

/-- `prob.chance.eg-petersburg`. The win has the mean `∞` and is at most `16` with the probability
`15/16`. If the bank has `2 ^ b` coins, the mean payment is `b + 1`: for `b = 20`, about a million
coins, it is `21`, and for a bank `2 ^ 20` times richer it is `41`. -/
theorem petersburg :
    mean firstHead win = ∞ ∧
    (P firstHead {k | win k ≤ 16} = 1 - 2⁻¹ ^ 4 ∧ (1 - 2⁻¹ ^ 4 : ℝ≥0∞) = 15 / 16) ∧
    (∀ b : ℕ, 1 ≤ b → mean firstHead (paid b) = b + 1) ∧
    mean firstHead (paid 20) = 21 ∧ mean firstHead (paid 40) = 41 ∧
    2 ^ 20 = 1048576 ∧ 2 ^ 40 = 2 ^ 20 * 2 ^ 20 := by
  refine ⟨mean_win, win_small, fun b _ => mean_paid b, ?_, ?_, by norm_num, by norm_num⟩
  · rw [mean_paid]; norm_num
  · rw [mean_paid]; norm_num

end Arche.Lessons.Next.N12Chance.Waiting

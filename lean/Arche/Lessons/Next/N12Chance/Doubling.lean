import Arche.Lessons.Next.N12Chance.Waiting

/-!
# Double the stake until you win

Each bet has the expectation `0`, and their sum is `1` for every outcome.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N12Chance.Doubling
open Finset Waiting
open scoped ENNReal

variable {Ω : Type} (p : Space Ω)

/-- The variable has an expectation: the mean of its absolute value is finite. -/
def HasMean (X : Ω → ℝ) : Prop := mean p (fun i => ENNReal.ofReal |X i|) < ∞

/-- The expectation of a real variable. -/
def E (X : Ω → ℝ) : ℝ := ∑' i, X i * (p.w i).toReal

/-- The refuted claim for one space and one sequence of bets. -/
def Claim (X : ℕ → Ω → ℝ) : Prop :=
  (∀ n, HasMean p (X n)) → (∀ n, E p (X n) = 0) → (∀ i, {n | X n i ≠ 0}.Finite) →
    HasMean p (fun i => ∑' n, X n i) → E p (fun i => ∑' n, X n i) = 0

theorem w_ne_top (i : Ω) : p.w i ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (p.total ▸ le_tsum p.w i)

theorem P_ne_top (A : Set Ω) : P p A ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top
    (p.total ▸ tsum_le_tsum fun i => Set.indicator_le_self _ _ i)

/-- A variable with the value `a` on `A`, `b` on `B` and `0` elsewhere. -/
theorem two_values (A B : Set Ω) (a b : ℝ) :
    E p (fun i => A.indicator (fun _ => a) i + B.indicator (fun _ => b) i) =
      a * (P p A).toReal + b * (P p B).toReal := by
  have fin (A : Set Ω) (i : Ω) : A.indicator p.w i ≠ ∞ :=
    ne_top_of_le_ne_top (w_ne_top p i) (Set.indicator_le_self _ _ i)
  have s (A : Set Ω) := ENNReal.summable_toReal (P_ne_top p A)
  rw [P, P, ENNReal.tsum_toReal_eq (fin A), ENNReal.tsum_toReal_eq (fin B), ← tsum_mul_left,
    ← tsum_mul_left, ← ((s A).mul_left a).tsum_add ((s B).mul_left b)]
  refine tsum_congr fun i => ?_
  by_cases h : i ∈ A <;> by_cases k : i ∈ B <;> simp [h, k, add_mul]

/-! ## The bets. The outcome `k` is a first head at toss `k + 1`. -/

/-- What the player wins in toss `n + 1`. -/
def bet (n k : ℕ) : ℝ := if k = n then 2 ^ n else if n < k then -2 ^ n else 0

theorem at_toss (n : ℕ) : P firstHead {k | k = n} = 2⁻¹ ^ (n + 1) := by
  rw [P, tsum_eq_single n fun k hk => Set.indicator_of_notMem (by simpa using hk) _]
  simp [firstHead]

theorem after_toss (n : ℕ) : P firstHead {k | n < k} = 2⁻¹ ^ (n + 1) := by
  rw [← halves (n + 1), ← sum_from (fun k => 2⁻¹ ^ (k + 1)) (n + 1)]
  exact tsum_congr fun k => by simp [Set.indicator_apply, firstHead]

theorem bet_fair (n : ℕ) : E firstHead (bet n) = 0 := by
  have : bet n = fun k => ({k | k = n} : Set ℕ).indicator (fun _ => (2 : ℝ) ^ n) k +
      ({k | n < k} : Set ℕ).indicator (fun _ => -(2 : ℝ) ^ n) k := by
    funext k
    rcases lt_trichotomy k n with h | h | h
    · simp [bet, h.ne, h.not_gt]
    · simp [bet, h]
    · simp [bet, h.ne', h]
  rw [this, two_values, at_toss, after_toss]
  ring

theorem bet_size (n : ℕ) : mean firstHead (fun k => ENNReal.ofReal |bet n k|) = 1 := by
  have e (k : ℕ) : ENNReal.ofReal |bet n k| * firstHead.w k =
      2 ^ n * if n ≤ k then 2⁻¹ ^ (k + 1) else 0 := by
    have pow : ENNReal.ofReal ((2 : ℝ) ^ n) = 2 ^ n := by
      rw [ENNReal.ofReal_pow (by norm_num)]; norm_num
    rcases lt_trichotomy k n with h | h | h
    · simp [bet, h.ne, h.not_gt, h.not_ge]
    · simp [bet, h, pow, firstHead]
    · simp [bet, h.ne', h, h.le, pow, firstHead]
  simp_rw [mean, e]
  rw [ENNReal.tsum_mul_left, sum_from, halves, cancel]

theorem only_first (k n : ℕ) (h : n ∉ range (k + 1)) : bet n k = 0 := by
  have : k < n := by simpa using h
  simp [bet, this.ne, this.not_gt]

/-- The loss before the win. -/
theorem lost (k : ℕ) : ∑ n ∈ range k, -bet n k = 2 ^ k - 1 := by
  rw [← geom_sum_eq_sub k]
  exact sum_congr rfl fun n hn => by
    have := mem_range.mp hn
    simp [bet, this.ne', this]
where
  geom_sum_eq_sub (k : ℕ) : ∑ n ∈ range k, (2 : ℝ) ^ n = 2 ^ k - 1 := by
    rw [geom_sum_eq (by norm_num)]; norm_num

theorem total_win (k : ℕ) : ∑' n, bet n k = 1 := by
  rw [tsum_eq_sum (only_first k), sum_range_succ]
  have := lost k
  rw [sum_neg_distrib] at this
  have last : bet k k = 2 ^ k := by simp [bet]
  linarith

theorem lost_mean : mean firstHead (fun k => ENNReal.ofReal (∑ n ∈ range k, -bet n k)) = ∞ := by
  have big (j : ℕ) : (2⁻¹ : ℝ≥0∞) ^ 2 ≤
      ENNReal.ofReal (∑ n ∈ range (j + 1), -bet n (j + 1)) * firstHead.w (j + 1) := by
    have : (2 : ℝ≥0∞) ^ j ≤ ENNReal.ofReal (∑ n ∈ range (j + 1), -bet n (j + 1)) := by
      rw [lost, show (2 : ℝ≥0∞) ^ j = ENNReal.ofReal (2 ^ j) by
        rw [ENNReal.ofReal_pow (by norm_num)]; norm_num]
      refine ENNReal.ofReal_le_ofReal ?_
      have : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
      rw [pow_succ]
      linarith
    refine le_trans (le_of_eq ?_) (mul_le_mul_left this _)
    change _ = 2 ^ j * 2⁻¹ ^ (j + 1 + 1)
    rw [add_assoc, pow_add _ j, ← mul_assoc, cancel, one_mul]
  rw [mean, ← split _ 1, eq_top_iff]
  refine le_trans ?_ le_add_self
  rw [← ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) (c := 2⁻¹ ^ 2) (by simp)]
  exact tsum_le_tsum big

/-! ## What is true -/

theorem summable_of_hasMean {X : Ω → ℝ} (h : HasMean p X) :
    Summable fun i => X i * (p.w i).toReal := by
  refine Summable.of_abs ((ENNReal.summable_toReal h.ne).congr fun i => ?_)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), abs_mul,
    abs_of_nonneg ENNReal.toReal_nonneg]

/-- Finitely many bets. -/
theorem finite_sum {ι : Type} (s : Finset ι) (X : ι → Ω → ℝ) (h : ∀ n ∈ s, HasMean p (X n)) :
    E p (fun i => ∑ n ∈ s, X n i) = ∑ n ∈ s, E p (X n) := by
  simp only [E, sum_mul]
  exact Summable.tsum_finsetSum fun n hn => summable_of_hasMean p (h n hn)

/-- The player who has to stop after `k` bets wins `1` if the first head comes in time. -/
theorem stopped_win {k j : ℕ} (h : j < k) : ∑ n ∈ range k, bet n j = 1 := by
  rw [← total_win j, tsum_eq_sum (only_first j)]
  exact (sum_subset (range_subset_range.mpr h) fun n _ hn => only_first j n hn).symm

/-- Otherwise all `k` bets are lost. -/
theorem stopped_loss {k j : ℕ} (h : k ≤ j) : ∑ n ∈ range k, bet n j = -(2 ^ k - 1) := by
  rw [← lost k, sum_neg_distrib, neg_neg]
  refine sum_congr rfl fun n hn => ?_
  have hk := mem_range.mp hn
  have hj := hk.trans_le h
  simp [bet, hk, hk.ne', hj, hj.ne']

theorem loss_ne_win (k : ℕ) : -((2 : ℝ) ^ k - 1) ≠ 1 := by
  have : (0 : ℝ) < 2 ^ k := by positivity
  intro h
  linarith

/-- No head in the first `k` tosses. -/
theorem no_head (k : ℕ) : P firstHead {j | k ≤ j} = 2⁻¹ ^ k := by
  rw [← halves k, ← sum_from (fun j => 2⁻¹ ^ (j + 1)) k]
  exact tsum_congr fun j => by simp [Set.indicator_apply, firstHead]

/-- The player who has to stop after `k` bets plays a fair game. -/
theorem stopped (k : ℕ) :
    P firstHead {j | ∑ n ∈ range k, bet n j = 1} = 1 - 2⁻¹ ^ k ∧
    P firstHead {j | ∑ n ∈ range k, bet n j = -(2 ^ k - 1)} = 2⁻¹ ^ k ∧
    HasMean firstHead (fun j => ∑ n ∈ range k, bet n j) ∧
    E firstHead (fun j => ∑ n ∈ range k, bet n j) = 0 := by
  have means (n) : HasMean firstHead (bet n) := by
    rw [HasMean, bet_size]; exact ENNReal.one_lt_top
  have win : {j | ∑ n ∈ range k, bet n j = 1} = {j | k ≤ j}ᶜ := by
    ext j
    rcases lt_or_ge j k with h | h
    · simp [stopped_win h, h]
    · simp [stopped_loss h, h]
  have loss : {j | ∑ n ∈ range k, bet n j = -(2 ^ k - 1)} = {j | k ≤ j} := by
    ext j
    rcases lt_or_ge j k with h | h
    · exact iff_of_false (fun e => loss_ne_win k ((stopped_win h).symm.trans e).symm) h.not_ge
    · simp [stopped_loss h, h]
  have both : P firstHead {j | k ≤ j}ᶜ + P firstHead {j | k ≤ j} = 1 := by
    rw [P, P, ← tsum_add, ← firstHead.total]
    exact tsum_congr fun j => Set.indicator_compl_add_self_apply _ _ j
  refine ⟨?_, by rw [loss, no_head], ?_, ?_⟩
  · rw [win, ← no_head k]
    exact ENNReal.eq_sub_of_add_eq (P_ne_top firstHead _) both
  · refine lt_of_le_of_lt (b := ∑ n ∈ range k, mean firstHead
      (fun j => ENNReal.ofReal |bet n j|)) ?_ (ENNReal.sum_lt_top.mpr fun n _ => means n)
    unfold mean
    rw [← Summable.tsum_finsetSum fun n _ => CompleteLattice.summable]
    refine tsum_le_tsum fun j => ?_
    rw [← sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun n _ => abs_nonneg _]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (abs_sum_le_sum_abs _ _)) _
  · rw [finite_sum firstHead (range k) bet fun n _ => means n]
    exact sum_eq_zero fun n _ => bet_fair n

/-- Infinitely many bets whose mean sizes have a finite sum. -/
theorem infinite_sum (X : ℕ → Ω → ℝ)
    (h : ∑' n, mean p (fun i => ENNReal.ofReal |X n i|) < ∞) :
    HasMean p (fun i => ∑' n, X n i) ∧ E p (fun i => ∑' n, X n i) = ∑' n, E p (X n) := by
  have both : ∑' z : ℕ × Ω, ENNReal.ofReal |X z.1 z.2| * p.w z.2 ≠ ∞ := by
    rw [tsum_prod (f := fun n i => ENNReal.ofReal |X n i| * p.w i)]
    exact h.ne
  have s : Summable (Function.uncurry fun n i => X n i * (p.w i).toReal) := by
    refine Summable.of_abs ((ENNReal.summable_toReal both).congr fun z => ?_)
    simp only [Function.uncurry]
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), abs_mul,
      abs_of_nonneg ENNReal.toReal_nonneg]
  constructor
  · refine lt_of_le_of_lt ?_ h
    unfold mean
    rw [tsum_comm]
    refine tsum_le_tsum fun i => ?_
    rw [ENNReal.tsum_mul_right]
    refine mul_le_mul_left ?_ _
    simp only [← Real.eNorm_eq_ofReal_abs]
    exact eNorm_tsum_le_tsum_eNorm
  · simp only [E, ← tsum_mul_right]
    exact s.tsum_comm

/-- `prob.chance.false-infinite-sum.witness`. The bets satisfy all hypotheses of the claim, their
sum is `1` for every outcome, and `E(S) = 1`. The mean sizes are `1`, so that their sum is `∞`, and
the loss before the win, `2 ^ k - 1`, has the mean `∞`. The player who has to stop after `k` bets
wins `1` with the probability `1 - 2 ^ (-k)`, loses `2 ^ k - 1` with the probability `2 ^ (-k)`, and
has the expectation `0`. -/
theorem doubling :
    ¬ (∀ (Ω : Type) (_ : Countable Ω) (p : Space Ω) (X : ℕ → Ω → ℝ), Claim p X) ∧
    (∀ n, HasMean firstHead (bet n) ∧ E firstHead (bet n) = 0) ∧
    (∀ k, {n | bet n k ≠ 0}.Finite ∧ ∑' n, bet n k = 1) ∧
    HasMean firstHead (fun k => ∑' n, bet n k) ∧ E firstHead (fun k => ∑' n, bet n k) = 1 ∧
    (∀ n, mean firstHead (fun k => ENNReal.ofReal |bet n k|) = 1) ∧
    ∑' n, mean firstHead (fun k => ENNReal.ofReal |bet n k|) = ∞ ∧
    (∀ k, ∑ n ∈ range k, -bet n k = 2 ^ k - 1) ∧
    mean firstHead (fun k => ENNReal.ofReal (∑ n ∈ range k, -bet n k)) = ∞ ∧
    (∀ k : ℕ, P firstHead {j | ∑ n ∈ range k, bet n j = 1} = 1 - 2⁻¹ ^ k ∧
      P firstHead {j | ∑ n ∈ range k, bet n j = -(2 ^ k - 1)} = 2⁻¹ ^ k ∧
      HasMean firstHead (fun j => ∑ n ∈ range k, bet n j) ∧
      E firstHead (fun j => ∑ n ∈ range k, bet n j) = 0) := by
  have means (n) : HasMean firstHead (bet n) := by
    rw [HasMean, bet_size]; exact ENNReal.one_lt_top
  have fin (k) : {n | bet n k ≠ 0}.Finite :=
    (range (k + 1)).finite_toSet.subset fun n hn => by
      by_contra h
      exact hn (only_first k n h)
  have sumMean : HasMean firstHead (fun k => ∑' n, bet n k) := by
    simp [HasMean, total_win, mean, firstHead.total]
  have sumE : E firstHead (fun k => ∑' n, bet n k) = 1 := by
    simp only [E, total_win, one_mul]
    rw [← ENNReal.tsum_toReal_eq (w_ne_top firstHead), firstHead.total, ENNReal.toReal_one]
  refine ⟨fun claim => ?_, fun n => ⟨means n, bet_fair n⟩, fun k => ⟨fin k, total_win k⟩,
    sumMean, sumE, bet_size, ?_, lost, lost_mean, stopped⟩
  · have := claim ℕ inferInstance firstHead bet means bet_fair fin sumMean
    rw [sumE] at this
    exact one_ne_zero this
  · simp_rw [bet_size]
    exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero

end Arche.Lessons.Next.N12Chance.Doubling

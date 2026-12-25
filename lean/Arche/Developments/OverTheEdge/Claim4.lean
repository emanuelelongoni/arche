import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.OverTheEdge.Claim4

/-!
Certificate for the claim `m4` of `dev.ana.series.blocks.over-the-edge`, stated in the section
"Only the numbers 1, 2, 4, 8".
-/

open Filter Topology Finset

/-- The partial sum `a 1 + … + a n`. -/
def S (a : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ Icc 1 n, a i

/-- The sum of the first `n` terms of `a 1 + 2 * a 2 + 4 * a 4 + 8 * a 8 + ⋯`. -/
def D (a : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ range n, 2 ^ k * a (2 ^ k)

/-- The sum of all `a n` has a value. -/
def HasValue (a : ℕ → ℝ) : Prop := ∃ s, Tendsto (S a) atTop (𝓝 s)

theorem S_succ (a : ℕ → ℝ) (n : ℕ) : S a (n + 1) = S a n + a (n + 1) :=
  sum_Icc_succ_top (by omega) a

theorem S_block (a : ℕ → ℝ) {m k : ℕ} (h : m ≤ k) : S a k = S a m + ∑ i ∈ Ioc m k, a i := by
  induction k, h using Nat.le_induction with
  | base => simp
  | succ k hk ih => rw [S_succ, ih, sum_Ioc_succ_top (by omega)]; ring

theorem S_mono {a : ℕ → ℝ} (h0 : ∀ n ≥ 1, 0 ≤ a n) : Monotone (S a) :=
  monotone_nat_of_le_succ fun n => by rw [S_succ]; linarith [h0 (n + 1) (by omega)]

theorem anti {a : ℕ → ℝ} (hd : ∀ n ≥ 1, a (n + 1) ≤ a n) {m n : ℕ} (hm : 1 ≤ m) (h : m ≤ n) :
    a n ≤ a m := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih => exact (hd n (by omega)).trans ih

/-- The block that begins with `a (2^k)` is at most `2^k * a (2^k)`. -/
theorem upper {a : ℕ → ℝ} (hd : ∀ n ≥ 1, a (n + 1) ≤ a n) (k : ℕ) :
    ∑ i ∈ Ioc (2 ^ k - 1) (2 ^ (k + 1) - 1), a i ≤ 2 ^ k * a (2 ^ k) := by
  have pos : 0 < (2 : ℕ) ^ k := by positivity
  have := sum_le_card_nsmul (Ioc (2 ^ k - 1) (2 ^ (k + 1) - 1)) a (a (2 ^ k)) fun i hi =>
    anti hd pos (by have := (mem_Ioc.1 hi).1; omega)
  rw [Nat.card_Ioc, show 2 ^ (k + 1) - 1 - (2 ^ k - 1) = 2 ^ k by rw [pow_succ]; omega,
    nsmul_eq_mul] at this
  exact_mod_cast this

/-- `2^(k+1) * a (2^(k+1))` is at most twice the block that ends with it. -/
theorem lower {a : ℕ → ℝ} (hd : ∀ n ≥ 1, a (n + 1) ≤ a n) (k : ℕ) :
    2 ^ (k + 1) * a (2 ^ (k + 1)) ≤ 2 * ∑ i ∈ Ioc (2 ^ k) (2 ^ (k + 1)), a i := by
  have pos : 0 < (2 : ℕ) ^ k := by positivity
  have := card_nsmul_le_sum (Ioc (2 ^ k) (2 ^ (k + 1))) a (a (2 ^ (k + 1))) fun i hi =>
    anti hd (by have := (mem_Ioc.1 hi).1; omega) (mem_Ioc.1 hi).2
  rw [Nat.card_Ioc, show 2 ^ (k + 1) - 2 ^ k = 2 ^ k by rw [pow_succ]; omega, nsmul_eq_mul] at this
  push_cast at this
  rw [pow_succ (2 : ℝ)]
  linarith

theorem S_le_D {a : ℕ → ℝ} (h0 : ∀ n ≥ 1, 0 ≤ a n) (hd : ∀ n ≥ 1, a (n + 1) ≤ a n) (n : ℕ) :
    S a n ≤ D a n := by
  have h : ∀ k, S a (2 ^ k - 1) ≤ D a k := by
    intro k
    induction k with
    | zero => simp [S, D]
    | succ k ih =>
      rw [S_block a (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k)) 1),
        D, sum_range_succ]
      exact add_le_add ih (upper hd k)
  exact (S_mono h0 (Nat.le_sub_one_of_lt Nat.lt_two_pow_self)).trans (h n)

theorem D_le_S {a : ℕ → ℝ} (h0 : ∀ n ≥ 1, 0 ≤ a n) (hd : ∀ n ≥ 1, a (n + 1) ≤ a n) (n : ℕ) :
    D a (n + 1) ≤ 2 * S a (2 ^ n) := by
  induction n with
  | zero => simp [S, D]; linarith [h0 1 le_rfl]
  | succ n ih =>
    rw [S_block a (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n)), D, sum_range_succ, mul_add]
    exact add_le_add ih (lower hd n)

/-- With no negative term, a bound for the partial sums gives a value that is not larger. -/
theorem value_of_bound {a : ℕ → ℝ} {B : ℝ} (h0 : ∀ n ≥ 1, 0 ≤ a n) (h : ∀ n, S a n ≤ B) :
    ∃ s ≤ B, Tendsto (S a) atTop (𝓝 s) :=
  have t := tendsto_atTop_ciSup (S_mono h0) ⟨B, by rintro _ ⟨n, rfl⟩; exact h n⟩
  ⟨_, le_of_tendsto' t h, t⟩

/-- With no negative term: a value, or past every bound. -/
theorem no_value {a : ℕ → ℝ} (h0 : ∀ n ≥ 1, 0 ≤ a n) (h : ¬ HasValue a) (B : ℝ) :
    ∃ n, B < S a n := by
  by_contra hc
  push Not at hc
  obtain ⟨s, -, hs⟩ := value_of_bound h0 hc
  exact h ⟨s, hs⟩

/-- The claim `m4`. -/
theorem certificate :
    (∀ a : ℕ → ℝ, (∀ n ≥ 1, 0 ≤ a n) → (∀ n ≥ 1, a (n + 1) ≤ a n) →
      -- a bound for the doubled sums is one for the sums, also when "below" is meant strictly
      (∀ B, (∀ n, D a n ≤ B) → ∀ n, S a n ≤ B) ∧
      (∀ B, (∀ n, D a n < B) → ∀ n, S a n < B) ∧
      -- a bound for the sums gives twice this bound for the doubled sums
      (∀ B, (∀ n, S a n ≤ B) → ∀ n, D a n ≤ 2 * B) ∧
      (∀ B, (∀ n, S a n < B) → ∀ n, D a n < 2 * B) ∧
      -- the reasons: the block that begins with `a (2^k)`, and the one that ends with it
      (∀ k, ∑ i ∈ Ioc (2 ^ k - 1) (2 ^ (k + 1) - 1), a i ≤ 2 ^ k * a (2 ^ k)) ∧
      (∀ k, 2 ^ (k + 1) * a (2 ^ (k + 1)) ≤ 2 * ∑ i ∈ Ioc (2 ^ k) (2 ^ (k + 1)), a i) ∧
      a 1 ≤ 2 * a 1) ∧
    -- the sum of all `1/n²`: the doubled terms are `1/2^k`, and there is a value, at most 2
    (∀ k : ℕ, (2 : ℝ) ^ k * (1 / ((2 ^ k : ℕ) : ℝ) ^ 2) = 1 / 2 ^ k) ∧
    (∃ s ≤ 2, Tendsto (S fun n => 1 / (n : ℝ) ^ 2) atTop (𝓝 s)) ∧
    -- for `s > 0` the doubled terms of `1/n^s` are the powers of `2^(1 - s)`
    (∀ s : ℝ, 0 < s →
      (∀ k : ℕ, (2 : ℝ) ^ k * (1 / ((2 ^ k : ℕ) : ℝ) ^ s) = ((2 : ℝ) ^ (1 - s)) ^ k) ∧
      ((2 : ℝ) ^ (1 - s) < 1 ↔ 1 < s) ∧
      -- there is a value exactly for `s > 1`; otherwise the sum passes every bound
      (HasValue (fun n => 1 / (n : ℝ) ^ s) ↔ 1 < s) ∧
      (s ≤ 1 → ∀ B, ∃ n, B < S (fun n => 1 / (n : ℝ) ^ s) n)) := by
  have sq : ∀ k : ℕ, (2 : ℝ) ^ k * (1 / ((2 ^ k : ℕ) : ℝ) ^ 2) = 1 / 2 ^ k := by
    intro k
    push_cast
    field_simp
  refine ⟨?_, sq, ?_, ?_⟩
  · intro a h0 hd
    refine ⟨fun B h n => (S_le_D h0 hd n).trans (h n), fun B h n => (S_le_D h0 hd n).trans_lt (h n),
      fun B h n => ?_, fun B h n => ?_, upper hd, lower hd, by linarith [h0 1 le_rfl]⟩
    · cases n with
      | zero => have := h 0; simp [S, D] at this ⊢; exact this
      | succ n => exact (D_le_S h0 hd n).trans (by linarith [h (2 ^ n)])
    · cases n with
      | zero => have := h 0; simp [S, D] at this ⊢; exact this
      | succ n => exact (D_le_S h0 hd n).trans_lt (by linarith [h (2 ^ n)])
  · refine value_of_bound (fun n _ => by positivity) fun n => ?_
    refine (S_le_D (fun n _ => by positivity) (fun n hn => ?_) n).trans ?_
    · have : (0 : ℝ) < n := by exact_mod_cast hn
      exact one_div_le_one_div_of_le (by positivity) (by push_cast; gcongr; linarith)
    · have e : D (fun n => 1 / (n : ℝ) ^ 2) n = ∑ k ∈ range n, (1 / 2 : ℝ) ^ k :=
        sum_congr rfl fun k _ => (sq k).trans (one_div_pow _ _).symm
      rw [e]
      exact sum_geometric_two_le n
  · intro s hs
    have pw : ∀ k : ℕ, (2 : ℝ) ^ k * (1 / ((2 ^ k : ℕ) : ℝ) ^ s) = ((2 : ℝ) ^ (1 - s)) ^ k := by
      intro k
      push_cast
      rw [Real.rpow_sub (by norm_num), Real.rpow_one, div_pow, ← Real.rpow_natCast_mul (by norm_num),
        ← Real.rpow_mul_natCast (by norm_num), mul_comm s, mul_one_div]
    have lt : (2 : ℝ) ^ (1 - s) < 1 ↔ 1 < s := by
      rw [Real.rpow_lt_one_iff (by norm_num)]
      norm_num
    have h0 : ∀ n : ℕ, n ≥ 1 → 0 ≤ 1 / (n : ℝ) ^ s := fun n _ => by positivity
    have hd : ∀ n : ℕ, n ≥ 1 → 1 / ((n + 1 : ℕ) : ℝ) ^ s ≤ 1 / (n : ℝ) ^ s := by
      intro n hn
      have : (0 : ℝ) < n := by exact_mod_cast hn
      exact one_div_le_one_div_of_le (by positivity)
        (Real.rpow_le_rpow this.le (by push_cast; linarith) hs.le)
    have e : ∀ n, D (fun n => 1 / (n : ℝ) ^ s) n = ∑ k ∈ range n, ((2 : ℝ) ^ (1 - s)) ^ k :=
      fun n => sum_congr rfl fun k _ => pw k
    have q0 : (0 : ℝ) ≤ 2 ^ (1 - s) := by positivity
    have iff : HasValue (fun n => 1 / (n : ℝ) ^ s) ↔ 1 < s := by
      constructor
      · rintro ⟨v, hv⟩
        obtain ⟨B, hB⟩ := hv.bddAbove_range
        rw [← lt]
        have : Summable fun k : ℕ => ((2 : ℝ) ^ (1 - s)) ^ k := by
          refine summable_of_sum_range_le (c := 2 * B) (fun k => by positivity) fun n => ?_
          rw [← e]
          refine le_trans ?_ ((D_le_S h0 hd n).trans
            (mul_le_mul_of_nonneg_left (hB ⟨2 ^ n, rfl⟩) (by norm_num)))
          rw [e, e]
          exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ n))
            fun k _ _ => by positivity
        have := summable_geometric_iff_norm_lt_one.1 this
        rwa [Real.norm_of_nonneg q0] at this
      · intro h
        have g := summable_geometric_of_lt_one q0 (lt.2 h)
        obtain ⟨v, -, hv⟩ := value_of_bound h0 (B := ∑' k : ℕ, ((2 : ℝ) ^ (1 - s)) ^ k) fun n =>
          (S_le_D h0 hd n).trans (by
            rw [e]; exact g.sum_le_tsum _ fun k _ => by positivity)
        exact ⟨v, hv⟩
    exact ⟨pw, lt, iff, fun h => no_value h0 (iff.not.2 (not_lt.2 h))⟩

end Arche.Developments.OverTheEdge.Claim4

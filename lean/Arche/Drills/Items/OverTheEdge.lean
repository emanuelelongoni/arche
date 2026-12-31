import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-! Certificates for the fixed drills of `dev.ana.series.blocks.over-the-edge`. The terms of a sum
without end are `a 1, a 2, a 3, …`; the number `a 0` plays no part. -/

set_option autoImplicit false

namespace Arche.Drills.Items.OverTheEdge

open Filter Topology Finset

/-- The partial sum `a 1 + … + a n`. -/
def S (a : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ Icc 1 n, a i

/-- The partial sums converge to `s`: the sum without end has the value `s`. -/
def ValueIs (a : ℕ → ℝ) (s : ℝ) : Prop := Tendsto (S a) atTop (𝓝 s)

/-- The sum without end has a value. -/
def HasValue (a : ℕ → ℝ) : Prop := ∃ s, ValueIs a s

/-- The sum without end passes every bound. -/
def PassesEveryBound (a : ℕ → ℝ) : Prop := ∀ B : ℝ, ∃ n, B < S a n

theorem S_succ (a : ℕ → ℝ) (n : ℕ) : S a (n + 1) = S a n + a (n + 1) :=
  sum_Icc_succ_top (by omega) a

theorem S_eq (a : ℕ → ℝ) (n : ℕ) : S a n = ∑ i ∈ range n, a (i + 1) := by
  induction n with
  | zero => simp [S]
  | succ n ih => rw [S_succ, sum_range_succ, ih]

theorem hasValue_iff {a : ℕ → ℝ} (h : ∀ n ≥ 1, 0 ≤ a n) :
    HasValue a ↔ Summable fun i => a (i + 1) := by
  have e : S a = fun n => ∑ i ∈ range n, a (i + 1) := funext (S_eq a)
  constructor
  · rintro ⟨s, hs⟩
    unfold ValueIs at hs
    rw [e] at hs
    exact ((hasSum_iff_tendsto_nat_of_nonneg (fun i => h _ (by omega)) s).2 hs).summable
  · intro hs
    refine ⟨∑' i, a (i + 1), ?_⟩
    unfold ValueIs
    rw [e]
    exact hs.hasSum.tendsto_sum_nat

/-- If no term is negative, there are two cases: a value, or past every bound. -/
theorem passes_iff {a : ℕ → ℝ} (h : ∀ n ≥ 1, 0 ≤ a n) : PassesEveryBound a ↔ ¬ HasValue a := by
  constructor
  · rintro hp ⟨s, hs⟩
    obtain ⟨B, hB⟩ := hs.bddAbove_range
    obtain ⟨n, hn⟩ := hp B
    exact absurd (hB ⟨n, rfl⟩) (not_le.2 hn)
  · intro hn B
    rw [hasValue_iff h, not_summable_iff_tendsto_nat_atTop_of_nonneg (fun i => h _ (by omega))]
      at hn
    obtain ⟨n, hn⟩ := (hn.eventually_gt_atTop B).exists
    exact ⟨n, by rwa [S_eq]⟩

/-- The sum of all `1/n^s`, `s` a real number, has a value exactly for `s > 1`. -/
theorem powers (s : ℝ) : HasValue (fun n => 1 / (n : ℝ) ^ s) ↔ 1 < s := by
  rw [hasValue_iff (fun n _ => by positivity),
    summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ s) 1]
  exact Real.summable_one_div_nat_rpow

theorem harmonic_passes : PassesEveryBound (fun n => 1 / (n : ℝ)) := by
  rw [passes_iff (fun n _ => by positivity)]
  have h := (powers 1).not.2 (lt_irrefl 1)
  simpa using h

/-- Terms at least `c` times as large, with `c > 0`, pass every bound too. -/
theorem passes_of_le {a b : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (h : ∀ n ≥ 1, c * b n ≤ a n)
    (hb : PassesEveryBound b) : PassesEveryBound a := by
  intro B
  obtain ⟨n, hn⟩ := hb (B / c)
  refine ⟨n, ?_⟩
  rw [div_lt_iff₀ hc, mul_comm] at hn
  refine hn.trans_le ?_
  unfold S
  rw [mul_sum]
  exact sum_le_sum fun i hi => h i (mem_Icc.1 hi).1

/-- Terms between 0 and those of a sum with a value have a value. -/
theorem hasValue_of_le {a b : ℕ → ℝ} (h0 : ∀ n ≥ 1, 0 ≤ a n) (h : ∀ n ≥ 1, a n ≤ b n)
    (hb : HasValue b) : HasValue a := by
  rw [hasValue_iff fun n hn => (h0 n hn).trans (h n hn)] at hb
  rw [hasValue_iff h0]
  exact Summable.of_nonneg_of_le (fun i => h0 _ (by omega)) (fun i => h _ (by omega)) hb

/-- Finitely many terms do not decide whether there is a value. -/
theorem hasValue_congr {a b : ℕ → ℝ} (N : ℕ) (h : ∀ n > N, a n = b n) :
    HasValue a ↔ HasValue b := by
  have key : ∀ {a b : ℕ → ℝ}, (∀ n > N, a n = b n) → HasValue a → HasValue b := by
    rintro a b h ⟨s, hs⟩
    refine ⟨s + (S b N - S a N), ?_⟩
    refine (hs.add_const (S b N - S a N)).congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    induction n, hn using Nat.le_induction with
    | base => ring
    | succ n hn ih => rw [S_succ, S_succ, h (n + 1) (by omega), ← ih]; ring
  exact ⟨key h, key fun n hn => (h n hn).symm⟩

/-- `past-every-bound`: the sums of all `1/(2n - 1)` and of all `1/(1000n)` pass every bound, the
sums of all `1/3^n` and of all `1/10^n` do not. The reasons of the explanation and the notes
follow. -/
theorem past_every_bound :
    PassesEveryBound (fun n => 1 / (2 * (n : ℝ) - 1)) ∧
    PassesEveryBound (fun n => 1 / (1000 * (n : ℝ))) ∧
    ¬ PassesEveryBound (fun n => 1 / (3 : ℝ) ^ n) ∧
    ¬ PassesEveryBound (fun n => 1 / (10 : ℝ) ^ n) ∧
    -- the terms of the first are at least the halves of `1, 1/2, 1/3, …`
    (∀ n : ℕ, 1 ≤ n → 1 / 2 * (1 / (n : ℝ)) ≤ 1 / (2 * (n : ℝ) - 1)) ∧
    PassesEveryBound (fun n => 1 / (n : ℝ)) ∧
    -- the second is `1/1000` times `1 + 1/2 + 1/3 + …`
    (∀ n, S (fun n => 1 / (1000 * (n : ℝ))) n = 1 / 1000 * S (fun n => 1 / (n : ℝ)) n) ∧
    -- the terms of the third are smaller than `1/2, 1/4, 1/8, …`
    (∀ n : ℕ, 1 ≤ n → 1 / (3 : ℝ) ^ n < 1 / 2 ^ n) ∧
    -- of these, `1/2^n` is missing to 1 after `n` terms, so the third stays below 1
    (∀ n, 1 - S (fun n => 1 / (2 : ℝ) ^ n) n = 1 / 2 ^ n) ∧
    (∀ n, S (fun n => 1 / (3 : ℝ) ^ n) n < 1) ∧
    -- every partial sum of the fourth is below `1/9`
    (∀ n, S (fun n => 1 / (10 : ℝ) ^ n) n < 1 / 9) := by
  have h1 : ∀ n : ℕ, 1 ≤ n → 1 / 2 * (1 / (n : ℝ)) ≤ 1 / (2 * (n : ℝ) - 1) := by
    intro n hn
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [one_div_mul_one_div]
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have h2 : ∀ n, 1 - S (fun n => 1 / (2 : ℝ) ^ n) n = 1 / 2 ^ n := by
    intro n
    induction n with
    | zero => simp [S]
    | succ n ih =>
      rw [S_succ, ← sub_sub, ih, pow_succ]
      field_simp
      norm_num
  have h4 : ∀ n : ℕ, 1 ≤ n → 1 / (3 : ℝ) ^ n < 1 / 2 ^ n := by
    intro n hn
    exact one_div_lt_one_div_of_lt (by positivity)
      (pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega))
  have h2' : ∀ n, S (fun n => 1 / (3 : ℝ) ^ n) n < 1 := by
    intro n
    have pos : (0 : ℝ) < 1 / 2 ^ n := by positivity
    have le : S (fun n => 1 / (3 : ℝ) ^ n) n ≤ S (fun n => 1 / (2 : ℝ) ^ n) n :=
      sum_le_sum fun i hi => (h4 i (mem_Icc.1 hi).1).le
    linarith [h2 n]
  have h3 : ∀ n, 1 / 9 - S (fun n => 1 / (10 : ℝ) ^ n) n = 1 / 9 * (1 / 10 ^ n) := by
    intro n
    induction n with
    | zero => simp [S]
    | succ n ih =>
      rw [S_succ, ← sub_sub, ih, pow_succ]
      field_simp
      norm_num
  have h3' : ∀ n, S (fun n => 1 / (10 : ℝ) ^ n) n < 1 / 9 := by
    intro n
    have : (0 : ℝ) < 1 / 9 * (1 / 10 ^ n) := by positivity
    linarith [h3 n]
  refine ⟨passes_of_le (by norm_num) h1 harmonic_passes,
    passes_of_le (c := 1 / 1000) (by norm_num) (fun n _ => (one_div_mul_one_div _ _).le)
      harmonic_passes, ?_, ?_, h1, harmonic_passes, ?_, h4, h2, h2', h3'⟩
  · intro h
    obtain ⟨n, hn⟩ := h 1
    exact lt_asymm hn (h2' n)
  · intro h
    obtain ⟨n, hn⟩ := h (1 / 9)
    exact lt_asymm hn (h3' n)
  · intro n
    unfold S
    rw [mul_sum]
    exact sum_congr rfl fun i _ => (one_div_mul_one_div _ _).symm

/-- A partial sum is a shorter one and the block after it. -/
theorem S_add_block (a : ℕ → ℝ) {m k : ℕ} (h : m ≤ k) : S a k = S a m + ∑ i ∈ Ioc m k, a i := by
  induction k, h using Nat.le_induction with
  | base => simp
  | succ k hk ih => rw [S_succ, ih, sum_Ioc_succ_top (by omega)]; ring

/-- `long-blocks`: yes. No term is negative, and after every place `m` there is a block worth at
least `1/10`; then `j` blocks are worth at least `j/10`, ten blocks at least 1 and `10N` blocks at
least `N`, and the sum passes every bound. The blocks are asked for only from `m = 1` on.
Because no term is negative, this comes to the same as from `m = 0` on. The sum of all `1/n` meets the hypotheses, with the block from `m + 1` to
`2m`, so with longer and longer blocks. -/
theorem long_blocks :
    (∀ a : ℕ → ℝ, (∀ n ≥ 1, 0 ≤ a n) →
      (∀ m ≥ 1, ∃ k > m, 1 / 10 ≤ ∑ i ∈ Ioc m k, a i) →
        PassesEveryBound a ∧
        ∃ u : ℕ → ℕ, StrictMono u ∧ (∀ j, 1 / 10 ≤ ∑ i ∈ Ioc (u j) (u (j + 1)), a i) ∧
          (∀ j : ℕ, (j : ℝ) / 10 ≤ S a (u j)) ∧ (∀ N : ℕ, (N : ℝ) ≤ S a (u (10 * N)))) ∧
    (∀ m : ℕ, 1 ≤ m → 2 * m > m ∧ (1 : ℝ) / 10 ≤ ∑ i ∈ Ioc m (2 * m), 1 / (i : ℝ)) := by
  refine ⟨fun a h0 hb => ?_, fun m hm => ⟨by omega, ?_⟩⟩
  · choose! f hf hs using hb
    let u : ℕ → ℕ := fun j => f^[j] 1
    have us (j : ℕ) : u (j + 1) = f (u j) := Function.iterate_succ_apply' f j 1
    have u1 (j : ℕ) : 1 ≤ u j := by
      induction j with
      | zero => exact le_rfl
      | succ j ih => rw [us]; exact ih.trans (hf _ ih).le
    have mono : StrictMono u := strictMono_nat_of_lt_succ fun j => by rw [us]; exact hf _ (u1 j)
    have block (j : ℕ) : 1 / 10 ≤ ∑ i ∈ Ioc (u j) (u (j + 1)), a i := by
      rw [us]; exact hs _ (u1 j)
    have sum (j : ℕ) : (j : ℝ) / 10 ≤ S a (u j) := by
      induction j with
      | zero =>
        have : 0 ≤ S a (u 0) := sum_nonneg fun i hi => h0 i (mem_Icc.1 hi).1
        simpa using this
      | succ j ih =>
        rw [S_add_block a (mono (Nat.lt_succ_self j)).le]
        push_cast
        linarith [block j]
    have tens (N : ℕ) : (N : ℝ) ≤ S a (u (10 * N)) := by
      have := sum (10 * N)
      push_cast at this
      linarith
    refine ⟨fun B => ?_, u, mono, block, sum, tens⟩
    obtain ⟨N, hN⟩ := exists_nat_gt B
    exact ⟨_, hN.trans_le (tens N)⟩
  · have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have h : ∀ i ∈ Ioc m (2 * m), 1 / (2 * (m : ℝ)) ≤ 1 / (i : ℝ) := by
      intro i hi
      obtain ⟨h1, h2⟩ := mem_Ioc.1 hi
      have : (0 : ℝ) < i := by exact_mod_cast (by omega : 0 < i)
      exact one_div_le_one_div_of_le this (by exact_mod_cast h2)
    have := card_nsmul_le_sum _ _ _ h
    rw [Nat.card_Ioc, show 2 * m - m = m by omega, nsmul_eq_mul] at this
    refine le_trans ?_ this
    rw [show (m : ℝ) * (1 / (2 * m)) = 1 / 2 by field_simp]
    norm_num

/-- `which-have-a-value`: the sums of all `1/(n√n)` and of all `1/(n² + n + 1)` have a value, those
of all `1/√n` and of all `n/(n² + 1)` have none; they pass every bound. The reasons of the
explanation and the notes follow. -/
theorem which_have_a_value :
    HasValue (fun n => 1 / ((n : ℝ) * √n)) ∧
    ¬ HasValue (fun n => 1 / √(n : ℝ)) ∧
    HasValue (fun n => 1 / ((n : ℝ) ^ 2 + n + 1)) ∧
    ¬ HasValue (fun n => (n : ℝ) / ((n : ℝ) ^ 2 + 1)) ∧
    PassesEveryBound (fun n => 1 / √(n : ℝ)) ∧
    PassesEveryBound (fun n => (n : ℝ) / ((n : ℝ) ^ 2 + 1)) ∧
    -- the sum of all `1/n^s` has a value exactly for `s > 1`
    (∀ s : ℝ, HasValue (fun n => 1 / (n : ℝ) ^ s) ↔ 1 < s) ∧
    -- the first has `s = 3/2`, the second `s = 1/2`, and its terms are not smaller than `1/n`
    (∀ n : ℕ, 1 / ((n : ℝ) * √n) = 1 / (n : ℝ) ^ (3 / 2 : ℝ)) ∧
    (∀ n : ℕ, 1 / √(n : ℝ) = 1 / (n : ℝ) ^ (1 / 2 : ℝ)) ∧
    (∀ n : ℕ, 1 ≤ n → 1 / (n : ℝ) ≤ 1 / √(n : ℝ)) ∧
    -- the terms of the third are smaller than `1/n²`
    (∀ n : ℕ, 1 ≤ n → 1 / ((n : ℝ) ^ 2 + n + 1) < 1 / (n : ℝ) ^ 2) ∧
    -- in the fourth `n² + 1 ≤ 2n²`, so the terms are at least `1/(2n)`
    (∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ 2 + 1 ≤ 2 * (n : ℝ) ^ 2 ∧
      1 / (2 * (n : ℝ)) ≤ (n : ℝ) / ((n : ℝ) ^ 2 + 1)) := by
  have e1 : ∀ n : ℕ, 1 / ((n : ℝ) * √n) = 1 / (n : ℝ) ^ (3 / 2 : ℝ) := by
    intro n
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add_of_nonneg (Nat.cast_nonneg n) (by norm_num) (by norm_num), Real.rpow_one,
      Real.sqrt_eq_rpow]
  have e2 : ∀ n : ℕ, 1 / √(n : ℝ) = 1 / (n : ℝ) ^ (1 / 2 : ℝ) := by
    intro n
    rw [Real.sqrt_eq_rpow]
  have e3 : ∀ n : ℕ, 1 ≤ n → 1 / ((n : ℝ) ^ 2 + n + 1) < 1 / (n : ℝ) ^ 2 := by
    intro n hn
    have : (0 : ℝ) < n := by exact_mod_cast hn
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have e4 : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ 2 + 1 ≤ 2 * (n : ℝ) ^ 2 ∧
      1 / (2 * (n : ℝ)) ≤ (n : ℝ) / ((n : ℝ) ^ 2 + 1) := by
    intro n hn
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h : (n : ℝ) ^ 2 + 1 ≤ 2 * (n : ℝ) ^ 2 := by nlinarith
    refine ⟨h, ?_⟩
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have v2 : ¬ HasValue (fun n => 1 / √(n : ℝ)) := by
    simp only [e2]
    rw [powers]
    norm_num
  have p4 : PassesEveryBound (fun n => (n : ℝ) / ((n : ℝ) ^ 2 + 1)) :=
    passes_of_le (c := 1 / 2) (by norm_num)
      (fun n hn => (one_div_mul_one_div _ _).le.trans (e4 n hn).2) harmonic_passes
  refine ⟨?_, v2, ?_, (passes_iff fun n _ => by positivity).1 p4,
    (passes_iff fun n _ => by positivity).2 v2, p4, powers, e1, e2, ?_, e3, e4⟩
  · simp only [e1]
    rw [powers]
    norm_num
  · refine hasValue_of_le (fun n _ => by positivity) (fun n hn => (e3 n hn).le) ?_
    have := (powers 2).2 (by norm_num)
    simpa using this
  · intro n hn
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact one_div_le_one_div_of_le (Real.sqrt_pos.2 (by linarith))
      (Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩)

open Classical in
/-- The example of `without-falling`: 0 at the numbers `1, 2, 4, 8, …`, and 1 otherwise. -/
noncomputable def gaps (n : ℕ) : ℝ := if ∃ k : ℕ, n = 2 ^ k then 0 else 1

/-- `without-falling`: no. For `gaps`, which is never negative, `a₁ + 2a₂ + 4a₄ + ⋯` has the value
0, and `a₁ + a₂ + a₃ + ⋯` passes every bound and has no value. If the terms do not rise, the answer
is yes. -/
theorem without_falling :
    ((∀ n, 0 ≤ gaps n) ∧
      Tendsto (fun n => ∑ k ∈ range n, (2 : ℝ) ^ k * gaps (2 ^ k)) atTop (𝓝 0) ∧
      PassesEveryBound gaps ∧ ¬ HasValue gaps) ∧
    ¬ (∀ a : ℕ → ℝ, (∀ n ≥ 1, 0 ≤ a n) →
      (∃ s, Tendsto (fun n => ∑ k ∈ range n, (2 : ℝ) ^ k * a (2 ^ k)) atTop (𝓝 s)) →
        HasValue a) ∧
    (∀ a : ℕ → ℝ, (∀ n ≥ 1, 0 ≤ a n) → (∀ n ≥ 1, a (n + 1) ≤ a n) →
      (∃ s, Tendsto (fun n => ∑ k ∈ range n, (2 : ℝ) ^ k * a (2 ^ k)) atTop (𝓝 s)) →
        HasValue a) := by
  have g0 : ∀ n, 0 ≤ gaps n := by
    intro n
    unfold gaps
    split_ifs <;> norm_num
  have gt : Tendsto (fun n => ∑ k ∈ range n, (2 : ℝ) ^ k * gaps (2 ^ k)) atTop (𝓝 0) := by
    have : ∀ k : ℕ, gaps (2 ^ k) = 0 := fun k => ite_eq_left ⟨k, rfl⟩
    simp [this]
  have gp : PassesEveryBound gaps := by
    refine (long_blocks.1 gaps (fun n _ => g0 n) fun m hm => ⟨2 * m + 1, by omega, ?_⟩).1
    have h1 : gaps (2 * m + 1) = 1 := by
      refine ite_eq_right ?_
      rintro ⟨k, hk⟩
      cases k with
      | zero => simp at hk; omega
      | succ k => rw [pow_succ] at hk; omega
    refine le_trans ?_ (single_le_sum (f := gaps) (fun i _ => g0 i)
      (mem_Ioc.2 ⟨by omega, le_rfl⟩ : 2 * m + 1 ∈ Ioc m (2 * m + 1)))
    rw [h1]
    norm_num
  have gn := (passes_iff fun n _ => g0 n).1 gp
  refine ⟨⟨g0, gt, gp, gn⟩, fun h => gn (h gaps (fun n _ => g0 n) ⟨0, gt⟩), ?_⟩
  rintro a h0 hd ⟨s, hs⟩
  have anti : ∀ ⦃m n⦄, 0 < m → m ≤ n → a n ≤ a m := by
    intro m n hm hn
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih => exact (hd n (by omega)).trans ih
  have c0 (k : ℕ) : 0 ≤ (2 : ℝ) ^ k * a (2 ^ k) :=
    mul_nonneg (by positivity) (h0 _ Nat.one_le_two_pow)
  obtain ⟨B, hB⟩ := hs.bddAbove_range
  rw [hasValue_iff h0]
  refine summable_of_sum_range_le (c := B) (fun i => h0 _ (by omega)) fun n => ?_
  have hn : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  have h := le_sum_condensed' anti n
  simp only [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at h
  refine le_trans ?_ (h.trans (hB ⟨n, rfl⟩))
  rw [← S_eq]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun i hi _ => h0 i (mem_Ico.1 hi).1
  intro i hi
  rw [mem_Icc] at hi
  exact mem_Ico.2 ⟨hi.1, by omega⟩

/-- A value determines itself. -/
theorem value_unique {a : ℕ → ℝ} {v : ℝ} (h : ValueIs a v) (s : ℝ) : ValueIs a s ↔ s = v :=
  ⟨fun hs => tendsto_nhds_unique hs h, fun e => e ▸ h⟩

/-- A first term `c`, and each term `q` times the one before, `0 ≤ q < 1`: the value is
`c · 1/(1 - q)`. -/
theorem geometric {a : ℕ → ℝ} {c q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) (hc : a 1 = c)
    (hs : ∀ n ≥ 1, a (n + 1) = q * a n) : ValueIs a (c * (1 / (1 - q))) := by
  have e (n : ℕ) : a (n + 1) = c * q ^ n := by
    induction n with
    | zero => simp [hc]
    | succ n ih => rw [hs _ (by omega), ih, pow_succ]; ring
  have := ((hasSum_geometric_of_lt_one h0 h1).mul_left c).tendsto_sum_nat
  rw [← one_div] at this
  refine this.congr fun n => ?_
  rw [S_eq]
  exact sum_congr rfl fun i _ => (e i).symm

/-- `find-the-value`: the values are 1, 25 and 4, and no other numbers. The second row is every
sequence that begins with 5 and in which each term is `4/5` of the one before; its next terms are
the printed ones. The steps of the explanation follow. -/
theorem find_the_value :
    (∀ s, ValueIs (fun n => 9 / (10 : ℝ) ^ n) s ↔ s = 1) ∧
    (∀ a : ℕ → ℝ, a 1 = 5 → (∀ n ≥ 1, a (n + 1) = 4 / 5 * a n) →
      (a 2 = 4 ∧ a 3 = 16 / 5 ∧ a 4 = 64 / 25) ∧ ∀ s, ValueIs a s ↔ s = 25) ∧
    (∀ s, ValueIs (fun n => 12 / (((n : ℝ) + 2) * ((n : ℝ) + 3))) s ↔ s = 4) ∧
    ((9 : ℝ) / 10 * (1 / (1 - 1 / 10)) = 1 ∧ (5 : ℝ) * (1 / (1 - 4 / 5)) = 25 ∧
      (12 : ℝ) * (1 / 3) = 4) ∧
    (∀ n, S (fun n => 12 / (((n : ℝ) + 2) * ((n : ℝ) + 3))) n
      = 12 * S (fun n => 1 / ((n : ℝ) + 2) - 1 / ((n : ℝ) + 3)) n) ∧
    (∀ n : ℕ, S (fun n => 12 / (((n : ℝ) + 2) * ((n : ℝ) + 3))) n
      = 12 * (1 / 3 - 1 / ((n : ℝ) + 3))) := by
  have t : ∀ n : ℕ, S (fun n => 12 / (((n : ℝ) + 2) * ((n : ℝ) + 3))) n
      = 12 * (1 / 3 - 1 / ((n : ℝ) + 3)) := by
    intro n
    induction n with
    | zero => simp [S]
    | succ n ih =>
      rw [S_succ, ih]
      push_cast
      field_simp
      ring
  refine ⟨?_, ?_, ?_, by norm_num, ?_, t⟩
  · refine value_unique ?_
    have := geometric (a := fun n => 9 / (10 : ℝ) ^ n) (c := 9 / 10) (q := 1 / 10) (by norm_num)
      (by norm_num) (by norm_num) (fun n _ => by simp only [pow_succ]; field_simp)
    norm_num at this
    exact this
  · intro a h1 hs
    have h2 := hs 1 le_rfl
    have h3 := hs 2 (by norm_num)
    have h4 := hs 3 (by norm_num)
    norm_num [h1] at h2
    norm_num [h2] at h3
    norm_num [h3] at h4
    refine ⟨⟨h2, h3, h4⟩, value_unique ?_⟩
    have := geometric (by norm_num) (by norm_num) h1 hs
    norm_num at this
    exact this
  · refine value_unique ?_
    unfold ValueIs
    have h : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 3)) atTop (𝓝 0) := by
      have := (tendsto_add_atTop_iff_nat 2).2 (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      refine this.congr fun n => ?_
      push_cast
      ring_nf
    have := (h.const_sub (1 / 3)).const_mul 12
    norm_num only [sub_zero] at this
    exact this.congr fun n => by rw [t]
  · intro n
    unfold S
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    field_simp
    ring

/-- `what-is-enough`: for positive terms, the second and the fourth condition are enough. The first
and the third are not: `1/n` fulfils both, and its sum passes every bound. The reasons of the
explanation and the notes follow. -/
theorem what_is_enough :
    (∀ a : ℕ → ℝ, (∀ n ≥ 1, 0 < a n) → (∀ n ≥ 1000, a (n + 1) ≤ 0.99 * a n) → HasValue a) ∧
    (∀ a : ℕ → ℝ, (∀ n ≥ 1, 0 < a n) → (∀ n ≥ 1000, a n ≤ 1 / (n : ℝ) ^ 2) → HasValue a) ∧
    ¬ (∀ a : ℕ → ℝ, (∀ n ≥ 1, 0 < a n) →
      (∀ n ≥ 1, a (n + 1) ≤ (1 - 1 / ((n : ℝ) + 1)) * a n) → HasValue a) ∧
    ¬ (∀ a : ℕ → ℝ, (∀ n ≥ 1, 0 < a n) → (∀ n ≥ 1, a n ≤ 1 / (n : ℝ)) → HasValue a) ∧
    -- the example `1/n`
    (∀ n : ℕ, 1 ≤ n → 1 - 1 / ((n : ℝ) + 1) = n / ((n : ℝ) + 1) ∧
      1 / ((n + 1 : ℕ) : ℝ) = (1 - 1 / ((n : ℝ) + 1)) * (1 / (n : ℝ))) ∧
    PassesEveryBound (fun n => 1 / (n : ℝ)) ∧
    -- no one factor below 1 serves for all `n`
    (∀ q : ℝ, q < 1 → ∃ n : ℕ, 1 ≤ n ∧ q < 1 - 1 / ((n : ℝ) + 1)) ∧
    -- in the second case the terms lie under a multiple of the powers of 0.99
    (∀ a : ℕ → ℝ, (∀ n ≥ 1000, a (n + 1) ≤ 0.99 * a n) →
      ∀ k : ℕ, a (1000 + k) ≤ a 1000 * 0.99 ^ k) ∧
    -- finitely many terms do not matter
    (∀ (a b : ℕ → ℝ) (N : ℕ), (∀ n > N, a n = b n) → (HasValue a ↔ HasValue b)) := by
  have ex : ∀ n : ℕ, 1 ≤ n → 1 - 1 / ((n : ℝ) + 1) = n / ((n : ℝ) + 1) ∧
      1 / ((n + 1 : ℕ) : ℝ) = (1 - 1 / ((n : ℝ) + 1)) * (1 / (n : ℝ)) := by
    intro n hn
    have : (0 : ℝ) < n := by exact_mod_cast hn
    push_cast
    constructor <;> field_simp <;> ring
  have pw : ∀ a : ℕ → ℝ, (∀ n ≥ 1000, a (n + 1) ≤ 0.99 * a n) →
      ∀ k : ℕ, a (1000 + k) ≤ a 1000 * 0.99 ^ k := by
    intro a h k
    induction k with
    | zero => simp
    | succ k ih =>
      have := h (1000 + k) (by omega)
      rw [← add_assoc, pow_succ]
      linarith
  have no := (passes_iff (a := fun n => 1 / (n : ℝ)) fun n _ => by positivity).1 harmonic_passes
  have p : ∀ n : ℕ, n ≥ 1 → (0 : ℝ) < 1 / (n : ℝ) := by
    intro n hn
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  refine ⟨?_, ?_, fun h => no (h _ p fun n hn => (ex n hn).2.le),
    fun h => no (h _ p fun n _ => le_rfl), ex, harmonic_passes, ?_, pw,
    fun a b N h => hasValue_congr N h⟩
  · intro a h0 h
    rw [hasValue_iff fun n hn => (h0 n hn).le, ← summable_nat_add_iff 999]
    refine Summable.of_nonneg_of_le (fun i => (h0 _ (by omega)).le) (fun i => ?_)
      ((summable_geometric_of_lt_one (r := (0.99 : ℝ)) (by norm_num) (by norm_num)).mul_left
        (a 1000))
    rw [show i + 999 + 1 = 1000 + i by omega]
    exact pw a h i
  · intro a h0 h
    have two : Summable fun n : ℕ => 1 / (n : ℝ) ^ 2 :=
      Real.summable_one_div_nat_pow.2 (by norm_num)
    rw [hasValue_iff fun n hn => (h0 n hn).le, ← summable_nat_add_iff 999]
    refine Summable.of_nonneg_of_le (fun i => (h0 _ (by omega)).le) (fun i => ?_)
      ((summable_nat_add_iff 1000).2 two)
    exact h (i + 999 + 1) (by omega)
  · intro q hq
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hq)
    refine ⟨n + 1, by omega, ?_⟩
    have : 1 / (((n + 1 : ℕ) : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
    linarith

end Arche.Drills.Items.OverTheEdge

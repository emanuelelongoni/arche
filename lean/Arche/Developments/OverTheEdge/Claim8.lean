import Arche.Lessons.Series.Harmonic

set_option autoImplicit false

namespace Arche.Developments.OverTheEdge.Claim8

open Filter Finset Topology

/-!
Certificate for the claim `m8` of `dev.ana.series.blocks.over-the-edge`, the exercise "Slower
still". The terms are `a 1, a 2, ...`; `a 0` plays no part.
-/

/-- The sum that has been reached: `S_n = a_1 + ... + a_n`. -/
noncomputable def S (a : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ Icc 1 n, a i

/-- `H_n = 1 + 1/2 + ... + 1/n`. -/
noncomputable def H (n : ℕ) : ℝ := ∑ i ∈ Icc 1 n, 1 / (i : ℝ)

theorem S_succ (a : ℕ → ℝ) (n : ℕ) : S a (n + 1) = S a n + a (n + 1) :=
  sum_Icc_succ_top (by omega) a

/-- A sum from 1 to `k` splits after `m`. -/
theorem split (f : ℕ → ℝ) {m k : ℕ} (h : m ≤ k) : S f k = S f m + ∑ i ∈ Icc (m + 1) k, f i := by
  induction k, h using Nat.le_induction with
  | base => simp
  | succ k hk ih => rw [S_succ, ih, sum_Icc_succ_top (by omega), add_assoc]

section
variable {a : ℕ → ℝ} (ha : ∀ n, 1 ≤ n → 0 < a n)
include ha

theorem S_mono : Monotone (S a) := monotone_nat_of_le_succ fun n => by
  rw [S_succ]
  linarith [ha (n + 1) (by omega)]

theorem S_pos {n : ℕ} (hn : 1 ≤ n) : 0 < S a n := by
  have h : S a 1 ≤ S a n := S_mono ha hn
  have h1 : S a 1 = a 1 := by simp [S]
  linarith [ha 1 le_rfl]

/-- Part 2: all denominators in the block are at most `S_k`. -/
theorem block {m k : ℕ} (h : m < k) :
    1 - S a m / S a k ≤ ∑ n ∈ Icc (m + 1) k, a n / S a n := by
  have pk : 0 < S a k := S_pos ha (by omega)
  calc 1 - S a m / S a k = ∑ n ∈ Icc (m + 1) k, a n / S a k := by
        rw [← sum_div, ← div_self pk.ne', ← sub_div, split a h.le, add_sub_cancel_left]
    _ ≤ _ := sum_le_sum fun i hi => by
        have hi := mem_Icc.1 hi
        exact div_le_div_of_nonneg_left (ha i (by omega)).le (S_pos ha (by omega))
          (S_mono ha hi.2)

/-- Part 3: one block after the other is worth at least 1/2. -/
theorem slower (hS : ¬ BddAbove (Set.range (S a))) :
    ¬ BddAbove (Set.range (S fun n => a n / S a n)) := by
  have next (m : ℕ) : ∃ k, m < k ∧ 1 / 2 ≤ ∑ n ∈ Icc (m + 1) k, a n / S a n := by
    rw [not_bddAbove_iff] at hS
    obtain ⟨_, ⟨k, rfl⟩, hk⟩ := hS (2 * S a (m + 1))
    have pm : 0 < S a (m + 1) := S_pos ha (by omega)
    have le : S a m ≤ S a (m + 1) := S_mono ha (by omega)
    have hmk : m < k := by
      by_contra hc
      have : S a k ≤ S a (m + 1) := S_mono ha (by omega)
      linarith
    refine ⟨k, hmk, le_trans ?_ (block ha hmk)⟩
    have : S a m / S a k ≤ 1 / 2 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    linarith
  have reach (j : ℕ) : ∃ k, (j : ℝ) / 2 ≤ S (fun n => a n / S a n) k := by
    induction j with
    | zero => exact ⟨0, by simp [S]⟩
    | succ j ih =>
      obtain ⟨m, hm⟩ := ih
      obtain ⟨k, hmk, hk⟩ := next m
      refine ⟨k, ?_⟩
      rw [split _ hmk.le]
      push_cast
      linarith
  rintro ⟨B, hB⟩
  obtain ⟨j, hj⟩ := exists_nat_gt (2 * B)
  obtain ⟨k, hk⟩ := reach j
  have := hB ⟨k, rfl⟩
  linarith

/-- Part 4: the collapsing sum lies above. -/
theorem collapse (k : ℕ) (hk : 1 ≤ k) :
    ∑ n ∈ Icc 2 k, a n / S a n ^ 2 ≤ 1 / S a 1 - 1 / S a k := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [sum_Icc_succ_top (by omega)]
    have p := S_pos ha hk
    have q : 0 < S a (k + 1) := S_pos ha (by omega)
    have le : S a k ≤ S a (k + 1) := S_mono ha (Nat.le_succ k)
    have key : a (k + 1) / S a (k + 1) ^ 2 ≤ 1 / S a k - 1 / S a (k + 1) := by
      calc _ ≤ a (k + 1) / (S a k * S a (k + 1)) := by
            apply div_le_div_of_nonneg_left (ha _ (by omega)).le (mul_pos p q)
            rw [sq]
            exact mul_le_mul_of_nonneg_right le q.le
        _ = _ := by
            field_simp
            linarith [S_succ a k]
    linarith

theorem collapse_lt (k : ℕ) : ∑ n ∈ Icc 2 k, a n / S a n ^ 2 < 1 / S a 1 := by
  have p1 : 0 < 1 / S a 1 := one_div_pos.2 (S_pos ha le_rfl)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using p1
  · have := collapse ha k hk
    have : 0 < 1 / S a k := one_div_pos.2 (S_pos ha hk)
    linarith

theorem squares : ∃ s, Tendsto (S fun n => a n / S a n ^ 2) atTop (𝓝 s) := by
  have mono : Monotone (S fun n => a n / S a n ^ 2) := monotone_nat_of_le_succ fun n => by
    rw [S_succ]
    have := div_nonneg (ha (n + 1) (by omega)).le (sq_nonneg (S a (n + 1)))
    linarith
  refine ⟨_, tendsto_atTop_ciSup mono ⟨a 1 / S a 1 ^ 2 + 1 / S a 1, ?_⟩⟩
  rintro _ ⟨k, rfl⟩
  refine (mono (Nat.le_succ k)).trans ?_
  rw [split _ (show 1 ≤ k + 1 by omega)]
  have := collapse_lt ha (k + 1)
  simp only [S, Icc_self, sum_singleton] at this ⊢
  norm_num at this ⊢
  linarith

end

theorem H_unbounded : ¬ BddAbove (Set.range H) := by
  have eq (n : ℕ) : Arche.Lessons.Series.Harmonic.H n = H n := by
    unfold H Arche.Lessons.Series.Harmonic.H
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih, sum_Icc_succ_top (by omega)]
      simp [Arche.Lessons.Series.Harmonic.term]
  have h := Arche.Lessons.Series.Harmonic.blocks.2.2
  rw [show Arche.Lessons.Series.Harmonic.H = H from funext eq] at h
  exact not_bddAbove_of_tendsto_atTop h

/-- The claim `m8`. -/
theorem certificate :
    (∀ a : ℕ → ℝ, (∀ n, 1 ≤ n → 0 < a n) → ¬ BddAbove (Set.range (S a)) →
      -- the block from `m + 1` to `k`
      (∀ m k, m < k → 1 - S a m / S a k ≤ ∑ n ∈ Icc (m + 1) k, a n / S a n) ∧
      -- the partial sums of `a_n/S_n` are not bounded
      ¬ BddAbove (Set.range fun k => ∑ n ∈ Icc 1 k, a n / S a n) ∧
      -- those of `a_n/S_n²` converge, and the sums from `n = 2` to `k` stay below `1/S_1`
      (∃ s, Tendsto (fun k => ∑ n ∈ Icc 1 k, a n / S a n ^ 2) atTop (𝓝 s)) ∧
      ∀ k, ∑ n ∈ Icc 2 k, a n / S a n ^ 2 < 1 / S a 1) ∧
    -- the first example, `1 + 1 + 1 + ...`, gives the sum of all `1/n`
    (¬ BddAbove (Set.range (S fun _ => 1)) ∧
      ∀ n : ℕ, 1 ≤ n → (1 : ℝ) / S (fun _ => 1) n = 1 / n) ∧
    -- which gives the sum of all `1/(n H_n)`, and its partial sums are not bounded either
    (¬ BddAbove (Set.range (S fun n => 1 / (n : ℝ))) ∧
      (∀ n : ℕ, 1 ≤ n → 1 / (n : ℝ) / S (fun n => 1 / (n : ℝ)) n = 1 / (n * H n)) ∧
      ¬ BddAbove (Set.range fun k : ℕ => ∑ n ∈ Icc 1 k, 1 / ((n : ℝ) * H n))) := by
  have e (n : ℕ) : 1 / (n : ℝ) / S (fun n => 1 / (n : ℝ)) n = 1 / (n * H n) := div_div _ _ _
  refine ⟨fun a ha hS => ⟨fun m k h => block ha h, slower ha hS, squares ha, collapse_lt ha⟩,
    ⟨?_, fun n _ => by simp [S]⟩, H_unbounded, fun n _ => e n, ?_⟩
  · rintro ⟨B, hB⟩
    obtain ⟨n, hn⟩ := exists_nat_gt B
    have := hB ⟨n, rfl⟩
    simp [S] at this
    linarith
  · have := slower (a := fun n => 1 / (n : ℝ))
      (fun n hn => one_div_pos.2 (by exact_mod_cast hn)) H_unbounded
    simp only [e] at this
    exact this

end Arche.Developments.OverTheEdge.Claim8

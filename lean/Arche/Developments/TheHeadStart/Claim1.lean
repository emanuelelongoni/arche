import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic
import Mathlib.Topology.Order.MonotoneConvergence

set_option autoImplicit false

namespace Arche.Developments.TheHeadStart.Claim1

/-!
Certificate for the claim `m1` of `dev.ana.series.rearrangement.the-head-start`, stated in the
section "Steps that get shorter". The sizes of the steps are `b 1, b 2, b 3, …`; the number `b 0`
plays no part.
-/

open Filter Topology Finset

/-- The partial sum `b 1 - b 2 + b 3 - …` with `n` terms. -/
def S (b : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ Icc 1 n, (-1) ^ (k + 1) * b k

theorem S_odd (b : ℕ → ℝ) (k : ℕ) : S b (2 * k + 1) = S b (2 * k) + b (2 * k + 1) := by
  rw [S, sum_Icc_succ_top (by omega), show 2 * k + 1 + 1 = 2 * (k + 1) by ring, pow_mul]
  norm_num [S]

theorem S_even (b : ℕ → ℝ) (k : ℕ) :
    S b (2 * (k + 1)) = S b (2 * k + 1) - b (2 * (k + 1)) := by
  rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, S, sum_Icc_succ_top (by omega),
    show 2 * k + 1 + 1 + 1 = 2 * (k + 1) + 1 by ring, pow_succ, pow_mul]
  norm_num [S]
  ring

/-- With an even number of terms no minus is needed: `S (2n) = H (2n) - H n`. -/
theorem S_harmonic (n : ℕ) :
    S (fun n => 1 / (n : ℝ)) (2 * n) = (harmonic (2 * n) : ℝ) - (harmonic n : ℝ) := by
  induction n with
  | zero => simp [S]
  | succ n ih =>
    rw [S_even, S_odd, ih, show 2 * (n + 1) = 2 * n + 1 + 1 by ring, harmonic_succ, harmonic_succ,
      harmonic_succ]
    push_cast
    field_simp
    ring

/-- The claim `m1`. -/
theorem certificate :
    (∀ b : ℕ → ℝ, (∀ n ≥ 1, b (n + 1) ≤ b n) → Tendsto b atTop (𝓝 0) →
      -- the sums `S 1, S 3, S 5, …` do not rise
      (Antitone fun k => S b (2 * k + 1)) ∧
      -- the sums `S 2, S 4, …` do not fall (nor does the step from the empty sum to `S 2`)
      (Monotone fun k => S b (2 * k)) ∧
      -- both converge to one number, which is the value of the whole sum
      ∃ s, Tendsto (fun k => S b (2 * k + 1)) atTop (𝓝 s) ∧
        Tendsto (fun k => S b (2 * k)) atTop (𝓝 s) ∧ Tendsto (S b) atTop (𝓝 s) ∧
        -- it lies between any two neighbours
        (∀ n, s ∈ Set.uIcc (S b n) (S b (n + 1))) ∧
        -- and is at most one step away
        ∀ n, |s - S b n| ≤ b (n + 1)) ∧
    -- the numbers `1/n` are such steps
    ((∀ n : ℕ, n ≥ 1 → 1 / ((n + 1 : ℕ) : ℝ) ≤ 1 / (n : ℝ)) ∧
      Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0)) ∧
    -- the value for them is `ln 2`, and lies strictly between `1/2` and `1`
    Tendsto (S fun n => 1 / (n : ℝ)) atTop (𝓝 (Real.log 2)) ∧
    1 / 2 < Real.log 2 ∧ Real.log 2 < 1 := by
  have main : ∀ b : ℕ → ℝ, (∀ n ≥ 1, b (n + 1) ≤ b n) → Tendsto b atTop (𝓝 0) →
      (Antitone fun k => S b (2 * k + 1)) ∧ (Monotone fun k => S b (2 * k)) ∧
      ∃ s, Tendsto (fun k => S b (2 * k + 1)) atTop (𝓝 s) ∧
        Tendsto (fun k => S b (2 * k)) atTop (𝓝 s) ∧ Tendsto (S b) atTop (𝓝 s) ∧
        (∀ n, s ∈ Set.uIcc (S b n) (S b (n + 1))) ∧ ∀ n, |s - S b n| ≤ b (n + 1) := by
    intro b hd h0
    have pos (n : ℕ) (hn : 1 ≤ n) : 0 ≤ b n := by
      refine le_of_tendsto h0 ((eventually_ge_atTop n).mono fun m hm => ?_)
      induction m, hm using Nat.le_induction with
      | base => exact le_rfl
      | succ m hm ih => exact (hd m (hn.trans hm)).trans ih
    have down : Antitone fun k => S b (2 * k + 1) := antitone_nat_of_succ_le fun k => by
      rw [S_odd, S_even]
      linarith [hd (2 * (k + 1)) (by omega)]
    have up : Monotone fun k => S b (2 * k) := monotone_nat_of_le_succ fun k => by
      rw [S_even, S_odd]
      have := hd (2 * k + 1) (by omega)
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring] at this
      linarith
    -- the sums with an even number of terms stay below the first one
    have bound (k : ℕ) : S b (2 * k) ≤ S b 1 := by
      have h1 := down (Nat.zero_le k)
      have h2 := S_odd b k
      have h3 := pos (2 * k + 1) (by omega)
      simp only [mul_zero, zero_add] at h1
      linarith
    have t2 := tendsto_atTop_ciSup up ⟨S b 1, by rintro _ ⟨k, rfl⟩; exact bound k⟩
    set s := ⨆ k, S b (2 * k)
    -- between neighbours there is only one step, and the steps go to 0
    have two : Tendsto (fun k : ℕ => 2 * k + 1) atTop atTop :=
      tendsto_atTop_mono (fun k => by dsimp; omega) tendsto_id
    have t1 : Tendsto (fun k => S b (2 * k + 1)) atTop (𝓝 s) := by
      have := t2.add (h0.comp two)
      rw [add_zero] at this
      exact this.congr fun k => (S_odd b k).symm
    have lo (k : ℕ) : S b (2 * k) ≤ s := up.ge_of_tendsto t2 k
    have hi (k : ℕ) : s ≤ S b (2 * k + 1) := down.le_of_tendsto t1 k
    have dist (n : ℕ) : |s - S b n| ≤ b (n + 1) := by
      rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
      · rw [abs_le]; constructor <;> linarith [lo k, hi k, S_odd b k, pos (2 * k + 1) (by omega)]
      · have e := S_even b k
        have p := pos (2 * (k + 1)) (by omega)
        have l := lo (k + 1)
        rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, abs_le]
        constructor <;> linarith [hi k]
    refine ⟨down, up, s, t1, t2, ?_, fun n => ?_, dist⟩
    · rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) ((tendsto_add_atTop_iff_nat 1).2 h0)
      rw [dist_comm, Real.dist_eq]
      exact dist n
    · rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
      · exact Set.mem_uIcc.2 (Or.inl ⟨lo k, hi k⟩)
      · exact Set.mem_uIcc.2 (Or.inr ⟨lo (k + 1), hi k⟩)
  have falls : ∀ n : ℕ, n ≥ 1 → 1 / ((n + 1 : ℕ) : ℝ) ≤ 1 / (n : ℝ) := by
    intro n hn
    have : (0 : ℝ) < n := by exact_mod_cast hn
    exact one_div_le_one_div_of_le this (by push_cast; linarith)
  have zero : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  obtain ⟨down, up, s, t1, t2, t, -, -⟩ := main (fun n : ℕ => 1 / (n : ℝ)) falls zero
  have e : s = Real.log 2 := by
    have two : Tendsto (fun k : ℕ => 2 * k) atTop atTop :=
      tendsto_atTop_mono (fun k => by dsimp; omega) tendsto_id
    have h := ((Real.tendsto_harmonic_sub_log.comp two).sub
      Real.tendsto_harmonic_sub_log).add_const (Real.log 2)
    rw [sub_self, zero_add] at h
    refine tendsto_nhds_unique t2 (h.congr' ?_)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    rw [Function.comp_apply, S_harmonic]
    push_cast
    rw [Real.log_mul two_ne_zero this]
    ring
  rw [← e]
  refine ⟨main, ⟨falls, zero⟩, t, ?_, ?_⟩
  · -- `1/2 = S 2 < S 4`
    refine lt_of_lt_of_le ?_ (up.ge_of_tendsto t2 2)
    norm_num [S, sum_Icc_succ_top]
  · -- `S 3 < S 1 = 1`
    refine lt_of_le_of_lt (down.le_of_tendsto t1 1) ?_
    norm_num [S, sum_Icc_succ_top]

end Arche.Developments.TheHeadStart.Claim1

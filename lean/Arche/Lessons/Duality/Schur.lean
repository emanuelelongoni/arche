import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Tactic
import Arche.Lessons.Duality.SequenceSpaces

/-! The theorem of Schur: in `ℓ^1` a weakly convergent sequence converges in the norm. The proof
is a gliding hump. Coordinates are counted from `0`, so the `j`-th block is `N j ≤ n < N (j+1)`. -/

namespace Arche.Lessons.Duality.Schur

open Set Filter Topology Shared
open scoped ENNReal

/-- The norm of `ℓ^1` is the sum of the absolute values. -/
theorem hasSum_abs (x : ell 1) : HasSum (fun n => |x n|) ‖x‖ := by
  simpa using lp.hasSum_norm (p := 1) (by simp) x

/-- Step 1, one choice: beyond any `K` and `N` there are an element `u k` and an `M > N` such that
the coordinates from `N` to `M` carry at least `3/4` of the norm. -/
theorem hump (u : ℕ → ell 1) (norm : ∀ k, ‖u k‖ = 1)
    (coord : ∀ n, Tendsto (fun k => u k n) atTop (𝓝 0)) (K N : ℕ) :
    ∃ k M, K ≤ k ∧ N < M ∧ 3 / 4 ≤ ∑ n ∈ Finset.Ico N M, |u k n| := by
  -- the first coordinates contribute at most `1/8`
  have head : Tendsto (fun k => ∑ n ∈ Finset.range N, |u k n|) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.range N) fun n _ => (coord n).abs
  obtain ⟨k, hk, hK⟩ := ((head.eventually (gt_mem_nhds (show (0:ℝ) < 1 / 8 by norm_num))).and
    (eventually_ge_atTop K)).exists
  -- the coordinates after `M` contribute at most `1/8`
  have sum := (hasSum_abs (u k)).tendsto_sum_nat
  rw [norm] at sum
  obtain ⟨M, hM, hN⟩ := ((sum.eventually (lt_mem_nhds (show (7 / 8 : ℝ) < 1 by norm_num))).and
    (eventually_gt_atTop N)).exists
  refine ⟨k, M, hK, hN, ?_⟩
  rw [Finset.sum_Ico_eq_sub _ hN.le]
  linarith

/-- Step 1. There are `k 0 < k 1 < ⋯` and `0 = N 0 < N 1 < ⋯` such that the block from `N j` to
`N (j+1)` carries at least `3/4` of the norm of `u (k j)`. -/
theorem humps (u : ℕ → ell 1) (norm : ∀ k, ‖u k‖ = 1)
    (coord : ∀ n, Tendsto (fun k => u k n) atTop (𝓝 0)) :
    ∃ k N : ℕ → ℕ, StrictMono k ∧ StrictMono N ∧ N 0 = 0 ∧
      ∀ j, 3 / 4 ≤ ∑ n ∈ Finset.Ico (N j) (N (j + 1)), |u (k j) n| := by
  choose k M hk hM h using hump u norm coord
  -- the state is a lower bound for the next index and the end of the last block
  let s : ℕ → ℕ × ℕ := Nat.rec (0, 0) fun _ s => (k s.1 s.2 + 1, M s.1 s.2)
  refine ⟨fun j => k (s j).1 (s j).2, fun j => (s j).2, strictMono_nat_of_lt_succ fun j => ?_,
    strictMono_nat_of_lt_succ fun j => hM _ _, rfl, fun j => h _ _⟩
  exact Nat.lt_of_succ_le (hk (s (j + 1)).1 (s (j + 1)).2)

/-- The blocks cover all coordinates. -/
theorem exists_block {N : ℕ → ℕ} (hN : StrictMono N) (h0 : N 0 = 0) (n : ℕ) :
    ∃ j, N j ≤ n ∧ n < N (j + 1) := by
  classical
  have ex : ∃ m, n < N m := ⟨n + 1, (Nat.lt_succ_self n).trans_le (hN.le_apply)⟩
  obtain ⟨j, hj⟩ : ∃ j, Nat.find ex = j + 1 := Nat.exists_eq_succ_of_ne_zero fun h => by
    have := Nat.find_spec ex
    rw [h, h0] at this
    exact Nat.not_lt_zero _ this
  exact ⟨j, not_lt.1 (Nat.find_min ex (by omega)), hj ▸ Nat.find_spec ex⟩

/-- Step 2, the estimate: the block `B` contributes at least `3/4` to the sum of the `a n * y n`,
and the other coordinates contribute at least `-1/4`. -/
theorem half_le {a y : ℕ → ℝ} {t : ℝ} {B : Finset ℕ} (total : HasSum (fun n => |a n|) 1)
    (value : HasSum (fun n => a n * y n) t) (bounded : ∀ n, ‖y n‖ ≤ 1)
    (on : ∀ n ∈ B, a n * y n = |a n|) (block : 3 / 4 ≤ ∑ n ∈ B, |a n|) : 1 / 2 ≤ t := by
  have off (n : ℕ) : -|a n| ≤ a n * y n := by
    have : |a n * y n| ≤ |a n| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (bounded n)
    exact (neg_le_neg this).trans (neg_abs_le _)
  have h1 : HasSum (fun n : {n // n ∉ B} => |a n|) (1 - ∑ n ∈ B, |a n|) :=
    (Finset.hasSum_compl_iff (f := fun n => |a n|) B).2 (by simpa using total)
  have h2 : HasSum (fun n : {n // n ∉ B} => a n * y n) (t - ∑ n ∈ B, a n * y n) :=
    (Finset.hasSum_compl_iff (f := fun n => a n * y n) B).2 (by simpa using value)
  have rest := hasSum_le (fun n : {n // n ∉ B} => off n) h1.neg h2
  rw [Finset.sum_congr rfl on] at rest
  linarith

/-- Step 2. The signs of the blocks form a bounded sequence `y` with `φ_y (u (k j)) ≥ 1/2`, so
`u` does not converge weakly to `0`. -/
theorem contradiction (u : ℕ → ell 1) (norm : ∀ k, ‖u k‖ = 1)
    (weak : ∀ φ : ell 1 →L[ℝ] ℝ, Tendsto (fun k => φ (u k)) atTop (𝓝 0)) : False := by
  obtain ⟨Φ, hΦ, -⟩ := SequenceSpaces.sequence_spaces.1 1 ∞ ENNReal.one_ne_top (by simp)
  -- each coordinate is a continuous linear function
  have coord (n : ℕ) : Tendsto (fun k => u k n) atTop (𝓝 0) := by
    refine (weak (Φ (unitSeq ∞ n))).congr fun k => (hΦ _ _).unique ?_
    convert hasSum_ite_eq n (u k n) using 2 with m
    rw [unit_apply]
    split_ifs with h
    · rw [h, mul_one]
    · rw [mul_zero]
  obtain ⟨k, N, hk, hN, h0, block⟩ := humps u norm coord
  choose i hi hi' using exists_block hN h0
  have index {j n : ℕ} (hn : n ∈ Finset.Ico (N j) (N (j + 1))) : i n = j := by
    rw [Finset.mem_Ico] at hn
    have h1 := hN.lt_iff_lt.1 ((hi n).trans_lt hn.2)
    have h2 := hN.lt_iff_lt.1 (hn.1.trans_lt (hi' n))
    omega
  -- the sequence of the signs
  have bounded (n : ℕ) : ‖((SignType.sign (u (k (i n)) n) : SignType) : ℝ)‖ ≤ 1 :=
    SequenceSpaces.abs_sign_le _
  let y : ell ∞ := ⟨fun n => SignType.sign (u (k (i n)) n),
    memℓp_infty ⟨1, by rintro _ ⟨n, rfl⟩; exact bounded n⟩⟩
  have half (j : ℕ) : 1 / 2 ≤ Φ y (u (k j)) := by
    have total := hasSum_abs (u (k j))
    rw [norm] at total
    refine half_le total (hΦ y (u (k j))) bounded (fun n hn => ?_) (block j)
    -- on the block the products are the absolute values
    change u (k j) n * SignType.sign (u (k (i n)) n) = _
    rw [index hn, self_mul_sign]
  have := ge_of_tendsto ((weak (Φ y)).comp hk.tendsto_atTop) (Eventually.of_forall half)
  norm_num at this

/-- `ana.duality.schur.proof`. If `φ (x k) → φ a` for every continuous linear function `φ` on
`ℓ^1`, then `‖x k - a‖ → 0`. -/
theorem schur (x : ℕ → ell 1) (a : ell 1)
    (weak : ∀ φ : ell 1 →L[ℝ] ℝ, Tendsto (fun k => φ (x k)) atTop (𝓝 (φ a))) :
    Tendsto (fun k => ‖x k - a‖) atTop (𝓝 0) := by
  -- the differences converge weakly to `0`
  have weak0 (φ : ell 1 →L[ℝ] ℝ) : Tendsto (fun k => φ (x k - a)) atTop (𝓝 0) := by
    simpa using (weak φ).sub_const (φ a)
  by_contra hn
  -- a subsequence with norms at least `ε`
  obtain ⟨ε, hε, often⟩ : ∃ ε > 0, ∃ᶠ k in atTop, ε ≤ ‖x k - a‖ := by
    by_contra! h
    refine hn (Metric.tendsto_nhds.2 fun ε hε => ?_)
    refine (h ε hε).mono fun k hk => ?_
    rwa [dist_zero_right, norm_norm]
  obtain ⟨r, hr, large⟩ := extraction_of_frequently_atTop often
  have pos (k : ℕ) : 0 < ‖x (r k) - a‖ := hε.trans_le (large k)
  -- divide by the norms
  refine contradiction (fun k => ‖x (r k) - a‖⁻¹ • (x (r k) - a)) (fun k => ?_) fun φ => ?_
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (pos k).ne']
  · have lim : Tendsto (fun k => ε⁻¹ * |φ (x (r k) - a)|) atTop (𝓝 0) := by
      simpa using (((weak0 φ).comp hr.tendsto_atTop).abs).const_mul ε⁻¹
    refine squeeze_zero_norm (fun k => ?_) lim
    rw [map_smul, norm_smul, norm_inv, norm_norm, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hε (large k)) (abs_nonneg _)

end Arche.Lessons.Duality.Schur

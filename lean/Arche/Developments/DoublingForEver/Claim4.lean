import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed

set_option autoImplicit false

open Filter Finset Topology

namespace Arche.Developments.DoublingForEver.Claim4

/-!
Certificate for the claim `m4` of `dev.ana.tauberian.methods.doubling-for-ever`, stated in the section
"Weights that keep every limit".

The numbers are the real or the complex numbers (`𝕜` with `RCLike 𝕜`). The weight of `x k` in `y n` is
`w n k`.
-/

variable {𝕜 : Type*} [RCLike 𝕜]

/-- With weights whose sizes have a finite sum, a sequence with a limit has an absolutely convergent
weighted sum. -/
theorem summable_weighted {w x : ℕ → 𝕜} {l : 𝕜} (hw : Summable fun k => ‖w k‖)
    (hx : Tendsto x atTop (𝓝 l)) : Summable fun k => ‖w k * x k‖ := by
  obtain ⟨C, hC⟩ := hx.norm.bddAbove_range
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) (hw.mul_right C)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hC (Set.mem_range_self k)) (norm_nonneg _)

/-- The argument of the text. The early places lose their weight. The late `x k` are closer than `ε` to
the limit, and all their weights together, with their sizes, make at most `M ε` of this error. -/
theorem keeps {w : ℕ → ℕ → 𝕜} {M : ℝ} (h1 : ∀ k, Tendsto (fun n => w n k) atTop (𝓝 0))
    (h2 : Tendsto (fun n => ∑' k, w n k) atTop (𝓝 1))
    (h3 : ∀ n, Summable (fun k => ‖w n k‖) ∧ ∑' k, ‖w n k‖ ≤ M) {x : ℕ → 𝕜} {l : 𝕜}
    (hx : Tendsto x atTop (𝓝 l)) : Tendsto (fun n => ∑' k, w n k * x k) atTop (𝓝 l) := by
  have hd : Tendsto (fun k => x k - l) atTop (𝓝 0) := by simpa using hx.sub_const l
  have M0 : 0 ≤ M := (tsum_nonneg fun _ => norm_nonneg _).trans (h3 0).2
  -- the errors, with the weights, go to `0`
  have key : Tendsto (fun n => ∑' k, w n k * (x k - l)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro d d0
    have e0 : 0 < d / (2 * (M + 1)) := by positivity
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 hd _ e0
    have early : Tendsto (fun n => ∑ k ∈ range K, ‖w n k‖ * ‖x k - l‖) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum (range K) fun k _ => (h1 k).norm.mul_const ‖x k - l‖
    filter_upwards [early.eventually (gt_mem_nhds (half_pos d0))] with n hn
    have s := summable_weighted (h3 n).1 hd
    have late : ∑' k, ‖w n (k + K) * (x (k + K) - l)‖ ≤ M * (d / (2 * (M + 1))) := by
      calc _ ≤ ∑' k, ‖w n (k + K)‖ * (d / (2 * (M + 1))) := by
            refine ((summable_nat_add_iff K).2 s).tsum_le_tsum (fun k => ?_)
              (((summable_nat_add_iff K).2 (h3 n).1).mul_right _)
            rw [norm_mul]
            have := (hK (k + K) (Nat.le_add_left K k)).le
            rw [dist_zero_right] at this
            exact mul_le_mul_of_nonneg_left this (norm_nonneg _)
        _ = (∑' k, ‖w n (k + K)‖) * (d / (2 * (M + 1))) := tsum_mul_right
        _ ≤ M * (d / (2 * (M + 1))) := by
            refine mul_le_mul_of_nonneg_right (le_trans ?_ (h3 n).2) e0.le
            rw [← (h3 n).1.sum_add_tsum_nat_add K]
            exact le_add_of_nonneg_left (sum_nonneg fun _ _ => norm_nonneg _)
    have small : M * (d / (2 * (M + 1))) ≤ d / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
      nlinarith
    rw [dist_zero_right]
    calc _ ≤ ∑' k, ‖w n k * (x k - l)‖ := norm_tsum_le_tsum_norm s
      _ = ∑ k ∈ range K, ‖w n k‖ * ‖x k - l‖ + ∑' k, ‖w n (k + K) * (x (k + K) - l)‖ := by
          rw [← s.sum_add_tsum_nat_add K]
          simp only [norm_mul]
      _ < d := by linarith
  have := key.add (h2.mul_const l)
  rw [zero_add, one_mul] at this
  refine this.congr fun n => ?_
  have s := (summable_weighted (h3 n).1 hd).of_norm
  rw [← tsum_mul_right, ← s.tsum_add ((h3 n).1.of_norm.mul_right l)]
  exact tsum_congr fun k => by ring

/-- The table with the weight `a n` at the place `n`, the weight `b n` at the place `n + 1`, and `0`
everywhere else. -/
def pair (a b : ℕ → 𝕜) (n k : ℕ) : 𝕜 := if k = n then a n else if k = n + 1 then b n else 0

/-- What this table makes of a sequence. -/
theorem pair_hasSum (a b x : ℕ → 𝕜) (n : ℕ) :
    HasSum (fun k => pair a b n k * x k) (a n * x n + b n * x (n + 1)) := by
  have h : HasSum (fun k => pair a b n k * x k) (∑ k ∈ {n, n + 1}, pair a b n k * x k) :=
    hasSum_sum_of_ne_finset_zero fun k hk => by
      simp only [mem_insert, mem_singleton, not_or] at hk
      simp [pair, hk.1, hk.2]
  rw [sum_pair (by omega)] at h
  simpa [pair] using h

theorem pair_sum (a b : ℕ → 𝕜) (n : ℕ) : HasSum (pair a b n) (a n + b n) := by
  simpa using pair_hasSum a b (fun _ => 1) n

theorem pair_sizes (a b : ℕ → 𝕜) (n : ℕ) : HasSum (fun k => ‖pair a b n k‖) (‖a n‖ + ‖b n‖) := by
  have h := pair_sum (fun n => ‖a n‖) (fun n => ‖b n‖) n
  convert h using 2 with k
  unfold pair
  split_ifs <;> simp

/-- Every place fades, because the two weights move away. -/
theorem pair_fades (a b : ℕ → 𝕜) (k : ℕ) : Tendsto (fun n => pair a b n k) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop k] with n hn
  simp [pair, hn.ne, (hn.trans (Nat.lt_succ_self n)).ne]

/-- The claim `m4`. -/
theorem certificate (𝕜 : Type*) [RCLike 𝕜] :
    -- the three conditions are enough: the sums `y n` exist, even absolutely, and go to the same limit
    (∀ (w : ℕ → ℕ → 𝕜) (M : ℝ), (∀ k, Tendsto (fun n => w n k) atTop (𝓝 0)) →
      Tendsto (fun n => ∑' k, w n k) atTop (𝓝 1) →
      (∀ n, Summable (fun k => ‖w n k‖) ∧ ∑' k, ‖w n k‖ ≤ M) →
      ∀ (x : ℕ → 𝕜) (l : 𝕜), Tendsto x atTop (𝓝 l) →
        (∀ n, Summable fun k => ‖w n k * x k‖) ∧
        Tendsto (fun n => ∑' k, w n k * x k) atTop (𝓝 l)) ∧
    -- the table of `y n = n * x n - (n - 1) * x (n + 1)`: the weights are `n` and `-(n - 1)`
    (∃ w : ℕ → ℕ → 𝕜,
      (∀ (x : ℕ → 𝕜) n, HasSum (fun k => w n k * x k) (n * x n - (n - 1) * x (n + 1))) ∧
      -- every place fades, and the weights add up to `1`, but their sizes to `2 n - 1`
      (∀ k, Tendsto (fun n => w n k) atTop (𝓝 0)) ∧
      (∀ n, HasSum (w n) 1) ∧
      (∀ n ≥ 1, HasSum (fun k => ‖w n k‖) (2 * n - 1))) ∧
    -- it spoils the limit `0` of `(-1) ^ n / √n`
    (∀ x : ℕ → 𝕜, (∀ n ≥ 1, x n = (-1) ^ n / (√n : ℝ)) →
      Tendsto x atTop (𝓝 0) ∧
      (∀ n : ℕ, 1 ≤ n → √n ≤ ‖n * x n - (n - 1) * x (n + 1)‖) ∧
      ¬ ∃ l, Tendsto (fun n : ℕ => n * x n - (n - 1) * x (n + 1)) atTop (𝓝 l)) := by
  refine ⟨fun w M h1 h2 h3 x l hx => ⟨fun n => summable_weighted (h3 n).1 hx, keeps h1 h2 h3 hx⟩,
    ⟨pair (fun n => n) (fun n => -(n - 1)), fun x n => ?_, pair_fades _ _, fun n => ?_,
      fun n hn => ?_⟩, fun x hx => ?_⟩
  · convert pair_hasSum _ _ x n using 1; ring
  · convert pair_sum _ _ n using 1; ring
  · convert pair_sizes _ _ n using 1
    have : (n : 𝕜) - 1 = ((n - 1 : ℕ) : 𝕜) := by push_cast [hn]; rfl
    rw [norm_neg, this, RCLike.norm_natCast, RCLike.norm_natCast]
    push_cast [hn]; ring
  · have big : ∀ n : ℕ, 1 ≤ n → √n ≤ ‖n * x n - (n - 1) * x (n + 1)‖ := fun n hn => by
      have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      -- the two parts have the same sign
      have e : n * x n - (n - 1) * x (n + 1) =
          (-1) ^ n * ((n / √n + (n - 1) / √(n + 1 : ℕ) : ℝ) : 𝕜) := by
        rw [hx n hn, hx (n + 1) (by omega)]
        push_cast; ring
      have p : 0 ≤ ((n : ℝ) - 1) / √(n + 1 : ℕ) := div_nonneg (by linarith) (Real.sqrt_nonneg _)
      rw [e, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, RCLike.norm_ofReal,
        Real.div_sqrt]
      exact (le_add_of_nonneg_right p).trans (le_abs_self _)
    have grow : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    refine ⟨?_, big, ?_⟩
    · rw [tendsto_zero_iff_norm_tendsto_zero]
      refine grow.inv_tendsto_atTop.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      simp [hx n hn, abs_of_nonneg]
    · rintro ⟨l, hl⟩
      exact not_tendsto_nhds_of_tendsto_atTop
        (tendsto_atTop_mono' _ ((eventually_ge_atTop 1).mono big) grow) _ hl.norm

end Arche.Developments.DoublingForEver.Claim4

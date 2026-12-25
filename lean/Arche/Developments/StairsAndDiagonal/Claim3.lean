import Arche.Lessons.SecondProofs.Termwise

set_option autoImplicit false

open Set Filter Topology
open scoped ContDiff

namespace Arche.Developments.StairsAndDiagonal.Claim3

/-!
Certificate for the claim `m3` of `dev.ana.exchange.derivative.stairs-and-diagonal`: the small wave
`x / (1 + n² x²)`. The statement of the block, `Termwise.Claim`, and the wave `Termwise.g`, with
`g 0 = 0`, are those of the certificate of `ana.second-proofs.false-termwise`.
-/

open Arche.Lessons.SecondProofs

/-- The claim `m3`. -/
theorem certificate :
    -- the wave is at most `1/(2n)` high, and this height is reached at `1/n`
    (∀ n : ℕ, 1 ≤ n → (∀ x : ℝ, |x / (1 + (n : ℝ) ^ 2 * x ^ 2)| ≤ 1 / (2 * (n : ℝ))) ∧
      (1 / n : ℝ) / (1 + (n : ℝ) ^ 2 * (1 / n) ^ 2) = 1 / (2 * n)) ∧
    -- its slope at `0` is `1`
    (∀ n : ℕ, 1 ≤ n → HasDerivAt (fun x : ℝ => x / (1 + (n : ℝ) ^ 2 * x ^ 2)) 1 0) ∧
    -- at every other point the slopes go to `0`
    (∀ x : ℝ, x ≠ 0 →
      Tendsto (fun n : ℕ => deriv (fun x : ℝ => x / (1 + (n : ℝ) ^ 2 * x ^ 2)) x) atTop (𝓝 0)) ∧
    -- the terms `f_n = g_n - g_(n-1)` with `g_0 = 0` have the sums `g_n`; they satisfy all the
    -- assumptions of the block: they are smooth, the sums converge uniformly to `0`, and the
    -- slopes have a sum at every point
    ((∀ n : ℕ, 1 ≤ n → Termwise.g n = fun x : ℝ => x / (1 + (n : ℝ) ^ 2 * x ^ 2)) ∧
      (∀ x, Termwise.g 0 x = 0) ∧
      (∀ n x, Termwise.partialSum (Termwise.diffs Termwise.g) n x = Termwise.g n x) ∧
      (∀ n, ContDiff ℝ ∞ (Termwise.diffs Termwise.g n)) ∧
      TendstoUniformly (Termwise.partialSum (Termwise.diffs Termwise.g)) (fun _ => 0) atTop ∧
      (∀ x, x ≠ 0 → Termwise.SumsTo (Termwise.D (Termwise.diffs Termwise.g)) x 0) ∧
      -- but at `0` the slopes have the sum `1`, and the limit has the slope `0`
      Termwise.SumsTo (Termwise.D (Termwise.diffs Termwise.g)) 0 1) ∧
    -- so the statement in the block is false
    ¬ Termwise.Claim := by
  obtain ⟨no, ⟨h1, h2, h3, h4, h5⟩, -⟩ := Termwise.termwise
  refine ⟨fun n hn => ⟨fun x => ?_, ?_⟩, fun n hn => ?_, fun x hx => ?_,
    ⟨fun n hn => Termwise.g_pos hn, Termwise.g_zero, h2, h1, h3, h4, h5⟩, no⟩
  · have := Termwise.g_bound hn x
    rw [Termwise.g_pos hn] at this
    exact this
  · have : (n : ℝ) ≠ 0 := by positivity
    field_simp
    norm_num
  · have d := (((Termwise.g_smooth n).differentiable (by simp)) 0).hasDerivAt
    rw [Termwise.g_deriv hn, Termwise.g_pos hn] at d
    simpa using d
  · refine (Termwise.g_deriv_lim hx).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Termwise.g_pos hn]

end Arche.Developments.StairsAndDiagonal.Claim3

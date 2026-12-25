import Arche.Lessons.First.W5Exchange.Shared
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# The majorant criterion of Weierstrass

Certificate for `ana.exchange.majorant.proof`. The maps are numbered from `0`, so that the partial
sum after `n` terms is `f₀ + ⋯ + fₙ₋₁` and the remainder is `fₙ + fₙ₊₁ + ⋯`.
-/

namespace Arche.Lessons.First.W5Exchange.Majorant

open Filter Topology Finset
open Arche.Lessons.First.W5Near.Series Arche.Lessons.First.W5Exchange.Shared

variable {S V : Type*} [NormedAddCommGroup V] {f : ℕ → S → V} {M : ℕ → ℝ} {T : ℝ}

/-- Step 1. By comparison with `∑ Mₖ` the series converges absolutely at each point. -/
theorem absolutely (hf : ∀ k s, ‖f k s‖ ≤ M k) (hM : ConvergesTo M T) (s : S) :
    ConvergesAbsolutely fun k => f k s := by
  have hmono : Monotone fun n => ∑ i ∈ range n, M i := by
    refine monotone_nat_of_le_succ fun n => ?_
    rw [sum_range_succ]
    exact le_add_of_nonneg_right ((norm_nonneg _).trans (hf n s))
  exact absolutely_of_bounded (M := T) fun n =>
    (sum_le_sum fun k _ => hf k s).trans (hmono.ge_of_tendsto hM n)

/-- Step 2. A remainder of the series is at most as long as the remainder of `∑ Mₖ`. -/
theorem remainder_le (hf : ∀ k s, ‖f k s‖ ≤ M k) (hM : ConvergesTo M T) {s : S} {v : V} (n : ℕ)
    (hv : ConvergesTo (fun k => f (n + k) s) v) : ‖v‖ ≤ T - ∑ k ∈ range n, M k := by
  have hMn : ConvergesTo (fun k => M (n + k)) (T - ∑ k ∈ range n, M k) := tail hM n
  -- the remainder is itself an absolutely convergent series
  obtain ⟨L, hL⟩ := absolutely (f := fun k => f (n + k)) (fun k s => hf (n + k) s) hMn s
  calc ‖v‖ ≤ L := norm_sum_le_sum hv hL
    _ ≤ T - ∑ k ∈ range n, M k :=
      le_of_tendsto_of_tendsto' hL hMn fun m => sum_le_sum fun k _ => hf (n + k) s

/-- Step 2. The partial sums converge uniformly. -/
theorem uniformly (hf : ∀ k s, ‖f k s‖ ≤ M k) (hM : ConvergesTo M T) {F : S → V}
    (hF : ∀ s, ConvergesTo (fun k => f k s) (F s)) :
    TendstoUniformly (fun n s => ∑ k ∈ range n, f k s) F atTop := by
  have h0 : Tendsto (fun n => T - ∑ k ∈ range n, M k) atTop (𝓝 0) := by
    simpa using hM.const_sub T
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [h0.eventually (gt_mem_nhds hε)] with n hn s
  rw [dist_eq_norm]
  exact (remainder_le hf hM n (tail (hF s) n)).trans_lt hn

/-- `ana.exchange.majorant.proof`. Let `‖fₖ(s)‖ ≤ Mₖ` for all `s` and `k`, and let `∑ Mₖ` have the
sum `T`. (a) At each point `∑ fₖ(s)` converges absolutely, and it has a sum `F s`. (b) The partial
sums converge uniformly to `F`; the remainder `∑_{k≥n} fₖ(s)` is at most as long as
`∑_{k≥n} Mₖ`, which is `T - (M₀ + ⋯ + Mₙ₋₁)`. (c) If `S` is a metric space and all `fₖ` are
continuous, then `F` is continuous. -/
theorem majorant [CompleteSpace V] (hf : ∀ k s, ‖f k s‖ ≤ M k) (hM : ConvergesTo M T) :
    ∃ F : S → V,
      (∀ s, ConvergesAbsolutely (fun k => f k s) ∧ ConvergesTo (fun k => f k s) (F s)) ∧
      TendstoUniformly (fun n s => ∑ k ∈ range n, f k s) F atTop ∧
      (∀ n, ∃ R, ConvergesTo (fun k => M (n + k)) R ∧
        ∀ s, ∃ v, ConvergesTo (fun k => f (n + k) s) v ∧ ‖v‖ ≤ R) ∧
      (∀ [MetricSpace S], (∀ k, Continuous (f k)) → Continuous F) := by
  choose F hF using fun s => converges (absolutely hf hM s)
  have hunif := uniformly hf hM hF
  refine ⟨F, fun s => ⟨absolutely hf hM s, hF s⟩, hunif, fun n => ⟨_, tail hM n, fun s =>
    ⟨_, tail (hF s) n, remainder_le hf hM n (tail (hF s) n)⟩⟩, ?_⟩
  -- Step 3. The partial sums are continuous, and a uniform limit of continuous maps is continuous.
  intro _ hc
  exact hunif.continuous (Frequently.of_forall fun n => continuous_finsetSum _ fun k _ => hc k)

end Arche.Lessons.First.W5Exchange.Majorant

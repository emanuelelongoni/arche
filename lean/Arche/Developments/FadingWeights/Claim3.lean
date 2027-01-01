import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

set_option autoImplicit false

open Filter Finset Topology

namespace Arche.Developments.FadingWeights.Claim3

/-!
Certificate for the claim `m3` of `dev.ana.series.abel.fading-weights`: averages with fading weights
keep limits.

The terms `a_k` lie in a real Banach space `E`, for example in the real or in the complex numbers. They
are numbered `k = 0, 1, 2, …`; so `a k` is the term with the number `k + 1` of the text.
-/

/-- Fading weights: no weight is negative, for every `n` the weights add up to `1`, and every single
place loses its weight if `n` grows. -/
def Fading (w : ℕ → ℕ → ℝ) : Prop :=
  (∀ n k, 0 ≤ w n k) ∧ (∀ n, HasSum (w n) 1) ∧ ∀ k, Tendsto (fun n => w n k) atTop (𝓝 0)

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- With weights that are not negative and have a finite sum, the weighted terms of a sequence with a limit
have sizes with a finite sum. In a complete space they then have a sum themselves. -/
theorem summable_weighted {w : ℕ → ℝ} (h0 : ∀ k, 0 ≤ w k) (h1 : Summable w) {a : ℕ → E} {l : E}
    (ha : Tendsto a atTop (𝓝 l)) : Summable fun k => ‖w k • a k‖ := by
  obtain ⟨M, hM⟩ := ha.norm.bddAbove_range
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) (h1.mul_right M)
  rw [norm_smul, Real.norm_of_nonneg (h0 k)]
  exact mul_le_mul_of_nonneg_left (hM (Set.mem_range_self k)) (h0 k)

/-- The argument of the text, for any way `L` in which the averages may be numbered. From a place `N`
on the terms are closer than `ε` to the limit and are together wrong by at most `ε`. The finitely many
terms before `N` lose their weight. -/
theorem fading_tendsto [CompleteSpace E] {ι : Type*} {L : Filter ι} {w : ι → ℕ → ℝ}
    (h0 : ∀ᶠ i in L, ∀ k, 0 ≤ w i k) (h1 : ∀ᶠ i in L, HasSum (w i) 1)
    (h2 : ∀ k, Tendsto (fun i => w i k) L (𝓝 0)) {a : ℕ → E} {l : E}
    (ha : Tendsto a atTop (𝓝 l)) : Tendsto (fun i => ∑' k, w i k • a k) L (𝓝 l) := by
  rw [Metric.tendsto_nhds]
  intro d hd
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 ha (d / 2) (half_pos hd)
  have early : Tendsto (fun i => ∑ k ∈ range N, w i k * ‖a k - l‖) L (𝓝 0) := by
    simpa using tendsto_finsetSum (range N) fun k _ => (h2 k).mul_const ‖a k - l‖
  filter_upwards [h0, h1, early.eventually (gt_mem_nhds (half_pos hd))] with i p s e
  have sa : Summable fun k => w i k • a k := (summable_weighted p s.summable ha).of_norm
  have sl : HasSum (fun k => w i k • l) l := by simpa using s.smul_const l
  have sd : Summable fun k => ‖w i k • (a k - l)‖ :=
    summable_weighted p s.summable (ha.sub_const l)
  have sN := (summable_nat_add_iff N).2 sd
  have wN := (summable_nat_add_iff N).2 s.summable
  have late : ∑' k, ‖w i (k + N) • (a (k + N) - l)‖ ≤ d / 2 := by
    calc _ ≤ ∑' k, w i (k + N) * (d / 2) := by
          refine sN.tsum_le_tsum (fun k => ?_) (wN.mul_right _)
          rw [norm_smul, Real.norm_of_nonneg (p _), ← dist_eq_norm]
          exact mul_le_mul_of_nonneg_left (hN _ (Nat.le_add_left N k)).le (p _)
      _ = (∑' k, w i (k + N)) * (d / 2) := tsum_mul_right
      _ ≤ 1 * (d / 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (half_pos hd).le
          rw [← s.tsum_eq, ← s.summable.sum_add_tsum_nat_add N]
          exact le_add_of_nonneg_left (sum_nonneg fun k _ => p k)
      _ = d / 2 := one_mul _
  have eq : (∑' k, w i k • a k) - l = ∑' k, w i k • (a k - l) := by
    simp only [smul_sub]
    rw [sa.tsum_sub sl.summable, sl.tsum_eq]
  rw [dist_eq_norm, eq]
  calc _ ≤ ∑' k, ‖w i k • (a k - l)‖ := norm_tsum_le_tsum_norm sd
    _ = ∑ k ∈ range N, w i k * ‖a k - l‖ + ∑' k, ‖w i (k + N) • (a (k + N) - l)‖ := by
        rw [← sd.sum_add_tsum_nat_add N]
        congr 1
        exact sum_congr rfl fun k _ => by rw [norm_smul, Real.norm_of_nonneg (p k)]
    _ < d := by linarith

end

/-- The weights of the usual average of the first `n + 1` terms: `1/(n + 1)` for these, and `0` for the
others. -/
noncomputable def equal (n k : ℕ) : ℝ := if k < n + 1 then 1 / ((n : ℝ) + 1) else 0

theorem equal_fading : Fading equal := by
  refine ⟨fun n k => ?_, fun n => ?_, fun k => ?_⟩
  · unfold equal; split_ifs <;> positivity
  · have h : HasSum (equal n) (∑ k ∈ range (n + 1), equal n k) :=
      hasSum_sum_of_ne_finset_zero fun k hk => ite_eq_right (by simpa using hk)
    have e : ∑ k ∈ range (n + 1), equal n k = 1 := by
      rw [sum_congr rfl fun k hk => show equal n k = 1 / ((n : ℝ) + 1) from
        ite_eq_left (mem_range.1 hk)]
      simp
      field_simp
    rwa [e] at h
  · refine tendsto_one_div_add_atTop_nhds_zero_nat.congr' ?_
    filter_upwards [eventually_ge_atTop k] with n hn
    exact (ite_eq_left (by omega)).symm

theorem tsum_equal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a : ℕ → E) (n : ℕ) :
    ∑' k, equal n k • a k = (1 / ((n : ℝ) + 1)) • ∑ k ∈ range (n + 1), a k := by
  rw [tsum_eq_sum (s := range (n + 1)) fun k hk => by
    rw [equal, ite_eq_right (by simpa using hk), zero_smul], smul_sum]
  exact sum_congr rfl fun k hk => by rw [equal, ite_eq_left (mem_range.1 hk)]

/-- The claim `m3`. -/
theorem certificate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (a : ℕ → E) (l : E) (ha : Tendsto a atTop (𝓝 l)) :
    -- the averages of the first `n` terms tend to `l`
    Tendsto (fun n : ℕ => (1 / (n : ℝ)) • ∑ k ∈ range n, a k) atTop (𝓝 l) ∧
    -- with any fading weights the weighted averages converge absolutely and tend to `l`
    (∀ w, Fading w → (∀ n, Summable fun k => ‖w n k • a k‖) ∧
      Tendsto (fun n => ∑' k, w n k • a k) atTop (𝓝 l)) ∧
    -- the usual averages are the case of equal weights, and these are fading
    (Fading equal ∧
      ∀ n, ∑' k, equal n k • a k = (1 / ((n : ℝ) + 1)) • ∑ k ∈ range (n + 1), a k) := by
  have main : ∀ w, Fading w → (∀ n, Summable fun k => ‖w n k • a k‖) ∧
      Tendsto (fun n => ∑' k, w n k • a k) atTop (𝓝 l) := fun w h =>
    ⟨fun n => summable_weighted (h.1 n) (h.2.1 n).summable ha,
      fading_tendsto (Eventually.of_forall h.1) (Eventually.of_forall h.2.1) h.2.2 ha⟩
  refine ⟨(tendsto_add_atTop_iff_nat 1).1 ?_, main, equal_fading, tsum_equal a⟩
  simpa only [tsum_equal, Nat.cast_add, Nat.cast_one] using (main equal equal_fading).2

end Arche.Developments.FadingWeights.Claim3

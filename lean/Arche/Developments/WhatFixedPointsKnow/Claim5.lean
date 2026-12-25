import Arche.Developments.WhatFixedPointsKnow.Basic

set_option autoImplicit false

namespace Arche.Developments.WhatFixedPointsKnow.Claim5

open Filter Topology

/-!
Certificate for the claim `m5` of `dev.ana.contract.converse.what-fixed-points-know`, stated in the
section "Two proofs with one root". The move that starts at `x` is `dist x (T x)`, and `T^[n]` is
`n` steps of `T`. `Compact` is the definition of the reading, by sequences, from `Basic`.
-/

/-- The claim `m5`. -/
theorem certificate :
    (∀ (X : Type*) [MetricSpace X] [Nonempty X] (T : X → X) (q : ℝ), q < 1 →
      (∀ x y, dist (T x) (T y) ≤ q * dist x y) →
      (∀ x, dist (T x) (T (T x)) ≤ q * dist x (T x)) ∧
      (∀ x (n : ℕ), dist (T^[n] x) (T (T^[n] x)) ≤ q ^ n * dist x (T x)) ∧
      -- there are points that hardly move
      (∀ ε > 0, ∃ x, dist x (T x) < ε) ∧
      -- and they are close together
      (∀ x y, dist x y ≤ (dist x (T x) + dist y (T y)) / (1 - q)) ∧
      -- so they settle by themselves
      (∀ y : ℕ → X, Tendsto (fun n => dist (y n) (T (y n))) atTop (𝓝 0) → CauchySeq y ∧
        (CompleteSpace X → ∃ p, Tendsto y atTop (𝓝 p) ∧ dist p (T p) = 0))) ∧
    (∀ (K : Type*) [MetricSpace K], Compact K → CompleteSpace K) ∧
    CompleteSpace ℝ ∧ ¬ Compact ℝ := by
  refine ⟨?_, ?_, inferInstance, ?_⟩
  · intro X _ _ T q hq h
    have pos : 0 < 1 - q := sub_pos.2 hq
    have close (x y : X) : dist x y ≤ (dist x (T x) + dist y (T y)) / (1 - q) := by
      rw [le_div_iff₀ pos]
      have a := dist_triangle4 x (T x) (T y) y
      rw [dist_comm (T y) y] at a
      linarith [h x y]
    have small (x : X) (n : ℕ) : dist (T^[n] x) (T (T^[n] x)) ≤ q ^ n * dist x (T x) := by
      rcases le_or_gt 0 q with h0 | h0
      · induction n with
        | zero => simp
        | succ n ih =>
          rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
          exact (h _ _).trans (mul_le_mul_of_nonneg_left ih h0)
      · -- a negative factor is possible only if all distances are 0
        have zero (a b : X) : dist a b = 0 := by
          have := h a b
          nlinarith [dist_nonneg (x := T a) (y := T b), dist_nonneg (x := a) (y := b)]
        simp [zero]
    have settle (y : ℕ → X) (hy : Tendsto (fun n => dist (y n) (T (y n))) atTop (𝓝 0)) :
        CauchySeq y := by
      refine Metric.cauchySeq_iff.2 fun ε hε => ?_
      obtain ⟨N, hN⟩ := eventually_atTop.1
        (hy.eventually_lt_const (show 0 < ε * (1 - q) / 2 by positivity))
      refine ⟨N, fun m hm n hn => (close _ _).trans_lt ?_⟩
      rw [div_lt_iff₀ pos]
      linarith [hN m hm, hN n hn]
    refine ⟨fun x => h _ _, small, fun ε hε => ?_, close, fun y hy => ⟨settle y hy, fun _ => ?_⟩⟩
    · obtain ⟨x⟩ := ‹Nonempty X›
      rcases le_or_gt 0 q with h0 | h0
      · have lim : Tendsto (fun n : ℕ => q ^ n * dist x (T x)) atTop (𝓝 0) := by
          simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0 hq).mul_const (dist x (T x))
        obtain ⟨n, hn⟩ := (lim.eventually_lt_const hε).exists
        exact ⟨_, (small x n).trans_lt hn⟩
      · refine ⟨x, lt_of_le_of_lt ?_ hε⟩
        have := h x (T x)
        nlinarith [dist_nonneg (x := T x) (y := T (T x)), dist_nonneg (x := x) (y := T x)]
    · obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete (settle y hy)
      have cont : Continuous T := by
        refine (LipschitzWith.of_dist_le_mul (K := 1) fun x y => ?_).continuous
        have := h x y
        have : q * dist x y ≤ 1 * dist x y := mul_le_mul_of_nonneg_right hq.le dist_nonneg
        push_cast
        linarith
      exact ⟨p, hp, tendsto_nhds_unique (hp.dist ((cont.tendsto p).comp hp)) hy⟩
  · intro K _ hK
    refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
    obtain ⟨p, φ, hφ, hp⟩ := hK u
    exact ⟨p, tendsto_nhds_of_cauchySeq_of_subseq hu hφ.tendsto_atTop hp⟩
  · intro h
    obtain ⟨p, φ, hφ, hp⟩ := h fun n => (n : ℝ)
    exact not_tendsto_nhds_of_tendsto_atTop
      (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop) p hp

end Arche.Developments.WhatFixedPointsKnow.Claim5

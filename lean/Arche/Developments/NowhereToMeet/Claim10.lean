import Arche.Lessons.First.W5Near.SameLimits

set_option autoImplicit false

/-!
Certificate for the claim `m10` of `dev.ana.near.nested.nowhere-to-meet`, stated in the section
"Same limits, other gaps": which sequences settle for the distance on the strip and not for the usual
one.

The map `squeeze` is the `h(x) = x / (1 + |x|)` of the page, `line` the usual distance and `squeezed`
the distance `d'` on the strip, all from the certificate of `ana.near.false-same-limits`.
-/

namespace Arche.Developments.NowhereToMeet.Claim10

open Filter Topology
open Arche.Lessons.First.W5Near.SameLimits

theorem settles_line {x : ℕ → ℝ} : IsCauchy line x ↔ CauchySeq x := by
  simp only [Metric.cauchySeq_iff, IsCauchy, line, Real.dist_eq, gt_iff_lt, ge_iff_le]

theorem settles_strip {x : ℕ → ℝ} : IsCauchy squeezed x ↔ CauchySeq fun n => squeeze (x n) := by
  simp only [Metric.cauchySeq_iff, IsCauchy, squeezed, Real.dist_eq, gt_iff_lt, ge_iff_le]

theorem squeeze_neg (x : ℝ) : squeeze (-x) = -squeeze x := by
  rw [squeeze, squeeze, abs_neg, neg_div]

/-- The numbers run off to the right exactly if their places on the strip go to the right end. -/
theorem right_end {x : ℕ → ℝ} :
    Tendsto x atTop atTop ↔ Tendsto (fun n => squeeze (x n)) atTop (𝓝 1) := by
  constructor
  · intro h
    refine tendsto_order.2 ⟨fun v hv => ?_, fun v hv => Eventually.of_forall fun n =>
      ((abs_lt.1 (abs_squeeze_lt (x n))).2).trans hv⟩
    -- a place `w` on the strip, to the right of `v`
    have hw : |max v 0| < 1 := by
      rw [abs_of_nonneg (le_max_right v 0)]
      exact max_lt hv one_pos
    filter_upwards [h.eventually_gt_atTop (unsqueeze (max v 0))] with n hn
    have := squeeze_strictMono hn
    rw [squeeze_unsqueeze hw] at this
    exact (le_max_left v 0).trans_lt this
  · intro h
    refine tendsto_atTop.2 fun M => ?_
    filter_upwards [h.eventually (lt_mem_nhds (abs_lt.1 (abs_squeeze_lt M)).2)] with n hn
    exact (squeeze_strictMono.lt_iff_lt.1 hn).le

/-- The same at the left end. -/
theorem left_end {x : ℕ → ℝ} :
    Tendsto x atTop atBot ↔ Tendsto (fun n => squeeze (x n)) atTop (𝓝 (-1)) := by
  rw [← tendsto_neg_atTop_iff, right_end]
  simp only [squeeze_neg]
  exact ⟨fun h => by simpa using h.neg, fun h => by simpa using h.neg⟩

/-- The claim `m10`. -/
theorem certificate :
    -- the two distances of the page
    (∀ x y : ℝ, line x y = |x - y| ∧ squeezed x y = |x / (1 + |x|) - y / (1 + |y|)|) ∧
    -- whatever settles for the usual distance settles on the strip
    (∀ x : ℕ → ℝ, IsCauchy line x → IsCauchy squeezed x) ∧
    -- the new ones are exactly the sequences that run off to one end, beyond every number
    ∀ x : ℕ → ℝ, (IsCauchy squeezed x ∧ ¬ IsCauchy line x) ↔
      (∀ M, ∃ N, ∀ n ≥ N, M < x n) ∨ ∀ M, ∃ N, ∀ n ≥ N, x n < M := by
  refine ⟨fun x y => ⟨rfl, rfl⟩, fun x h => ?_, fun x => ?_⟩
  · obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete (settles_line.1 h)
    exact settles_strip.2 ((squeeze_continuous.tendsto p).comp hp).cauchySeq
  have top : (∀ M, ∃ N, ∀ n ≥ N, M < x n) ↔ Tendsto x atTop atTop := by
    refine ⟨fun h => tendsto_atTop.2 fun M => ?_, fun h M =>
      eventually_atTop.1 (h.eventually_gt_atTop M)⟩
    exact (eventually_atTop.2 (h M)).mono fun _ hn => hn.le
  have bot : (∀ M, ∃ N, ∀ n ≥ N, x n < M) ↔ Tendsto x atTop atBot := by
    refine ⟨fun h => tendsto_atBot.2 fun M => ?_, fun h M =>
      eventually_atTop.1 (h.eventually_lt_atBot M)⟩
    exact (eventually_atTop.2 (h M)).mono fun _ hn => hn.le
  rw [top, bot, settles_line, settles_strip]
  constructor
  · rintro ⟨h, no⟩
    -- the places on the strip have a limit `u` with `|u| ≤ 1`
    obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete h
    have le : |u| ≤ 1 := le_of_tendsto' hu.abs fun n => (abs_squeeze_lt _).le
    rcases le.lt_or_eq with lt | eq
    · -- inside the strip the way back is continuous
      have := (unsqueeze_continuousAt lt).tendsto.comp hu
      simp only [Function.comp_def, unsqueeze_squeeze] at this
      exact absurd this.cauchySeq no
    · rcases eq_or_eq_neg_of_abs_eq eq with rfl | rfl
      · exact .inl (right_end.2 hu)
      · exact .inr (left_end.2 hu)
  · rintro (h | h)
    · refine ⟨(right_end.1 h).cauchySeq, fun c => ?_⟩
      obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete c
      exact not_tendsto_nhds_of_tendsto_atTop h p hp
    · refine ⟨(left_end.1 h).cauchySeq, fun c => ?_⟩
      obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete c
      exact not_tendsto_nhds_of_tendsto_atBot h p hp

end Arche.Developments.NowhereToMeet.Claim10

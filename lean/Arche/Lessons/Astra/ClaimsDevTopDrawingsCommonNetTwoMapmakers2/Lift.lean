import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevTopDrawingsCommonNetTwoMapmakers2.Lift
open MeasureTheory Set Real Filter Topology
noncomputable section

theorem regular (f d : ℝ → ℝ) (hf : ∀ x ∈ Icc (0:ℝ) 1, HasDerivWithinAt f (d x) (Icc 0 1) x)
    (hd : ContinuousOn d (Icc 0 1)) :
    let K := f '' (Icc 0 1 ∩ d ⁻¹' {0})
    IsCompact K ∧ volume K = 0 ∧ ∀ c ∉ K, (Icc (0:ℝ) 1 ∩ f ⁻¹' {c}).Finite := by
  have cont : ContinuousOn f (Icc 0 1) := fun x hx => (hf x hx).continuousWithinAt
  refine ⟨(isCompact_Icc.of_isClosed_subset (hd.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left).image_of_continuousOn
    (cont.mono inter_subset_left), ?_, ?_⟩
  · apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume (f' := fun _ => (0 : ℝ →L[ℝ] ℝ))
    · intro x hx
      have h := (hf x hx.1).mono (inter_subset_left (t := d ⁻¹' {0}))
      rw [show d x = 0 from hx.2] at h
      simpa using h.hasFDerivWithinAt
    · simp
  · intro c hc
    by_contra hi
    have hK := isCompact_Icc.of_isClosed_subset (cont.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := c))) inter_subset_left
    obtain ⟨x,hx,ha⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hi hK Subset.rfl
    have h := (hf x hx.1).mono (inter_subset_left (t := f ⁻¹' {c}))
    have z : HasDerivWithinAt f 0 (Icc 0 1 ∩ f ⁻¹' {c}) x :=
      (hasDerivWithinAt_const _ _ c).congr (fun y hy => hy.2) hx.2
    exact hc ⟨x,⟨hx.1,(h.derivWithin ha.uniqueDiffWithinAt).symm.trans (z.derivWithin ha.uniqueDiffWithinAt)⟩,hx.2⟩

/-- Heights with an infinite fibre on the interval. -/
def bad (f : ℝ → ℝ) : Set ℝ := {c | (Icc (0:ℝ) 1 ∩ f ⁻¹' {c}).Infinite}

private def oscillation (t : ℝ) := t * sin t⁻¹
private def speed (t : ℝ) := max 0 (oscillation t)
private def rise (x : ℝ) := ∫ t in (0:ℝ)..x, speed t

private lemma osc : Continuous oscillation := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  by_cases hx : x = 0
  · subst x
    have h : Tendsto (fun t : ℝ => ‖t‖) (𝓝 0) (𝓝 0) := by
      simpa using (continuousAt_id (x := (0:ℝ))).norm.tendsto
    rw [ContinuousAt, show oscillation 0 = 0 by simp [oscillation]]
    apply squeeze_zero_norm _ h
    intro t
    rw [oscillation, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (abs_sin_le_one _)
  · exact continuousAt_id.mul (Real.continuous_sin.continuousAt.comp (continuousAt_id.inv₀ hx))

private lemma speed_cont : Continuous speed := continuous_const.max osc

private lemma velocity (x : ℝ) : HasDerivAt rise (speed x) x :=
  intervalIntegral.integral_hasDerivAt_right (speed_cont.intervalIntegrable 0 x)
    (speed_cont.stronglyMeasurableAtFilter _ _) speed_cont.continuousAt

/-- Each phase occurs arbitrarily close to zero from the right. -/
private lemma phase (a : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ t ∈ Ioo (0:ℝ) r, oscillation t = t * sin a := by
  obtain ⟨n, hn⟩ := exists_lt_nsmul (show 0 < 2 * π by positivity) (r⁻¹ - a)
  rw [nsmul_eq_mul] at hn
  have h : r⁻¹ < a + n * (2 * π) := by linarith
  refine ⟨(a + n * (2 * π))⁻¹,
    ⟨inv_pos.mpr ((inv_pos.mpr hr).trans h), inv_lt_of_inv_lt₀ hr h⟩, ?_⟩
  rw [oscillation, inv_inv, sin_add_nat_mul_two_pi]

private lemma positive {x : ℝ} (hx : 0 < x) : 0 < rise x := by
  obtain ⟨t, ht, he⟩ := phase (π/2) hx
  have hp : 0 < speed t := by
    rw [speed, he, sin_pi_div_two, mul_one]
    exact ht.1.trans_le (le_max_right _ _)
  have h := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (f := fun _ => 0) (g := speed) hx continuousOn_const speed_cont.continuousOn
    (fun _ _ => le_max_left _ _) ⟨t, Ioo_subset_Icc_self ht, hp⟩
  simpa [rise] using h

/-- A negative phase gives an open interval where the primitive is constant. -/
private lemma plateau {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (h : oscillation x < 0) :
    rise x ∈ bad rise := by
  obtain ⟨a, b, hab, hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem (isOpen_Ioo.mem_nhds hx) ((isOpen_lt osc continuous_const).mem_nhds h))
  have hz : EqOn (deriv rise) 0 (Ioo a b) := by
    intro y hy
    change deriv rise y = 0
    rw [(velocity y).deriv, speed, max_eq_left (le_of_lt (hs hy).2)]
  have hd : Differentiable ℝ rise := fun y => (velocity y).differentiableAt
  refine (Ioo_infinite (hab.1.trans hab.2)).mono fun y hy => ⟨Ioo_subset_Icc_self (hs hy).1, ?_⟩
  exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hd.differentiableOn hz hy hab

private lemma small (ε : ℝ) (he : 0 < ε) : ∃ c ∈ bad rise, 0 < c ∧ c < ε := by
  have hz : rise 0 < ε := by simpa [rise] using he
  obtain ⟨δ, hd, hδ⟩ := Metric.mem_nhds_iff.mp
    ((velocity 0).continuousAt.eventually (gt_mem_nhds hz))
  obtain ⟨t, ht, eq⟩ := phase (-(π/2)) (lt_min zero_lt_one hd)
  have hneg : oscillation t < 0 := by
    rw [eq, sin_neg, sin_pi_div_two, mul_neg_one]
    exact neg_neg_of_pos ht.1
  have hdist : t ∈ Metric.ball (0:ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
    exact (lt_min_iff.mp ht.2).2
  exact ⟨_, plateau ⟨ht.1, (lt_min_iff.mp ht.2).1⟩ hneg, positive ht.1, hδ hdist⟩

/-- The good choice includes both endpoints. A single C¹ example defeats
both the finite-exceptions and the sufficiently-small-nonzero alternatives. -/
theorem certificate :
    (∀ f d : ℝ → ℝ, (∀ x ∈ Icc (0:ℝ) 1, HasDerivWithinAt f (d x) (Icc 0 1) x) →
      ContinuousOn d (Icc 0 1) →
      let K := f '' (Icc 0 1 ∩ d ⁻¹' {0})
      IsCompact K ∧ volume K = 0 ∧ volume (bad f) = 0 ∧
        ∀ c ∉ K, (Icc (0:ℝ) 1 ∩ f ⁻¹' {c}).Finite) ∧
    (∃ f d : ℝ → ℝ, (∀ x, HasDerivAt f (d x) x) ∧ Continuous d ∧
      (bad f ∩ Ioi 0).Infinite ∧ ∀ ε > 0, ∃ c ∈ bad f, 0 < c ∧ c < ε) ∧
    (∀ c : ℝ, c ∈ bad (fun _ => c)) := by
  refine ⟨?_, ⟨rise, speed, velocity, speed_cont, ?_, small⟩, ?_⟩
  · intro f d hf hd K
    obtain ⟨hk, hvol, good⟩ := regular f d hf hd
    exact ⟨hk, hvol, measure_mono_null (show bad f ⊆ K from
      fun c hc => by_contra fun h => hc (good c h)) hvol, good⟩
  · intro fin
    have hc : (0:ℝ) ∈ closure (bad rise ∩ Ioi 0) := by
      apply Metric.mem_closure_iff.mpr
      intro ε he
      obtain ⟨c, h, hc, hε⟩ := small ε he
      exact ⟨c, ⟨h, hc⟩, by rwa [dist_comm, Real.dist_eq, sub_zero, abs_of_pos hc]⟩
    rw [fin.isClosed.closure_eq] at hc
    exact lt_irrefl (0:ℝ) hc.2
  · intro c
    exact (Ioo_infinite (show (0:ℝ) < 1 by norm_num)).mono
      (fun _ hx => ⟨Ioo_subset_Icc_self hx, rfl⟩)

end
end Arche.Lessons.Astra.ClaimsDevTopDrawingsCommonNetTwoMapmakers2.Lift

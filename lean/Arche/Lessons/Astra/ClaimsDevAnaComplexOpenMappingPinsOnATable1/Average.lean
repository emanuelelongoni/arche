import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaComplexOpenMappingPinsOnATable1.Average

open Real Set Filter Topology MeasureTheory Metric
open scoped RealInnerProductSpace
noncomputable section

/-- Project onto c by taking the real part of conj(c) * f(t).
The squared distance identity gives strict inequality wherever f(t) ≠ c. -/
lemma average {f : ℝ → ℂ} {c : ℂ} (hf : ContinuousOn f (Icc 0 (2*π)))
    (hb : ∀ t ∈ Icc 0 (2*π), ‖f t‖ ≤ ‖c‖)
    (ha : (2*π)⁻¹ • (∫ t in (0:ℝ)..2*π, f t) = c) :
    ∀ t ∈ Icc 0 (2*π), f t = c := by
  let L : ℂ →L[ℝ] ℝ := innerSL ℝ c
  have he : (∫ t in (0:ℝ)..2*π, L (f t)) = ∫ _ in (0:ℝ)..2*π, ‖c‖^2 := by
    have hh := congrArg (fun z : ℂ => (2*π) • z) ha
    rw [smul_inv_smul₀ two_pi_pos.ne'] at hh
    rw [L.intervalIntegral_comp_comm (hf.intervalIntegrable_of_Icc two_pi_pos.le),
      hh,map_smul,intervalIntegral.integral_const,sub_zero]
    exact congrArg (fun r : ℝ => (2*π) • r) (real_inner_self_eq_norm_sq c)
  have bound (t) (ht : t ∈ Icc 0 (2*π)) :
      ‖c - f t‖^2 ≤ 2*(‖c‖^2 - L (f t)) := by
    change _ ≤ 2*(‖c‖^2 - ⟪c,f t⟫)
    rw [norm_sub_sq_real]
    nlinarith [sq_le_sq₀ (norm_nonneg (f t)) (norm_nonneg c) |>.mpr (hb t ht)]
  intro t ht
  by_contra hn
  apply he.not_lt
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    two_pi_pos (L.continuous.comp_continuousOn hf) continuousOn_const ?_ ⟨t,ht,?_⟩
  · intro y hy
    linarith [bound y (Ioc_subset_Icc_self hy), sq_nonneg ‖c-f y‖]
  · linarith [bound t ht, sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hn)))]

/-- Every sufficiently small circle through a nearby point has constant
values. The identity theorem extends the equality across the domain. -/
lemma peak {U : Set ℂ} {f : ℂ → ℂ} {a : ℂ} (ho : IsOpen U) (hc : IsConnected U)
    (hd : DifferentiableOn ℂ f U) (ha : a ∈ U) (hm : IsLocalMax (fun z => ‖f z‖) a) :
    ∀ z ∈ U, f z = f a := by
  have he : f =ᶠ[𝓝 a] (fun _ => f a) := by
    have h : ∀ᶠ z in 𝓝 a, z ∈ U ∧ ‖f z‖ ≤ ‖f a‖ :=
      (eventually_mem_set.mpr (ho.mem_nhds ha)).and hm
    obtain ⟨δ,hδ,sub⟩ := Metric.mem_nhds_iff.mp h
    filter_upwards [ball_mem_nhds a hδ] with z hz
    let r := dist z a
    have hr : 0 ≤ r := dist_nonneg
    have hsub : closedBall a r ⊆ ball a δ := closedBall_subset_ball (mem_ball.mp hz)
    have hU : closedBall a r ⊆ U := fun _ h => (sub (hsub h)).1
    have hcl : closure (ball a |r|) ⊆ U := by
      rw [abs_of_nonneg hr]
      exact closure_ball_subset_closedBall.trans hU
    have hmean := (hd.mono hcl).diffContOnCl.circleAverage (R := r)
    have hcircle (t) : circleMap a r t ∈ closedBall a r :=
      sphere_subset_closedBall (circleMap_mem_sphere a hr t)
    have hcont : ContinuousOn (fun t => f (circleMap a r t)) (Icc 0 (2*π)) :=
      hd.continuousOn.comp (continuous_circleMap a r).continuousOn
        (fun t _ => hU (hcircle t))
    have hz' : z ∈ circleMap a r '' Ioc 0 (2*π) := by
      rw [image_circleMap_Ioc,abs_of_nonneg hr]
      exact rfl
    obtain ⟨t,ht,htz⟩ := hz'
    change f z = f a
    rw [← htz]
    exact average hcont (fun t _ => (sub (hsub (hcircle t))).2) hmean t
      (Ioc_subset_Icc_self ht)
  exact fun _ hz => (hd.analyticOnNhd ho).eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const hc.isPreconnected ha he hz

theorem certificate :
    (∀ (f : ℝ → ℂ) (c : ℂ), ContinuousOn f (Icc 0 (2*π)) →
      (∀ t ∈ Icc 0 (2*π), ‖f t‖ ≤ ‖c‖) →
      (2*π)⁻¹ • (∫ t in (0:ℝ)..2*π, f t) = c →
      ∀ t ∈ Icc 0 (2*π), f t = c) ∧
    (∀ (U : Set ℂ) (f : ℂ → ℂ) (a : ℂ), IsOpen U → IsConnected U →
      DifferentiableOn ℂ f U → a ∈ U → IsLocalMax (fun z => ‖f z‖) a →
      ∀ z ∈ U, f z = f a) :=
  ⟨fun _ _ => average, fun _ _ _ => peak⟩

end
end Arche.Lessons.Astra.ClaimsDevAnaComplexOpenMappingPinsOnATable1.Average

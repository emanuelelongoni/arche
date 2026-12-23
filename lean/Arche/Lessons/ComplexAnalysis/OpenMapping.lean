import Mathlib

open Set Filter Metric Function Complex Real
open scoped Topology ComplexConjugate
noncomputable section
namespace Arche.Lessons.ComplexAnalysis.OpenMapping

variable {U : Set ℂ} {f : ℂ → ℂ} {a : ℂ}

private lemma separation (o : IsOpen U) (c : IsConnected U)
    (df : DifferentiableOn ℂ f U) (nc : ¬ ∃ b, EqOn f (fun _ => b) U) (ha : a ∈ U) :
    ∃ r > 0, closedBall a r ⊆ U ∧ ∃ m > 0, ∀ z ∈ sphere a r, m ≤ ‖f z - f a‖ := by
  have avoid : ∀ᶠ z in 𝓝[≠] a, f z ≠ f a := by
    by_contra freq
    exact nc ⟨f a, (df.analyticOnNhd o).eqOn_of_preconnected_of_frequently_eq
      (g := fun _ => f a) (fun _ _ => analyticAt_const) c.isPreconnected ha freq⟩
  obtain ⟨r,hr,h⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem (o.mem_nhds ha) (eventually_nhdsWithin_iff.mp avoid))
  have sub : closedBall a r ⊆ U := fun _ hz => (h hz).1
  obtain ⟨x,hx,minimal⟩ := (isCompact_sphere a r).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr hr.le)
    ((df.continuousOn.mono (sphere_subset_closedBall.trans sub)).sub continuousOn_const
      |>.norm : ContinuousOn (fun z => ‖f z - f a‖) (sphere a r))
  have ne : x ≠ a := dist_pos.mp ((mem_sphere.mp hx).symm ▸ hr)
  exact ⟨r,hr,sub,_,norm_pos_iff.mpr (sub_ne_zero.mpr
    ((h (sphere_subset_closedBall hx)).2 ne)),fun _ hz => minimal hz⟩

private lemma nearby (df : DifferentiableOn ℂ f U) (ha : a ∈ U)
    {r m : ℝ} (hr : 0 < r) (sub : closedBall a r ⊆ U)
    (hm : 0 < m) (lower : ∀ z ∈ sphere a r, m ≤ ‖f z - f a‖) :
    ball (f a) (m/2) ⊆ f '' U := by
  intro w hw
  have small : ‖f a - w‖ < m/2 := by rw [← dist_eq_norm,dist_comm]; exact hw
  by_contra miss
  have ne (z) (hz : z ∈ U) : f z - w ≠ 0 :=
    sub_ne_zero.mpr fun e => miss ⟨z,hz,e⟩
  let H := fun z => (f z - w)⁻¹
  have dH : DifferentiableOn ℂ H U := (df.sub_const w).inv ne
  have bound (z) (hz : z ∈ sphere a r) : ‖H z‖ ≤ (m/2)⁻¹ := by
    simp only [H,norm_inv]
    rw [← one_div, ← one_div]
    apply one_div_le_one_div_of_le (half_pos hm)
    have t := norm_sub_le (f z - w) (f a - w)
    rw [sub_sub_sub_cancel_right] at t
    linarith [lower z hz]
  have mean : circleAverage H a r = H a := by
    apply DiffContOnCl.circleAverage
    rw [abs_of_pos hr]
    exact dH.diffContOnCl_ball sub
  have upper : ‖H a‖ ≤ (m/2)⁻¹ := by
    rw [← mean]
    refine norm_circleAverage_le_circleAverage_norm.trans
      (circleAverage_mono_on_of_le_circle
      (ContinuousOn.circleIntegrable hr.le
        (dH.continuousOn.norm.mono (sphere_subset_closedBall.trans sub))) ?_)
    rwa [abs_of_pos hr]
  have larger : (m/2)⁻¹ < ‖H a‖ := by
    simp only [H,norm_inv]
    rw [← one_div, ← one_div]
    exact one_div_lt_one_div_of_lt (norm_pos_iff.mpr (ne a ha)) small
  exact larger.not_ge upper

/-- ana.complex.open-mapping.proof. A missed value contradicts the reciprocal mean formula. -/
theorem openImage (o : IsOpen U) (c : IsConnected U)
    (df : DifferentiableOn ℂ f U) (nc : ¬ ∃ b, EqOn f (fun _ => b) U) :
    IsOpen (f '' U) ∧ ∀ a ∈ U, ∃ z ∈ U, ‖f a‖ < ‖f z‖ := by
  have op : IsOpen (f '' U) := by
    apply Metric.isOpen_iff.mpr
    rintro _ ⟨a,ha,rfl⟩
    obtain ⟨r,hr,sub,m,hm,lower⟩ := separation o c df nc ha
    exact ⟨_,half_pos hm,nearby df ha hr sub hm lower⟩
  refine ⟨op,fun a ha => ?_⟩
  by_contra! largest
  have sub : f '' U ⊆ closedBall 0 ‖f a‖ := by
    rintro _ ⟨x,hx,rfl⟩
    simpa using largest x hx
  have h := interior_maximal sub op (mem_image_of_mem f ha)
  simp [interior_closedBall'] at h


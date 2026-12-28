import Mathlib

namespace Arche.Lessons.Astra.GeoManifoldsPSurfacesOnTrust1.Bend

open Set Filter Metric
open scoped ContDiff RealInnerProductSpace NNReal Topology

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma lower [FiniteDimensional ℝ E] (A : E →L[ℝ] E) (hi : Function.Injective A) :
    ∃ c : ℝ, 0 < c ∧ ∀ u, 2*c*‖u‖ ≤ ‖A u‖ := by
  let e := (LinearEquiv.ofInjectiveEndo A.toLinearMap hi).toContinuousLinearEquiv
  let B := e.symm.toContinuousLinearMap
  refine ⟨1/(2*(‖B‖+1)), by positivity, fun u => ?_⟩
  have he : B (A u) = u := e.symm_apply_apply u
  have h := B.le_opNorm (A u)
  rw [he] at h
  field_simp
  nlinarith [norm_nonneg (A u)]

private lemma support {f : E → E} {s : Set E} (hs : Convex ℝ s)
    {c : ℝ} (hc : 0 < c) {L : ℝ≥0} (hl : LipschitzOnWith L (fderiv ℝ f) s)
    (hd : ∀ z ∈ s, DifferentiableAt ℝ f z) (x : E)
    (hb : ∀ z ∈ s, 2*‖f z - f x‖*(L:ℝ) ≤ c^2)
    (ha : ∀ u, 2*c*‖u‖ ≤ ‖fderiv ℝ f x u‖)
    (hclose : ∀ z ∈ s, ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ c)
    (z : E) (hz : z ∈ s) (y : E) (hy : y ∈ s) :
    ‖f z - f x‖^2 + 2*⟪f z - f x, fderiv ℝ f z (y - z)⟫ ≤ ‖f y - f x‖^2 := by
  have far : c * ‖y-z‖ ≤ ‖f y - f z‖ := by
    have h := hs.norm_image_sub_le_of_norm_fderiv_le' hd hclose hz hy
    linarith [ha (y-z), norm_sub_norm_le (fderiv ℝ f x (y-z)) (f y - f z),
      norm_sub_rev (f y - f z) (fderiv ℝ f x (y-z))]
  have rem : ‖f y - f z - fderiv ℝ f z (y-z)‖ ≤ L * ‖y-z‖ * ‖y-z‖ := by
    have sub := hs.segment_subset hz hy
    apply (convex_segment z y).norm_image_sub_le_of_norm_fderiv_le'
      (fun w hw => hd w (sub hw)) _ (left_mem_segment ℝ z y) (right_mem_segment ℝ z y)
    intro w hw
    have h := hl.dist_le_mul w (sub hw) z hz
    rw [dist_eq_norm, dist_eq_norm] at h
    exact h.trans (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hw) L.coe_nonneg)
  have est : 2 * |⟪f z - f x, f y - f z - fderiv ℝ f z (y-z)⟫| ≤ ‖f y - f z‖^2 := by
    calc
      _ ≤ 2 * (‖f z - f x‖ * ‖f y - f z - fderiv ℝ f z (y-z)‖) := by
        gcongr; exact abs_real_inner_le_norm _ _
      _ ≤ 2 * (‖f z - f x‖ * (L * ‖y-z‖ * ‖y-z‖)) := by gcongr
      _ = 2 * ‖f z - f x‖ * (L:ℝ) * ‖y-z‖^2 := by ring
      _ ≤ c^2 * ‖y-z‖^2 := mul_le_mul_of_nonneg_right (hb z hz) (sq_nonneg _)
      _ = (c * ‖y-z‖)^2 := (mul_pow _ _ _).symm
      _ ≤ _ := by gcongr
  rw [inner_sub_right] at est
  have h := norm_add_sq_real (f z - f x) (f y - f z)
  rw [show f z - f x + (f y - f z) = f y - f x by abel] at h
  linarith [neg_le_abs (⟪f z - f x, f y - f z⟫ - ⟪f z - f x, fderiv ℝ f z (y-z)⟫)]

theorem convex [FiniteDimensional ℝ E] (f : E → E) (x : E)
    (hf : ContDiffAt ℝ ∞ f x) (hi : Function.Injective (fderiv ℝ f x)) :
    ∃ r : ℝ, 0 < r ∧ ConvexOn ℝ (Metric.ball x r) (fun y => ‖f y - f x‖^2) := by
  obtain ⟨c,hc,ha⟩ := lower _ hi
  have h1 : ContDiffAt ℝ 1 f x := hf.of_le (by simp)
  have h2 : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right (by simp)
  obtain ⟨L,t,ht,hl⟩ := h2.exists_lipschitzOnWith
  have hb : ∀ᶠ z in 𝓝 x, 2*‖f z - f x‖*(L:ℝ) < c^2 :=
    (show ContinuousAt (fun z => 2*‖f z - f x‖*(L:ℝ)) x by
      have := hf.continuousAt
      fun_prop).eventually (gt_mem_nhds (by simp; positivity))
  have he := h2.continuousAt.eventually (ball_mem_nhds _ hc)
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem ht (inter_mem hb (inter_mem he (h1.eventually (by simp)))))
  have hs := convex_ball x r
  have sup := support hs hc (hl.mono (fun _ hz => (sub hz).1))
    (fun _ hz => (sub hz).2.2.2.differentiableAt one_ne_zero) x
    (fun _ hz => (sub hz).2.1.le) ha
    (fun _ hz => by rw [← dist_eq_norm]; exact (mem_ball.mp (sub hz).2.2.1).le)
  refine ⟨r,hr,hs,?_⟩
  intro y hy w hw a b ha' hb' hab
  let z := a • y + b • w
  have hz : z ∈ ball x r := hs hy hw ha' hb' hab
  have ez : a • (y - z) + b • (w - z) = 0 := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
    exact sub_self z
  have eq := congrArg (fun u => ⟪f z - f x, fderiv ℝ f z u⟫) ez
  simp only [map_add, map_smul, map_zero, inner_zero_right, inner_add_right,
    real_inner_smul_right] at eq
  change ‖f z - f x‖^2 ≤ a * ‖f y - f x‖^2 + b * ‖f w - f x‖^2
  linear_combination a * (sup z hz y hy) + b * (sup z hz w hw) -
    ‖f z - f x‖^2 * hab - 2 * eq

end Arche.Lessons.Astra.GeoManifoldsPSurfacesOnTrust1.Bend

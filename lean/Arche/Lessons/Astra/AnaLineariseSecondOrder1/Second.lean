import Mathlib

open Filter Topology Metric
namespace Arche.Lessons.Astra.AnaLineariseSecondOrder1.Second

theorem certificate {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {U : Set V} {f : V → W} {a : V}
    (o : IsOpen U) (ha : a ∈ U) (d : ∀ x ∈ U, DifferentiableAt ℝ f x)
    (dd : DifferentiableAt ℝ (fderiv ℝ f) a) :
    Tendsto (fun h : V => ‖f (a+h) - f a - fderiv ℝ f a h -
      (1/2 : ℝ) • fderiv ℝ (fderiv ℝ f) a h h‖ / ‖h‖^2) (𝓝[≠] 0) (𝓝 0) := by
  let A := fderiv ℝ f
  let B := fderiv ℝ A a
  let r := fun h => f (a+h) - f a - A a h - (1/2 : ℝ) • B h h
  let D := fun h => A (a+h) - A a - B h
  have df : ∀ᶠ x in 𝓝 a, HasFDerivAt f (A x) x := by
    filter_upwards [o.mem_nhds ha] with x hx using (d x hx).hasFDerivAt
  have symm (u v : V) : B u v = B v u :=
    second_derivative_symmetric_of_eventually_of_real df dd.hasFDerivAt u v
  have dr (h : V) (hh : a+h ∈ U) : HasFDerivAt r (D h) h := by
    have i := hasFDerivAt_id (𝕜 := ℝ) h
    have q : HasFDerivAt (fun z => (1/2 : ℝ) • B z z) (B h) h := by
      convert (B.hasFDerivAt.clm_apply i).const_smul (1/2 : ℝ) using 1
      · rfl
      apply ContinuousLinearMap.ext
      intro v
      simp [symm v h]
      module
    have shift : HasFDerivAt (fun k => f (a+k)) (A (a+h)) h :=
      (d _ hh).hasFDerivAt.comp h (i.const_add a)
    exact (((shift.sub_const (f a)).sub (A a).hasFDerivAt).sub q)
  have u : ∀ᶠ h in 𝓝 (0 : V), a+h ∈ U :=
    (show Tendsto (fun h => a+h) (𝓝 (0:V)) (𝓝 a) by
      simpa using (tendsto_const_nhds (x := a)).add (tendsto_id (x := 𝓝 (0:V)))).eventually
        (o.mem_nhds ha)
  have small (ε : ℝ) (hp : 0 < ε) : ∀ᶠ h in 𝓝 (0:V), ‖D h‖ ≤ ε * ‖h‖ :=
    (hasFDerivAt_iff_isLittleO_nhds_zero.mp dd.hasFDerivAt).def hp
  have estimate (ε : ℝ) (hp : 0 < ε) : ∀ᶠ h in 𝓝 (0:V), ‖r h‖ ≤ ε * ‖h‖^2 := by
    obtain ⟨δ,hδ,sub⟩ := Metric.mem_nhds_iff.mp (u.and (small ε hp))
    filter_upwards [ball_mem_nhds (0:V) hδ] with h hh
    have mem (x : V) (hx : x ∈ closedBall (0:V) ‖h‖) : x ∈ ball (0:V) δ := by
      rw [mem_ball,dist_zero_right] at hh
      exact (mem_closedBall.mp hx).trans_lt hh
    have bound := (convex_closedBall (0:V) ‖h‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := r) (f' := D) (C := ε * ‖h‖)
      (fun x hx => (dr x (sub (mem x hx)).1).hasFDerivWithinAt)
      (fun x hx => (sub (mem x hx)).2.trans (mul_le_mul_of_nonneg_left
        (by simpa [mem_closedBall] using hx) hp.le))
      (mem_closedBall_self (norm_nonneg h)) (show h ∈ closedBall (0:V) ‖h‖ by simp)
    simpa [show r 0 = 0 by simp [r],pow_two,mul_assoc] using bound
  rw [Metric.tendsto_nhds]
  intro ε hp
  filter_upwards [(estimate _ (half_pos hp)).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with h hh hn
  change dist (‖r h‖ / ‖h‖^2) 0 < ε
  have hn' : h ≠ 0 := hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  exact ((div_le_iff₀ (by positivity)).mpr hh).trans_lt (half_lt_self hp)

end Arche.Lessons.Astra.AnaLineariseSecondOrder1.Second

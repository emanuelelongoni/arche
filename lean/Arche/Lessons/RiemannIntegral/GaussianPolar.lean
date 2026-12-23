import Mathlib

open MeasureTheory Set Real Filter Topology intervalIntegral
noncomputable section
namespace Arche.Lessons.RiemannIntegral.GaussianPolar

private def bell (x : ℝ) := exp (-(x^2))
private lemma cont : Continuous bell := by unfold bell; fun_prop

private def disc (s : ℝ) := {p : ℝ × ℝ | p.1^2+p.2^2 ≤ s^2}
private def plane (p : ℝ × ℝ) := bell p.1 * bell p.2
private def area (s : ℝ) := ∫ p in disc s, plane p
private def box (s : ℝ) := Icc (-s) s ×ˢ Icc (-s) s
private def J (s : ℝ) := ∫ x in -s..s, bell x


private def H (x : ℝ) := ∫ t in (0:ℝ)..x, bell t

private lemma evenArea (x : ℝ) : (∫ t in -x..x, bell t) = 2 * H x := by
  have e := integral_comp_neg (a := 0) (b := x) bell
  simp [bell] at e
  rw [← integral_add_adjacent_intervals (cont.intervalIntegrable (-x) 0)
    (cont.intervalIntegrable 0 x)]
  unfold H bell
  rw [← e, two_mul]

-- Preliminary estimates for nonnegative radii.
private lemma increasing : MonotoneOn J (Ici 0) := by
  intro r hr s _ hrs
  exact integral_mono_interval (neg_le_neg hrs) (neg_le_self hr) hrs
    (Eventually.of_forall fun _ => (exp_pos _).le) (cont.intervalIntegrable _ _)

private lemma bounded {r : ℝ} (hr : 0 ≤ r) : J r ≤ exp 1 := by
  have cmp (x : ℝ) : bell x ≤ exp (1 - 2*|x|) := by
    apply exp_le_exp.mpr
    nlinarith [sq_nonneg (|x|-1), sq_abs x]
  have h : H r ≤ ∫ x in (0:ℝ)..r, exp 1 * exp (-2*x) := by
    apply integral_mono_on hr (cont.intervalIntegrable _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    intro x hx
    simpa [← exp_add, abs_of_nonneg hx.1, sub_eq_add_neg] using cmp x
  rw [intervalIntegral.integral_const_mul, integral_comp_mul_left exp
    (by norm_num : (-2:ℝ) ≠ 0), integral_exp, mul_zero, exp_zero, smul_eq_mul] at h
  unfold J
  rw [evenArea]
  norm_num at h
  nlinarith [mul_pos (exp_pos 1) (exp_pos (-(2*r)))]

private lemma inside {s : ℝ} (hs : 0 ≤ s) : disc s ⊆ box s := by
  intro p h
  change p.1^2+p.2^2 ≤ s^2 at h
  exact ⟨⟨by nlinarith [sq_nonneg p.2], by nlinarith [sq_nonneg p.2]⟩,
    ⟨by nlinarith [sq_nonneg p.1], by nlinarith [sq_nonneg p.1]⟩⟩

private lemma sandwich {s : ℝ} (hs : 0 ≤ s) :
    area s ≤ J s ^ 2 ∧ J s ^ 2 ≤ area (s*√2) := by
  have outer : box s ⊆ disc (s*√2) := by
    rintro ⟨x,y⟩ ⟨⟨hx,hx'⟩,⟨hy,hy'⟩⟩
    change x^2+y^2 ≤ (s*√2)^2
    change -s ≤ x at hx
    change x ≤ s at hx'
    change -s ≤ y at hy
    change y ≤ s at hy'
    rw [mul_pow, sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hx') (show 0 ≤ s+x by linarith),
      mul_nonneg (sub_nonneg.mpr hy') (show 0 ≤ s+y by linarith)]
  have bi (r : ℝ) : IntegrableOn plane (box r) := by
    have cp : Continuous plane := by unfold plane bell; fun_prop
    exact cp.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have eq : (∫ p in box s, plane p) = J s ^ 2 := by
    unfold box plane J
    rw [integral_of_le (neg_le_self hs), ← integral_Icc_eq_integral_Ioc, sq]
    exact setIntegral_prod_mul (μ := volume) (ν := volume) bell bell _ _
  rw [← eq]
  have pos (p : ℝ × ℝ) : 0 ≤ plane p := by unfold plane bell; positivity
  exact ⟨setIntegral_mono_set (bi s) (Eventually.of_forall pos) (Eventually.of_forall (inside hs)),
    setIntegral_mono_set ((bi _).mono_set (inside (show 0 ≤ s*√2 by positivity)))
      (Eventually.of_forall pos) (Eventually.of_forall outer)⟩

private lemma radial {s : ℝ} (hs : 0 ≤ s) :
    (∫ r in Ioc 0 s, r * bell r) = (1-bell s)/2 := by
  rw [← integral_of_le hs]
  have sub := integral_comp_mul_deriv (a := 0) (b := s) (f := fun r : ℝ => r^2)
    (f' := fun r => 2*r) (g := fun t => exp (-t))
    (fun r _ => by simpa using! (hasDerivAt_id' r).pow 2)
    (by fun_prop) (by fun_prop)
  have e := integral_comp_neg (a := 0) (b := s^2) exp
  rw [integral_exp] at e
  simp only [neg_zero,exp_zero] at e
  simp only [Function.comp_apply, zero_pow (by decide : 2 ≠ 0), e] at sub
  simp_rw [show ∀ r : ℝ, exp (-(r^2)) * (2*r) = 2*(r*bell r) by
    intro r; unfold bell; ring, intervalIntegral.integral_const_mul] at sub
  unfold bell at *
  linarith

private lemma evaluate {s : ℝ} (hs : 0 ≤ s) : area s = π*(1-bell s) := by
  have md : MeasurableSet (disc s) :=
    (isClosed_le (by fun_prop : Continuous (fun p : ℝ × ℝ => p.1^2+p.2^2))
      continuous_const).measurableSet
  unfold area
  rw [← MeasureTheory.integral_indicator md, ← integral_comp_polarCoord_symm, polarCoord_target]
  let f := (Iic s).indicator (fun r => r * bell r)
  have eq : (∫ p in Ioi (0:ℝ) ×ˢ Ioo (-π) π,
      p.1 • (disc s).indicator plane (polarCoord.symm p)) =
      ∫ p in Ioi (0:ℝ) ×ˢ Ioo (-π) π, f p.1 * (1:ℝ) := by
    apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
    intro p hp
    have hr : 0 < p.1 := hp.1
    have trig : (p.1*cos p.2)^2+(p.1*sin p.2)^2 = p.1^2 := by
      linear_combination p.1^2 * sin_sq_add_cos_sq p.2
    have mem : polarCoord.symm p ∈ disc s ↔ p.1 ∈ Iic s := by
      rw [polarCoord_symm_apply]
      change (p.1*cos p.2)^2+(p.1*sin p.2)^2 ≤ s^2 ↔ p.1 ≤ s
      rw [trig, sq_le_sq₀ hr.le hs]
    simp only [f, indicator, mem, smul_eq_mul, mul_one]
    split
    · simp only [plane,bell,polarCoord_symm_apply, ← exp_add, ← neg_add, trig]
    · simp
  rw [eq, show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    setIntegral_prod_mul f (fun _ : ℝ => (1:ℝ))]
  unfold f
  rw [setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic, radial hs]
  simp [Real.volume_real_Ioo, max_eq_left (show 0 ≤ π + π by linarith [pi_pos])]
  ring

/-- ana.integral.gaussian.proof-by-polar-coordinates -/
theorem gaussian : Tendsto (fun x : ℝ => ∫ t in -x..x, exp (-(t^2))) atTop (𝓝 (√π)) := by
  have decay : Tendsto bell atTop (𝓝 0) := tendsto_exp_atBot.comp (tendsto_neg_atBot_iff.mpr (tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0)))
  have lim : Tendsto area atTop (𝓝 π) := by
    have l := (tendsto_const_nhds (x := 1) |>.sub decay).const_mul π
    rw [sub_zero,mul_one] at l
    exact l.congr' ((eventually_ge_atTop (0:ℝ)).mono fun _ h => (evaluate h).symm)
  have sqLim : Tendsto (fun r => J r ^ 2) atTop (𝓝 π) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lim
      (lim.comp (tendsto_id.atTop_mul_const (by positivity : 0 < √2))) ?_ ?_
    · exact (eventually_ge_atTop (0:ℝ)).mono fun _ h => (sandwich h).1
    · exact (eventually_ge_atTop (0:ℝ)).mono fun _ h => (sandwich h).2
  apply sqLim.sqrt.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
  exact sqrt_sq (show 0 ≤ J x from intervalIntegral.integral_nonneg (neg_le_self hx)
    (fun t _ => (exp_pos _).le))

end Arche.Lessons.RiemannIntegral.GaussianPolar

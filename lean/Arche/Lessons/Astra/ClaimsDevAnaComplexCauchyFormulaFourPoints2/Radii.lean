import Mathlib
open Metric Set Filter Complex
open scoped ENNReal NNReal Topology
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaComplexCauchyFormulaFourPoints2.Radii

def Radius (f : ℂ → ℂ) (a : ℂ) (r : ℝ≥0∞) :=
  ∃ p : FormalMultilinearSeries ℂ ℂ ℂ, HasFPowerSeriesAt f p a ∧ p.radius = r

lemma pole {a b : ℂ} {r : ℝ≥0} (hr : 0 < r) (hb : dist b a = r)
    {g h : ℂ → ℂ} (dg : Differentiable ℂ g) (dh : Differentiable ℂ h)
    (nz : ∀ z ∈ ball a (r:ℝ), h z ≠ 0) (zero : h b = 0) (num : g b ≠ 0) :
    Radius (fun z => g z / h z) a r := by
  let f := fun z => g z / h z
  have pos : 0 < (r:ℝ) := hr
  have df : DifferentiableOn ℂ f (ball a (r:ℝ)) := dg.differentiableOn.div dh.differentiableOn nz
  obtain ⟨p,hp⟩ := df.analyticAt (ball_mem_nhds _ pos)
  have extend (s : ℝ≥0) (hs : 0 < s) (lt : s < r) : HasFPowerSeriesOnBall f p a s := by
    have H := (df.mono (closedBall_subset_ball (show (s:ℝ) < r from lt))).hasFPowerSeriesOnBall hs
    rwa [hp.eq_formalMultilinearSeries H.hasFPowerSeriesAt]
  refine ⟨p,hp,le_antisymm ?_ ?_⟩
  · by_contra! hrad
    have eq : EqOn (fun z => p.sum (z-a) * h z) g (ball a (r:ℝ)) := by
      intro z hz
      obtain ⟨s,hs,lt⟩ := exists_between (show dist z a < (r:ℝ) from hz)
      have sp : 0 < s := dist_nonneg.trans_lt hs
      have e := (extend (⟨s,sp.le⟩ : ℝ≥0) sp lt).sum (y := z-a) (by
        erw [eball_coe,mem_ball,dist_zero_right,← dist_eq_norm]; exact hs)
      rw [add_sub_cancel] at e
      change p.sum (z-a) * h z = g z
      rw [← e]
      exact div_mul_cancel₀ _ (nz z hz)
    have cp : ContinuousOn (fun z => p.sum (z-a)) (closedBall a (r:ℝ)) := by
      refine (p.hasFPowerSeriesOnBall hp.radius_pos).continuousOn.comp
        (continuous_id.sub continuous_const).continuousOn ?_
      intro z hz
      rw [mem_eball,edist_dist,dist_zero_right]
      change ENNReal.ofReal ‖z-a‖ < _
      rw [← dist_eq_norm]
      exact lt_of_le_of_lt (by simpa using ENNReal.ofReal_le_ofReal (mem_closedBall.mp hz)) hrad
    have e := eq.of_subset_closure (cp.mul dh.continuous.continuousOn) dg.continuous.continuousOn
      ball_subset_closedBall (by rw [closure_ball a pos.ne'])
      (mem_closedBall.mpr hb.le)
    exact num (by simpa [zero] using e.symm)
  · by_contra! h
    obtain ⟨s,hs,lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h
    have sp : 0 < s := ENNReal.coe_pos.mp (hp.radius_pos.trans hs)
    exact hs.not_ge (extend s sp (ENNReal.coe_lt_coe.mp lt)).r_le

lemma quad {a : ℂ} {r : ℝ≥0} (hr : 0 < r) (up : dist (3*I) a = r)
    (down : dist (-(3*I)) a = r) : Radius (fun z => 1/(z^2+9)) a r := by
  have fac (z : ℂ) : z^2+9 = (z - 3*I)*(z - -(3*I)) := by
    linear_combination 9 * Complex.I_sq
  refine pole (g := fun _ => 1) (h := fun z => z^2+9) hr up (by fun_prop) (by fun_prop)
    (fun z hz => ?_) (by simp [fac]) one_ne_zero
  rw [fac]
  exact mul_ne_zero (sub_ne_zero.mpr (fun e => (mem_ball.mp hz).ne (e ▸ up)))
    (sub_ne_zero.mpr (fun e => (mem_ball.mp hz).ne (e ▸ down)))

theorem how_far_does_it_converge :
    Radius (fun z => 1/(z^2+9)) 0 3 ∧ Radius (fun z => 1/(z^2+9)) 4 5 ∧
    Radius (fun z => Complex.exp z/(z-2)) (-1) 3 := by
  have d : dist (2:ℂ) (-1) = ((3:ℝ≥0):ℝ) := by
    rw [dist_eq_norm,Complex.norm_def,Complex.normSq_apply]
    norm_num
  refine ⟨quad (r := 3) (by norm_num) ?_ ?_,quad (r := 5) (by norm_num) ?_ ?_,
    pole (g := Complex.exp) (h := fun z => z - 2) (r := 3) (by norm_num) d
      (by fun_prop) (by fun_prop) (fun z hz => sub_ne_zero.mpr (fun e =>
        (mem_ball.mp hz).ne (e ▸ d))) (by simp) (exp_ne_zero _)⟩
  all_goals rw [dist_eq_norm,Complex.norm_def,Complex.normSq_apply]; norm_num

end Arche.Lessons.Astra.ClaimsDevAnaComplexCauchyFormulaFourPoints2.Radii

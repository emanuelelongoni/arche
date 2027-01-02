import Arche.Lessons.InequalitiesTwo.WirtingerCalculus

open Filter Topology Set
namespace Arche.Lessons.Astra.ClaimsDevAnaFourierIsoperimetricAlwaysImprove1.String

open Real MeasureTheory Arche.Lessons.InequalitiesTwo.WirtingerCalculus

theorem certificate (f v : ℝ → ℝ) (hv : ContinuousOn v (Icc 0 1))
    (hf : ∀ x ∈ Icc (0:ℝ) 1, HasDerivWithinAt f (v x) (Icc 0 1) x)
    (h0 : f 0 = 0) (h1 : f 1 = 0) :
    π^2 * (∫ x in (0:ℝ)..1, f x ^ 2) ≤ (∫ x in (0:ℝ)..1, v x ^ 2) ∧
    ((∫ x in (0:ℝ)..1, v x ^ 2) = π^2 * (∫ x in (0:ℝ)..1, f x ^ 2) ↔
      ∃ c : ℝ, ∀ x ∈ Icc (0:ℝ) 1, f x = c * sin (π*x)) := by
  let V := fun t : ℝ => v (projIcc (0:ℝ) 1 zero_le_one t)
  have cv : Continuous V := hv.comp_continuous (continuous_subtypeVal.comp continuous_projIcc)
    (fun x => (projIcc (0:ℝ) 1 zero_le_one x).property)
  have ev (x) (hx : x ∈ Icc (0:ℝ) 1) : V x = v x := by simp [V, projIcc_of_mem _ hx]
  let F := fun t => ∫ x in (0:ℝ)..t, V x
  have df (x) : HasDerivAt F (V x) x := intervalIntegral.integral_hasDerivAt_right
    (cv.intervalIntegrable _ _) cv.stronglyMeasurable.stronglyMeasurableAtFilter cv.continuousAt
  have ef (x) (hx : x ∈ Icc (0:ℝ) 1) : F x = f x := by
    have sub : Icc 0 x ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_right hx.2
    have cf : ContinuousOn f (Icc 0 1) := fun y hy => (hf y hy).continuousWithinAt
    unfold F
    rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hx.1 (cf.mono sub)
      _ (cv.intervalIntegrable _ _), h0, sub_zero]
    intro y hy
    have hy' : y ∈ Ioo (0:ℝ) 1 := ⟨hy.1, hy.2.trans_le hx.2⟩
    rw [ev y (Ioo_subset_Icc_self hy')]
    exact ((hf y (Ioo_subset_Icc_self hy')).hasDerivAt
      (Icc_mem_nhds hy'.1 hy'.2)).hasDerivWithinAt
  let w := fun x : ℝ => F (2*x)
  let d := fun x : ℝ => 2 * V (2*x)
  have dw (x) : HasDerivAt w (d x) x := by
    simpa [w,d,Function.comp_def,mul_comm] using
      (df (2*x)).comp x ((hasDerivAt_id' x).const_mul 2)
  have cd : Continuous d := by unfold d; fun_prop
  have a : w 0 = 0 := by simp [w,F]
  have b : w (0+1/2) = 0 := by norm_num [w, ef 1 (by simp), h1]
  have cw : Continuous w := continuous_iff_continuousAt.mpr fun x => (dw x).continuousAt
  have scale (g G : ℝ → ℝ) (e : ∀ x ∈ Icc (0:ℝ) 1, G x = g x) :
      (∫ x in (0:ℝ)..0+1/2, G (2*x)^2) = 2⁻¹ * ∫ x in (0:ℝ)..1, g x^2 := by
    have he : (∫ x in (0:ℝ)..1, G x^2) = ∫ x in (0:ℝ)..1, g x^2 :=
      intervalIntegral.integral_congr (by
        rw [uIcc_of_le zero_le_one]
        intro x hx
        simp [e x hx])
    rw [← he]
    simpa [smul_eq_mul] using intervalIntegral.integral_comp_mul_left
      (a := 0) (b := 0+1/2) (fun x => G x ^ 2) (by norm_num : (2:ℝ) ≠ 0)
  have gap := square dw cd a b
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (u := fun x => d x^2) (by fun_prop) _ _)
      (Continuous.intervalIntegrable (u := fun x => (2*π)^2 * w x^2) (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, show w = fun x => F (2*x) from rfl, scale f F ef] at gap
  have ds : (∫ x in (0:ℝ)..0+1/2, d x^2) = 2^2 * (2⁻¹ * ∫ x in (0:ℝ)..1, v x ^ 2) := by
    simp only [d,mul_pow]
    rw [intervalIntegral.integral_const_mul,scale v V ev]
  rw [ds] at gap
  have nn := Q_nonneg (p := 0) (w := w) (w' := d)
  constructor
  · linarith
  constructor
  · intro eq
    obtain ⟨c,hc⟩ := halfSine dw cd a b (by linarith)
    refine ⟨c,fun x hx => ?_⟩
    have e := hc (x/2) ⟨by linarith [hx.1],by linarith [hx.2]⟩
    rwa [show w (x/2) = f x by unfold w; rw [show 2*(x/2) = x by ring, ef x hx], show 2*π*(x/2-0) = π*x by ring] at e
  · rintro ⟨c,hc⟩
    have e (x) (hx : x ∈ Icc (0:ℝ) (0+1/2)) :
        w x = c * sin (2*π*(x-0)) := by
      have hh : 2*x ∈ Icc (0:ℝ) 1 := ⟨by linarith [hx.1],by linarith [hx.2]⟩
      rw [show w x = f (2*x) from ef _ hh, hc _ hh, show π*(2*x) = 2*π*(x-0) by ring]
    have z : (∫ x in (0:ℝ)..0+1/2, Q 0 w d x) = 0 := by
      suffices h : (∫ x in (0:ℝ)..0+1/2, Q 0 w d x) = ∫ _ in (0:ℝ)..0+1/2, (0:ℝ) by
        simpa using h
      apply intervalIntegral.integral_congr_uIoo
      rw [uIoo_of_lt (by norm_num : (0:ℝ) < 0+1/2)]
      intro x hx
      have ed := (dw x).unique ((sine_deriv (p := 0) c x).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (Icc_mem_nhds hx.1 hx.2) (fun y hy => e y hy)))
      have sn := (sin_pos_on hx).ne'
      change Q 0 w d x = 0
      rw [Q, ed, e x (Ioo_subset_Icc_self hx), kap]
      field_simp
      ring
    linarith

end Arche.Lessons.Astra.ClaimsDevAnaFourierIsoperimetricAlwaysImprove1.String

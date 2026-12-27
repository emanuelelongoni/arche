import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaEndsGreenTwoPlaces1.Load
open Set MeasureTheory
noncomputable section

def G (x s : ℝ) := min x s * (1 - max x s)
def u (x : ℝ) := x * (1-x) / 2

def Solution (v : ℝ → ℝ) : Prop :=
  ContinuousOn v (Icc 0 1) ∧ v 0 = 0 ∧ v 1 = 0 ∧
  ∀ x ∈ Ioo (0:ℝ) 1, DifferentiableAt ℝ v x ∧ HasDerivAt (deriv v) (-1) x

lemma du (x : ℝ) : HasDerivAt u (1/2 - x) x := by
  unfold u
  convert! ((hasDerivAt_id' x).mul ((hasDerivAt_id' x).const_sub 1)).div_const 2 using 1
  ring

lemma solves : Solution u := by
  refine ⟨(show Continuous u by unfold u; fun_prop).continuousOn, by simp [u], by simp [u], ?_⟩
  intro x _
  refine ⟨(du x).differentiableAt, ?_⟩
  rw [show deriv u = fun t => 1/2 - t from funext fun t => (du t).deriv]
  exact (hasDerivAt_id' x).const_sub _

lemma unique (v : ℝ → ℝ) (hv : Solution v) : EqOn v u (Icc 0 1) := by
  obtain ⟨cv,v0,v1,dv⟩ := hv
  obtain ⟨cu,u0,u1,ddu⟩ := solves
  obtain ⟨c,hc⟩ := isOpen_Ioo.exists_eq_add_of_deriv_eq isPreconnected_Ioo
    (show DifferentiableOn ℝ (deriv v) (Ioo 0 1) from fun x hx =>
      (dv x hx).2.differentiableAt.differentiableWithinAt)
    (show DifferentiableOn ℝ (deriv u) (Ioo 0 1) from fun x hx =>
      (ddu x hx).2.differentiableAt.differentiableWithinAt)
    (fun x hx => (dv x hx).2.deriv.trans (ddu x hx).2.deriv.symm)
  have slope (b : ℝ) (hb : 0 < b) (hb1 : b ≤ 1) : c = (v b - u b) / b := by
    obtain ⟨z,_,he⟩ := exists_hasDerivAt_eq_slope (fun x => v x - u x) (fun _ => c) hb
      ((cv.sub cu).mono (Icc_subset_Icc le_rfl hb1)) (by
        intro x hx
        have h : x ∈ Ioo (0:ℝ) 1 := ⟨hx.1,hx.2.trans_le hb1⟩
        have d := (dv x h).1.hasDerivAt.sub (ddu x h).1.hasDerivAt
        rwa [show deriv v x = deriv u x + c from hc h, add_sub_cancel_left] at d)
    simpa [v0,u0] using he
  have cz : c = 0 := by simpa [v1,u1] using slope 1 zero_lt_one le_rfl
  intro x hx
  rcases hx.1.eq_or_lt with h|h
  · rw [← h,v0,u0]
  · exact sub_eq_zero.mp ((div_eq_zero_iff.mp ((slope x h hx.2).symm.trans cz)).resolve_right h.ne')

lemma area (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : (∫ s in (0:ℝ)..1, G x s) = u x := by
  have hc : Continuous (G x) := by unfold G; fun_prop
  have l : (∫ s in (0:ℝ)..x, G x s) = ∫ s in (0:ℝ)..x, s * (1-x) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hx.1]
    intro s hs
    simp [G,min_eq_right hs.2,max_eq_left hs.2]
  have r : (∫ s in x..(1:ℝ), G x s) = ∫ s in x..(1:ℝ), x * (1-s) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hx.2]
    intro s hs
    simp [G,min_eq_left hs.1,max_eq_right hs.1]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 x)
    (hc.intervalIntegrable x 1),l,r,intervalIntegral.integral_mul_const,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_sub
      (continuous_const.intervalIntegrable _ _) (continuous_id'.intervalIntegrable _ _),
    intervalIntegral.integral_const,integral_id,integral_id,smul_eq_mul,u]
  ring

theorem certificate :
    Solution u ∧ (∀ v, Solution v → EqOn v u (Icc 0 1)) ∧
    ∀ x ∈ Icc (0:ℝ) 1, (∫ s in (0:ℝ)..1, G x s) = u x :=
  ⟨solves,unique,area⟩

end
end Arche.Lessons.Astra.ClaimsDevAnaEndsGreenTwoPlaces1.Load

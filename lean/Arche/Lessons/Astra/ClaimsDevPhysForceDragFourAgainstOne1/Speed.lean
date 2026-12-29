import Mathlib


namespace Arche.Lessons.Astra.ClaimsDevPhysForceDragFourAgainstOne1.Speed

open Real
theorem certificate (W v : ℝ) (hv : 0 ≤ v) (hw : v < W) :
    let u := (∫ s in (0:ℝ)..v, W / (W^2-s^2))
    u = (1/2)*log ((W+v)/(W-v)) ∧
    v = W * ((exp (2*u)-1)/(exp (2*u)+1)) ∧ v = W * tanh u := by
  intro u
  have hp := hv.trans_lt hw
  have hl (x : ℝ) (hx : x ∈ Set.uIcc (0:ℝ) v) : 0 < W+x ∧ 0 < W-x := by
    rw [Set.uIcc_of_le hv] at hx
    exact ⟨add_pos_of_pos_of_nonneg hp hx.1, sub_pos.mpr (hx.2.trans_lt hw)⟩
  have eq : u = (1/2)*log ((W+v)/(W-v)) := by
    let F := fun s => (log (W+s) - log (W-s)) / 2
    have d (s : ℝ) (hs : s ∈ Set.uIcc (0:ℝ) v) :
        HasDerivAt F (W / (W^2-s^2)) s := by
      obtain ⟨ha,hb⟩ := hl s hs
      convert ((((hasDerivAt_id' s).const_add W).log ha.ne').sub
        (((hasDerivAt_id' s).const_sub W).log hb.ne')).div_const 2 using 1
      rw [sq_sub_sq]
      field_simp
      ring
    have hc : ContinuousOn (fun s => W / (W^2-s^2)) (Set.uIcc (0:ℝ) v) := by
      refine continuousOn_const.div (show ContinuousOn (fun s : ℝ => W^2-s^2) (Set.uIcc (0:ℝ) v) by fun_prop) ?_
      intro s hs
      change W^2-s^2 ≠ 0
      rw [sq_sub_sq]
      exact mul_ne_zero (hl s hs).1.ne' (hl s hs).2.ne'
    unfold u
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d (hc.intervalIntegrable),
      log_div (by positivity) (sub_pos.mpr hw).ne']
    simp [F]
    ring
  have e : exp (2*u) = (W+v)/(W-v) := by
    rw [eq,show 2*((1/2)*log ((W+v)/(W-v))) = log ((W+v)/(W-v)) by ring,
      exp_log (div_pos (by positivity) (sub_pos.mpr hw))]
  have r : v = W * ((exp (2*u)-1)/(exp (2*u)+1)) := by
    rw [e]
    have := sub_pos.mpr hw
    field_simp
    ring
  refine ⟨eq,r,r.trans ?_⟩
  rw [two_mul,exp_add,tanh_eq,exp_neg]
  field_simp

end Arche.Lessons.Astra.ClaimsDevPhysForceDragFourAgainstOne1.Speed

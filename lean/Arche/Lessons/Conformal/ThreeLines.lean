import Mathlib

open Complex Set Filter Topology
namespace Arche.Lessons.Conformal.ThreeLines

def S := {z : ℂ | 0 ≤ z.re ∧ z.re ≤ 1}
def U := {z : ℂ | 0 < z.re ∧ z.re < 1}

private theorem damp {f : ℂ → ℂ} {B : ℝ} (hb : ∀ z ∈ S, ‖f z‖ ≤ B)
    (hc : ContinuousOn f S) (hd : DifferentiableOn ℂ f U)
    (he : ∀ z : ℂ, z.re = 0 ∨ z.re = 1 → ‖f z‖ ≤ 1)
    (z : ℂ) (hz : z ∈ U) (t : ℝ) (ht : 0 < t) :
    ‖f z * exp (t * (z^2 - 1))‖ ≤ 1 := by
  let a := fun w : ℂ => exp (t * (w^2 - 1))
  have da : Differentiable ℂ a := by unfold a; fun_prop
  have est (w : ℂ) (hw : w ∈ S) : ‖a w‖ ≤ Real.exp (-(t * w.im^2)) := by
    unfold a
    rw [norm_exp, Real.exp_le_exp]
    simp only [pow_two, mul_re, ofReal_re, ofReal_im, sub_re, one_re]
    nlinarith [mul_nonneg ht.le (sub_nonneg.mpr ((mul_le_of_le_one_left hw.1 hw.2).trans hw.2))]
  obtain ⟨R,hR⟩ := exists_gt (max |z.im| (max 1 (B/t)))
  have hzR : |z.im| < R := (le_max_left _ _).trans_lt hR
  let V := {w : ℂ | w ∈ U ∧ |w.im| < R}
  have vo : IsOpen V :=
    ((isOpen_lt (continuous_const (y := (0 : ℝ))) continuous_re).inter
      (isOpen_lt continuous_re (continuous_const (y := (1 : ℝ))))).inter
        (isOpen_lt continuous_im.abs (continuous_const (y := R)))
  have vs : closure V ⊆ S := closure_minimal
    (fun _ hw => ⟨hw.1.1.le, hw.1.2.le⟩)
    ((isClosed_le continuous_const continuous_re).inter
      (isClosed_le continuous_re continuous_const))
  have vb : Bornology.IsBounded V := by
    apply (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1+R)).subset
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_le_abs_re_add_abs_im w).trans
      (add_le_add (by rw [abs_of_pos hw.1.1]; exact hw.1.2.le) hw.2.le)
  have dg : DiffContOnCl ℂ (fun w => f w * a w) V :=
    ⟨(hd.mono (show V ⊆ U from fun _ hw => hw.1)).mul da.differentiableOn,
      (hc.mono vs).mul da.continuous.continuousOn⟩
  apply norm_le_of_forall_mem_frontier_norm_le vb dg _
    (subset_closure (show z ∈ V from ⟨hz, hzR⟩))
  intro w hw
  have sw := vs hw.1
  rw [norm_mul]
  apply le_trans (mul_le_mul_of_nonneg_left (est w sw) (norm_nonneg _))
  by_cases edge : w.re = 0 ∨ w.re = 1
  · have h := mul_le_of_le_one_left (Real.exp_pos (-(t * w.im^2))).le (he w edge)
    exact h.trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  have uw : w ∈ U := ⟨sw.1.lt_of_ne (Ne.symm (not_or.mp edge).1),
    sw.2.lt_of_ne (not_or.mp edge).2⟩
  have far : R ≤ |w.im| := le_of_not_gt fun h =>
    hw.2 (vo.interior_eq.symm ▸ (show w ∈ V from ⟨uw,h⟩) : w ∈ interior V)
  have hh := (le_max_right _ _).trans (hR.le.trans far)
  have h1 := (le_max_left _ _).trans hh
  have h2 := (div_le_iff₀ ht).mp ((le_max_right _ _).trans hh)
  have h3 : |w.im| ≤ w.im^2 := by nlinarith [sq_abs w.im]
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), one_mul]
  exact (hb w sw).trans (h2.trans ((by nlinarith : |w.im| * t ≤ t * w.im^2).trans
    (by linarith [Real.add_one_le_exp (t*w.im^2)])))

private theorem unitBound {f : ℂ → ℂ} {B : ℝ} (hb : ∀ z ∈ S, ‖f z‖ ≤ B)
    (hc : ContinuousOn f S) (hd : DifferentiableOn ℂ f U)
    (he : ∀ z : ℂ, z.re = 0 ∨ z.re = 1 → ‖f z‖ ≤ 1)
    (z : ℂ) (hz : z ∈ S) : ‖f z‖ ≤ 1 := by
  by_cases edge : z.re = 0 ∨ z.re = 1
  · exact he z edge
  have hu : z ∈ U := ⟨hz.1.lt_of_ne (Ne.symm (not_or.mp edge).1),
    hz.2.lt_of_ne (not_or.mp edge).2⟩
  have c : Continuous (fun t : ℝ => ‖f z * exp (t * (z^2 - 1))‖) := by fun_prop
  simpa using le_of_tendsto (c.continuousWithinAt (x := 0) (s := Ioi 0))
    (eventually_mem_nhdsWithin.mono (fun t ht => damp hb hc hd he z hu t ht))

/-- ana.conformal.three-lines.proof. Normalize by the exponential of
the affine interpolation of the negative logarithms. -/
theorem threeLines {f : ℂ → ℂ} {B L H : ℝ} (hb : ∀ z ∈ S, ‖f z‖ ≤ B)
    (hc : ContinuousOn f S) (hd : DifferentiableOn ℂ f U)
    (hl : 0 < L) (hh : 0 < H)
    (h0 : ∀ z : ℂ, z.re = 0 → ‖f z‖ ≤ L)
    (h1 : ∀ z : ℂ, z.re = 1 → ‖f z‖ ≤ H)
    (z : ℂ) (hz : z ∈ S) : ‖f z‖ ≤ L ^ (1-z.re) * H ^ z.re := by
  let a := fun w : ℂ => exp ((w-1) * Real.log L - w * Real.log H)
  have da : Differentiable ℂ a := by unfold a; fun_prop
  have ha (w : ℂ) : ‖a w‖ =
      Real.exp ((w.re-1)*Real.log L - w.re*Real.log H) := by
    simp [a, norm_exp, mul_re]
  have bounded (w : ℂ) (hw : w ∈ S) :
      ‖f w * a w‖ ≤ B * Real.exp (|Real.log L| + |Real.log H|) := by
    rw [norm_mul, ha]
    refine mul_le_mul (hb w hw) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
      ((norm_nonneg _).trans (hb w hw))
    rw [sub_eq_add_neg]
    apply add_le_add
    · apply (le_abs_self _).trans
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr (by constructor <;> linarith [hw.1,hw.2]))
    · apply (neg_le_abs _).trans
      rw [abs_mul, abs_of_nonneg hw.1]
      exact mul_le_of_le_one_left (abs_nonneg _) hw.2
  have edge (w : ℂ) (hw : w.re = 0 ∨ w.re = 1) : ‖f w * a w‖ ≤ 1 := by
    rw [norm_mul, ha]
    rcases hw with e|e
    · simpa [e, Real.exp_neg, Real.exp_log hl, ← div_eq_mul_inv, div_le_one hl] using
        (show ‖f w‖ / L ≤ 1 from (div_le_one hl).mpr (h0 w e))
    · simpa [e, Real.exp_neg, Real.exp_log hh, ← div_eq_mul_inv, div_le_one hh] using
        (show ‖f w‖ / H ≤ 1 from (div_le_one hh).mpr (h1 w e))
  have h := unitBound bounded (hc.mul da.continuous.continuousOn)
    (hd.mul da.differentiableOn) edge z hz
  rw [norm_mul, ha, show (z.re-1)*Real.log L - z.re*Real.log H =
    -(Real.log L * (1-z.re) + Real.log H * z.re) by ring, Real.exp_neg,
    ← div_eq_mul_inv, div_le_one (Real.exp_pos _), Real.exp_add] at h
  rwa [Real.rpow_def_of_pos hl, Real.rpow_def_of_pos hh]

end Arche.Lessons.Conformal.ThreeLines

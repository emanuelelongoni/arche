import Arche.Lessons.Astra.GeoEight1.Limit

set_option autoImplicit false
open Complex Filter Topology ModularForm Function.Periodic
open scoped Real
noncomputable section

namespace Arche.Lessons.Astra.GeoEight1.Plus
open Level Eisen Identities
open Paths hiding U

/- Divide the simple zeros at the cusp out of A and Δ. -/
private def a (w : ℂ) := 720 * deriv (S 3) w
private def b (w : ℂ) := 1 + 240 * S 3 w
private def d (w : ℂ) := ∏' n : ℕ, (1 - w^(n+1))^24
private def F (w : ℂ) := a w ^ 2 / d w
private def L (w : ℂ) := 12 / (π : ℂ) * (a w * b w / d w)
private def K (w : ℂ) := -(36 / (π : ℂ)^2) * (b w^2 / d w)

private lemma delta_q (z : ℂ) (hz : z ∈ H) : delta z = q z * d (q z) := by
  rw [delta, UpperHalfPlane.ofComplex_apply_of_im_pos (show 0 < z.im from hz), discriminant_eq_q_prod]
  simp [eta_q, d, q, qParam]

private lemma nonzero (w : ℂ) (hw : ‖w‖ < 1) : d w ≠ 0 := by
  by_cases he : w = 0
  · simp [he,d]
  let z := invQParam 1 w
  have hz : z ∈ H := im_invQParam_pos_of_norm_lt_one one_pos hw he
  have hq : q z = w := by
    simpa [qParam, q, z] using qParam_right_inv (show (1 : ℝ) ≠ 0 by norm_num) he
  have hd : delta z ≠ 0 := discriminant_ne_zero _
  rw [delta_q z hz, hq] at hd
  exact right_ne_zero_of_mul hd

private lemma an (w : ℂ) (hw : ‖w‖ < 1) :
    AnalyticAt ℂ F w ∧ AnalyticAt ℂ L w ∧ AnalyticAt ℂ K w := by
  have hm : Metric.ball (0 : ℂ) 1 ∈ 𝓝 w := Metric.isOpen_ball.mem_nhds (by simpa)
  have hs : DifferentiableOn ℂ (S 3) (Metric.ball 0 1) :=
    fun z hz => (dS (by simpa using hz)).differentiableAt.differentiableWithinAt
  have ha : AnalyticAt ℂ a w := analyticAt_const.mul (hs.analyticAt hm).deriv
  have hb : AnalyticAt ℂ b w := analyticAt_const.add (analyticAt_const.mul (hs.analyticAt hm))
  have hd : AnalyticAt ℂ d w := (differentiableOn_tprod_one_sub_pow_pow 24).analyticAt hm
  exact ⟨(ha.pow 2).div hd (nonzero w hw),
    analyticAt_const.mul ((ha.mul hb).div hd (nonzero w hw)),
    analyticAt_const.mul ((hb.pow 2).div hd (nonzero w hw))⟩

private lemma starts : L 0 = 8640 / (π : ℂ) ∧ K 0 = -(36 / (π : ℂ)^2) := by
  have h : deriv (S 3) 0 = 1 := by
    rw [(dS (z := 0) (by simp)).deriv, tsum_eq_single 1]
    · simp
    intro n hn
    by_cases h : n = 0
    · simp [h]
    simp [zero_pow (by omega : n-1 ≠ 0)]
  simp [L, K, a, b, d, h, S_zero]
  ring

private lemma factor (z : ℂ) (hz : z ∈ H) : phi z = q z * F (q z) := by
  have hn : q z ≠ 0 := exp_ne_zero _
  rw [phi, Aq _ hz, delta_q _ hz, F, a]
  ring_nf
  field_simp

private lemma expand (z : ℂ) (hz : z ∈ H) :
    Phi 1 phi z = z^2 * phi z + (-I*z)*L (q z) + (q z)⁻¹*K (q z) := by
  have hi : invS z ∈ H := by simpa [invS, H, div_eq_mul_inv] using (UpperHalfPlane.mk z hz).im_inv_neg_coe_pos
  have hd : delta (invS z) = z^12 * delta z := by
    rw [disc _ hi, disc _ hz, invU _ hz, invV _ hz, invW _ hz]
    ring
  have hn : z ≠ 0 := (UpperHalfPlane.mk z hz).ne_zero
  have hp : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hq : q z ≠ 0 := exp_ne_zero _
  have hx : d (q z) ≠ 0 := nonzero _ (UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨z,hz⟩)
  rw [Phi, phi, hd, Limit.invA z hz, phi, delta_q _ hz, Aq _ hz, e4q _ hz]
  unfold L K a b
  rw [div_mul_eq_div_div (6*z^5), div_eq_mul_inv _ I, inv_I]
  field_simp
  ring_nf
  rw [I_sq]
  ring

private lemma period (z : ℂ) : q (z+1) = q z := by
  simp [q, mul_add, exp_periodic (2 * π * I * z)]

private lemma shift (z : ℂ) (hz : z ∈ H) : phi (z+1) = phi z := by
  rw [factor _ (by simpa [H] using hz), factor _ hz, period]

private lemma diff (z : ℂ) (hz : z ∈ H) :
    Phi 1 phi (z+1) - 2*Phi 1 phi z + Phi 1 phi (z-1) = 2*phi z := by
  have hm : z-1 ∈ H := by simpa [H] using hz
  have h1 := shift _ hm
  have h2 := period (z-1)
  rw [sub_add_cancel] at h1 h2
  rw [expand _ (by simpa [H] using hz), expand _ hz, expand _ hm,
    period, shift _ hz, ← h1, ← h2]
  ring

private lemma hol : DifferentiableOn ℂ phi H := by
  apply DifferentiableOn.congr (f := fun z => q z * F (q z)) _ factor
  intro z hz
  have ha := (an (q z) (UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨z,hz⟩)).1
  have hq : DifferentiableAt ℂ q z := by unfold q; fun_prop
  exact (hq.mul (ha.differentiableAt.comp z hq)).differentiableWithinAt

private lemma qnorm (z : ℂ) : ‖q z‖ = Real.exp (-(2 * π * z.im)) := by
  rw [q, Complex.norm_exp]
  congr 1
  simp

private lemma uniform (f : ℂ → ℂ) (hf : ∀ w : ℂ, ‖w‖ < 1 → AnalyticAt ℂ f w) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z : ℂ, 1/2 ≤ z.im → ‖f (q z)‖ ≤ B := by
  have hr : Real.exp (-π) < 1 := Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : ℂ) (Real.exp (-π))).exists_bound_of_continuousOn
    (f := f) (fun w hw => (hf w (lt_of_le_of_lt (by simpa using hw) hr)).continuousAt.continuousWithinAt)
  refine ⟨max B 0, le_max_right _ _, fun z hz => le_trans (hB _ ?_) (le_max_left _ _)⟩
  rw [Metric.mem_closedBall, dist_zero_right, qnorm, Real.exp_le_exp]
  nlinarith [Real.pi_pos]

private lemma data : ∃ C, Data 1 phi C := by
  obtain ⟨C,hC,h⟩ := uniform F fun w hw => (an w hw).1
  refine ⟨C, Or.inl rfl, hol, ?_, diff, hC, ?_⟩
  · intro z hz
    rw [shift _ hz, one_mul]
  intro z hz
  have hp : 0 < z.im := by linarith
  rw [factor _ hp, norm_mul, qnorm, mul_comm]
  exact mul_le_mul (h z hz) (Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos]))
    (Real.exp_pos _).le hC

private lemma growth : ∃ D : ℝ, ∀ z : ℂ, 1 ≤ z.im →
    ‖Phi 1 phi z‖ ≤ D * (1+‖z‖^2) * Real.exp (2*π*z.im) := by
  obtain ⟨C,c,hc⟩ := uniform F fun w hw => (an w hw).1
  obtain ⟨D,u,hu⟩ := uniform L fun w hw => (an w hw).2.1
  obtain ⟨B,b,hb⟩ := uniform K fun w hw => (an w hw).2.2
  refine ⟨C+D+B, fun z hz => ?_⟩
  have hp : 0 < z.im := by linarith
  have h : 1/2 ≤ z.im := by linarith
  have hq : ‖q z‖ ≤ 1 := by rw [qnorm, Real.exp_le_one_iff]; exact neg_nonpos.mpr (by positivity)
  have he : 1 ≤ Real.exp (2*π*z.im) := Real.one_le_exp_iff.mpr (by positivity)
  have hi : ‖(q z)⁻¹‖ = Real.exp (2*π*z.im) := by rw [norm_inv, qnorm, Real.exp_neg, inv_inv]
  rw [expand z hp, factor z hp]
  refine le_trans (norm_add_le _ _) (le_trans (add_le_add_left (norm_add_le _ _) _) ?_)
  rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_mul, norm_mul, norm_neg, norm_I, one_mul, hi]
  calc
    _ ≤ (1+‖z‖^2) * (Real.exp (2*π*z.im) * C) +
        ((1+‖z‖^2) * Real.exp (2*π*z.im)) * D + Real.exp (2*π*z.im) * B := by
      have hh : ‖z‖ ≤ (1+‖z‖^2) * Real.exp (2*π*z.im) :=
        le_trans (by nlinarith [sq_nonneg (‖z‖-1)] : ‖z‖ ≤ 1+‖z‖^2)
          (le_mul_of_one_le_right (by positivity) he)
      gcongr
      · linarith
      · exact hq.trans he
      · exact hc z h
      · exact hu z h
      · exact hb z h
    _ ≤ _ := by nlinarith [show 0 ≤ ‖z‖^2 * Real.exp (2*π*z.im) * B by positivity]

private lemma residual (t : ℝ) (ht : 0 < t) :
    Phi 1 phi (ray t) + ↑(36/π^2 * Real.exp (2*π*t) : ℝ) - ↑(8640/π*t : ℝ) =
    ((ray t)^2*q (ray t))*F (q (ray t)) +
      (t*q (ray t))*dslope L 0 (q (ray t)) + dslope K 0 (q (ray t)) := by
  have h : ray t ∈ H := by simpa [H, ray]
  have hi : (q (ray t))⁻¹ = (Real.exp (2*π*t) : ℂ) := by
    rw [qp, p, neg_mul, Real.exp_neg, ofReal_inv, inv_inv]
  have hj : -I * ray t = t := by rw [ray, ← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul]
  have eL := sub_smul_dslope L 0 (q (ray t))
  have eK := sub_smul_dslope K 0 (q (ray t))
  simp only [sub_zero, smul_eq_mul, starts.1, starts.2] at eL eK
  rw [expand _ h, hj, factor _ h]
  simp only [ofReal_mul, ofReal_div, ofReal_pow, ofReal_ofNat, ← hi]
  have hn : q (ray t) ≠ 0 := exp_ne_zero _
  rw [sub_eq_iff_eq_add.mp eL.symm, sub_eq_iff_eq_add.mp eK.symm]
  field_simp
  ring

private lemma axis : ∃ M : ℝ, ∀ t : ℝ, 1 ≤ t →
    ‖Phi 1 phi (ray t) + ↑(36/π^2 * Real.exp (2*π*t) : ℝ) - ↑(8640/π*t : ℝ)‖ ≤ M := by
  obtain ⟨C,_,hc⟩ := uniform F fun w hw => (an w hw).1
  obtain ⟨D,_,hu⟩ := uniform (dslope L 0) fun w hw => (an w hw).2.1.dslope 0
  obtain ⟨B,_,hb⟩ := uniform (dslope K 0) fun w hw => (an w hw).2.2.dslope 0
  refine ⟨C+D+B, fun t ht => ?_⟩
  have hp : 0 < t := by linarith
  have h : 1/2 ≤ (ray t).im := by simp [ray]; linarith
  have he : t^2 ≤ Real.exp (2*π*t) := by
    calc
      _ ≤ Real.exp t ^ 2 := by gcongr; linarith [Real.add_one_le_exp t]
      _ = Real.exp (t+t) := by rw [Real.exp_add, pow_two]
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [Real.pi_gt_three])
  have htq : t^2 * ‖q (ray t)‖ ≤ 1 := by
    rw [qnorm, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    simpa [ray]
  have h1 : ‖(ray t)^2 * q (ray t)‖ ≤ 1 := by
    simpa [norm_mul, norm_pow, ray, Real.norm_of_nonneg hp.le] using htq
  have h2 : ‖(t : ℂ) * q (ray t)‖ ≤ 1 := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg hp.le]
    exact (mul_le_mul_of_nonneg_right (by nlinarith : t ≤ t^2) (norm_nonneg _)).trans htq
  rw [residual _ hp]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (hb _ h))
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans (hc _ h)
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) h2).trans (hu _ h)

theorem solution : (∃ C, Data 1 phi C) ∧
    (∃ D : ℝ, ∀ z : ℂ, 1 ≤ z.im → ‖Phi 1 phi z‖ ≤ D * (1+‖z‖^2) * Real.exp (2*π*z.im)) ∧
    ∃ M : ℝ, ∀ t : ℝ, 1 ≤ t →
      ‖Phi 1 phi (ray t) + ↑(36/π^2 * Real.exp (2*π*t) : ℝ) - ↑(8640/π*t : ℝ)‖ ≤ M :=
  ⟨data, growth, axis⟩

end Arche.Lessons.Astra.GeoEight1.Plus

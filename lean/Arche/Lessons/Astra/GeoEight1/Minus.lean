import Arche.Lessons.Astra.GeoEight1.Identities

noncomputable section
open Complex Filter Topology Function.Periodic
open scoped Real
open Arche.Lessons.ModularForms.FourSquaresTheta
open Arche.Lessons.ModularForms.FourSquaresEisenstein (up_pos)

namespace Arche.Lessons.Astra.GeoEight1.Minus
open Level Identities
open Paths hiding U

lemma op : IsOpen H := isOpen_lt continuous_const continuous_im

/-- After subtracting the constant term, a holomorphic periodic function
is bounded by a constant times the cusp parameter on the smaller disc. -/
lemma rate {h : ℝ} (hh : 0 < h) {f : ℂ → ℂ} {l : ℂ}
    (hp : Function.Periodic f (h : ℂ)) (hd : DifferentiableOn ℂ f H)
    (hl : Tendsto f up (𝓝 l)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z : ℂ, 1/2 ≤ z.im → ‖f z - l‖ ≤ B * ‖qParam h z‖ := by
  have he : ∀ᶠ z in up, DifferentiableAt ℂ f z := by
    filter_upwards [up_pos] with z hz
    exact hd.differentiableAt (op.mem_nhds hz)
  have bd := hl.isBigO_one ℝ
  have h0 := differentiableAt_cuspFunction_zero hh hp he bd
  have : (comap Complex.im atTop).NeBot := UpperHalfPlane.tendsto_coe_atImInfty.neBot
  have hlim := tendsto_nhds_unique (tendsto_at_I_inf hh hp he bd) hl
  let R := Real.exp (-2 * π * (1/4) / h)
  have hc : ContinuousOn (dslope (cuspFunction h f) 0) (Metric.closedBall 0 R) := by
    intro w hw
    apply ContinuousAt.continuousWithinAt
    by_cases hw0 : w = 0
    · subst w; exact continuousAt_dslope_same.mpr h0
    have e := qParam_right_inv (h := h) hh.ne' hw0
    have ha : invQParam h w ∈ H := by
      have hw1 : ‖w‖ < 1 := by
        simp only [Metric.mem_closedBall, dist_zero_right] at hw
        exact hw.trans_lt (Real.exp_lt_one_iff.mpr (by
          apply div_neg_of_neg_of_pos _ hh; nlinarith [Real.pi_pos]))
      have a := (norm_qParam_lt_iff hh 0 (invQParam h w)).mp (by simpa [e])
      exact a
    have b := differentiableAt_cuspFunction hh.ne' hp (hd.differentiableAt (op.mem_nhds ha))
    rw [e] at b
    exact (continuousAt_dslope_of_ne hw0).mpr b.continuousAt
  obtain ⟨B,hB⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hc
  refine ⟨|B|, abs_nonneg _, fun z hz => ?_⟩
  have hq : qParam h z ∈ Metric.closedBall 0 R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact ((norm_qParam_lt_iff hh (1/4) z).mpr (by linarith)).le
  have eq := sub_smul_dslope (cuspFunction h f) 0 (qParam h z)
  rw [eq_cuspFunction hh.ne' hp, hlim, sub_zero, smul_eq_mul] at eq
  rw [← eq, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right ((hB _ hq).trans (le_abs_self B)) (norm_nonneg _)

lemma vn (z : ℂ) (hz : z ∈ H) : V z ≠ 0 := pow_ne_zero _ (θ_ne hz)
lemma wn (z : ℂ) (hz : z ∈ H) : W z ≠ 0 := vn _ (by simpa [H] using hz)
lemma un (z : ℂ) (hz : z ∈ H) : U z ≠ 0 := by
  have hr : invS z ∈ H := by
    simpa [invS, neg_div, H] using (UpperHalfPlane.mk z hz).im_inv_neg_coe_pos
  have h := wn _ hr
  rw [invW z hz] at h
  exact right_ne_zero_of_mul h

def leading (z : ℂ) := 128 * (V z + W z) / U z^2
def rest (z : ℂ) := 128 * (W z - U z) / V z^2

lemma formula (z : ℂ) (hz : z ∈ H) :
    Phi (-1) psi z = leading z + rest z := by
  have hn : z ≠ 0 := by intro e; simp [H,e] at hz
  have hU := un z hz
  have hV := vn z hz
  rw [Phi, psi, invU z hz, invV z hz, invW z hz, leading, rest]
  field_simp
  ring

lemma tv (z : ℂ) : V (z + 1) = W z := rfl

lemma per (z : ℂ) : psi (z+1) = -psi z := by
  rw [psi, psi, transU, transW, tv]
  ring

lemma per1 (z : ℂ) : leading (z+1) = leading z := by
  rw [leading, leading, transW, transU, tv]
  ring

lemma change (z : ℂ) (hz : z ∈ H) :
    Phi (-1) psi (z+1) = Phi (-1) psi z + psi z := by
  rw [formula _ (by simpa [H] using hz), formula z hz, per1,
    rest, rest, psi, transW, transU, tv]
  ring

lemma holo : DifferentiableOn ℂ psi H :=
  (((holoU.add holoV).div (holoW.pow 2) fun z hz => pow_ne_zero _ (wn z hz)).add
    ((holoU.sub holoW).div (holoV.pow 2) fun z hz => pow_ne_zero _ (vn z hz))).const_mul _

lemma limDelta : Tendsto (fun z => qParam 1 z / delta z) up (𝓝 1) := by
  have hi : Tendsto UpperHalfPlane.ofComplex up UpperHalfPlane.atImInfty := by
    apply tendsto_comap_iff.mpr
    refine (show Tendsto Complex.im up atTop from tendsto_comap).congr' ?_
    filter_upwards [up_pos] with z hz
    simp [UpperHalfPlane.ofComplex_apply_of_im_pos hz]
  have h := (ModularForm.tendsto_atImInfty_tprod_one_sub_eta_q_pow.comp hi).inv₀ one_ne_zero
  rw [inv_one] at h
  refine h.congr' ?_
  filter_upwards [up_pos] with z hz
  rw [delta, ModularForm.discriminant_eq_q_prod, UpperHalfPlane.ofComplex_apply_of_im_pos hz]
  simp [UpperHalfPlane.ofComplex_apply_of_im_pos hz, div_eq_mul_inv, ← mul_assoc]
  rw [mul_comm (qParam 1 z), mul_assoc, mul_inv_cancel₀ (qParam_ne_zero z), mul_one]

lemma limLeading : Tendsto (fun z => qParam 1 z * leading z) up (𝓝 1) := by
  have h := (limDelta.mul ((limV.add limW).mul ((limV.mul limW).pow 2))).div_const 2
  norm_num at h
  refine h.congr' ?_
  filter_upwards [up_pos] with z hz
  have hU := un z hz
  have hV := vn z hz
  have hW := wn z hz
  rw [disc z hz, leading]
  field_simp
  ring

lemma mainBound : ∃ B : ℝ, 0 ≤ B ∧ ∀ z : ℂ, 1/2 ≤ z.im →
    ‖leading z - (qParam 1 z)⁻¹‖ ≤ B := by
  have pp : Function.Periodic (fun z => qParam 1 z * leading z) ((1 : ℝ) : ℂ) := by
    intro z
    simp only [ofReal_one, per1, qParam, div_one, mul_add, mul_one]
    rw [Complex.exp_periodic]
  have hd : DifferentiableOn ℂ (fun z => qParam 1 z * leading z) H := by
    apply DifferentiableOn.mul differentiable_qParam.differentiableOn
    exact ((holoV.add holoW).const_mul _).div (holoU.pow 2) fun z hz => pow_ne_zero _ (un z hz)
  obtain ⟨B,hB,h⟩ := rate one_pos pp hd limLeading
  refine ⟨B,hB,fun z hz => ?_⟩
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr (qParam_ne_zero (h := 1) z))
  rw [← norm_mul, sub_mul, inv_mul_cancel₀ (qParam_ne_zero z), mul_comm]
  exact h z hz

lemma restBound : ∃ B : ℝ, 0 ≤ B ∧ ∀ z : ℂ, 1/2 ≤ z.im → ‖rest z‖ ≤ B := by
  have pp : Function.Periodic rest ((2 : ℝ) : ℂ) := by
    intro z
    rw [ofReal_ofNat, show z+2=z+1+1 by ring, rest, rest, transW, transU, transU,
      tv z, tv (z+1), transW, neg_neg]
  have hd : DifferentiableOn ℂ rest H :=
    ((holoW.sub holoU).const_mul _).div (holoV.pow 2) fun z hz => pow_ne_zero _ (vn z hz)
  have hl : Tendsto rest up (𝓝 128) := by
    simpa using! ((limW.sub limU).const_mul 128).div (limV.pow 2) (by norm_num)
  obtain ⟨B,hB,h⟩ := rate two_pos pp hd hl
  refine ⟨B+‖(128:ℂ)‖, by positivity, fun z hz => ?_⟩
  have he := (h z hz).trans (mul_le_of_le_one_right hB
    (norm_qParam_lt_one two_pos (by linarith : 0 < z.im)).le)
  exact (norm_le_norm_sub_add _ (128:ℂ)).trans (add_le_add_left he _)

lemma decay : ∃ B : ℝ, 0 ≤ B ∧ ∀ z : ℂ, 1/2 ≤ z.im → ‖psi z‖ ≤ B * Real.exp (-π*z.im) := by
  have pp : Function.Periodic psi ((2 : ℝ) : ℂ) := by
    intro z
    rw [ofReal_ofNat, show z+2=z+1+1 by ring, per, per, neg_neg]
  have hl : Tendsto psi up (𝓝 0) := by
    simpa using! (((limU.add limV).div (limW.pow 2) (by norm_num)).add
      ((limU.sub limW).div (limV.pow 2) (by norm_num))).const_mul 128
  obtain ⟨B,hB,h⟩ := rate two_pos pp holo hl
  refine ⟨B,hB,fun z hz => ?_⟩
  simpa only [sub_zero, norm_qParam, show -2 * π * z.im / 2 = -π*z.im by ring] using h z hz

lemma err : ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℂ, 1 ≤ z.im →
    ‖Phi (-1) psi z - (qParam 1 z)⁻¹‖ ≤ M := by
  obtain ⟨B,hB,h⟩ := mainBound
  obtain ⟨C,hC,k⟩ := restBound
  refine ⟨B+C, add_nonneg hB hC, fun z hz => ?_⟩
  rw [formula z (show 0 < z.im by linarith), add_sub_right_comm]
  exact (norm_add_le _ _).trans (add_le_add (h z (by linarith)) (k z (by linarith)))

theorem solution : (∃ C, Data (-1) psi C) ∧
    (∃ D : ℝ, ∀ z : ℂ, 1 ≤ z.im →
      ‖Phi (-1) psi z‖ ≤ D * (1+‖z‖^2) * Real.exp (2*π*z.im)) ∧
    ∃ M : ℝ, ∀ t : ℝ, 1 ≤ t →
      ‖Phi (-1) psi (ray t) - Real.exp (2*π*t)‖ ≤ M := by
  obtain ⟨B,hB,h⟩ := decay
  obtain ⟨M,hM,k⟩ := err
  refine ⟨⟨B, Or.inr rfl, holo, fun z _ => by rw [per, neg_one_mul], ?_, hB,h⟩,
    ⟨M+1, fun z hz => ?_⟩, ⟨M, fun t ht => ?_⟩⟩
  · intro z hz
    have e := change (z-1) (by simpa [H] using hz)
    have g := per (z-1)
    rw [sub_add_cancel] at e g
    rw [change z hz]
    linear_combination -e - g
  · have hn : ‖(qParam 1 z)⁻¹‖ = Real.exp (2*π*z.im) := by
      rw [norm_inv, norm_qParam, div_one, ← Real.exp_neg]
      ring_nf
    have he : 1 ≤ Real.exp (2*π*z.im) :=
      Real.one_le_exp_iff.mpr (mul_nonneg (by positivity) (by linarith))
    refine (norm_le_norm_sub_add _ ((qParam 1 z)⁻¹)).trans ?_
    rw [hn]
    refine (add_le_add_left (k z hz) _).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left he hM,
      mul_nonneg (mul_nonneg (show 0 ≤ M+1 by linarith) (sq_nonneg ‖z‖))
        (Real.exp_pos (2*π*z.im)).le]
  · have e : (qParam 1 (ray t))⁻¹ = (Real.exp (2*π*t) : ℂ) := by
      rw [qParam, ray, ofReal_exp, ← Complex.exp_neg]
      congr 1
      push_cast
      rw [div_one, ← mul_assoc, mul_assoc (2 * (π:ℂ)), I_mul_I]
      ring
    rw [← e]
    exact k _ (by simpa [ray])

end Arche.Lessons.Astra.GeoEight1.Minus

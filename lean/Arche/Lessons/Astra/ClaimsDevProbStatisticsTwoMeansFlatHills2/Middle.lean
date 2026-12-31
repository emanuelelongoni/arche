import Arche.Lessons.Astra.ClaimsDevProbStatisticsTwoMeansFlatHills2.Shared

/-! The midpoint identity and the role of the strictly positive observation density. -/

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevProbStatisticsTwoMeansFlatHills2.Middle

open MeasureTheory ProbabilityTheory Set Metric Filter
open scoped Topology ENNReal RealInnerProductSpace

set_option maxHeartbeats 600000

open Arche.Lessons.Astra.ClaimsDevProbStatisticsTwoMeansFlatHills2.Shared
variable {d : ℕ}

def separation (δ : V d → V d) (t : V d) := ∫ x, ‖δ x - x‖ ^ 2 ∂observe t

variable {δ : V d → V d}

lemma dev_integrable (h : Safe δ) (t : V d) :
    Integrable (fun x => ‖δ x - x‖ ^ 2) (observe t) := by
  have hm := h.1
  refine (((h.2.1 t).const_mul 2).add ((safe_id.2.1 t).const_mul 2)).mono'
    (by fun_prop) (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have l := norm_sub_le (δ x - t) (x - t)
  rw [sub_sub_sub_cancel_right] at l
  have a := pow_le_pow_left₀ (norm_nonneg _) l 2
  simp only [Pi.add_apply, id_eq]
  nlinarith [sq_nonneg (‖δ x - t‖ - ‖x - t‖)]

lemma pointwise (x t : V d) :
    ‖halfway δ x - t‖ ^ 2 = (1/2:ℝ) * ‖x - t‖ ^ 2 +
      (1/2:ℝ) * ‖δ x - t‖ ^ 2 - (1/4:ℝ) * ‖δ x - x‖ ^ 2 := by
  rw [show halfway δ x - t = (1/2:ℝ) • ((x - t) + (δ x - t)) by
    unfold halfway; module, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),
    show δ x - x = (δ x - t) - (x - t) by abel,
    mul_pow, norm_add_sq_real, norm_sub_sq_real (δ x - t) (x - t), real_inner_comm (δ x - t)]
  ring

lemma middle (h : Safe δ) : Safe (halfway δ) ∧
    ∀ t, separation δ t / 4 ≤ gain (halfway δ) t := by
  have hm := h.1
  have hw (t : V d) : Integrable (fun x => ‖halfway δ x - t‖ ^ 2) (observe t) ∧
      separation δ t / 4 ≤ gain (halfway δ) t := by
    have a := (safe_id.2.1 t).const_mul (1/2 : ℝ)
    have b := (h.2.1 t).const_mul (1/2 : ℝ)
    have c := (dev_integrable h t).const_mul (1/4 : ℝ)
    simp only [id_eq] at a
    unfold gain cost
    simp_rw [pointwise (δ := δ)]
    refine ⟨(a.add b).sub c, ?_⟩
    have ab : Integrable (fun x => 1/2 * ‖x - t‖ ^ 2 + 1/2 * ‖δ x - t‖ ^ 2) (observe t) :=
      a.add b
    rw [integral_sub ab c, integral_add a b, integral_const_mul, integral_const_mul,
      integral_const_mul]
    have hi := risk_id t
    have he := h.2.2 t
    simp only [cost, id_eq] at hi he
    unfold separation
    linarith
  refine ⟨⟨by unfold halfway; fun_prop, fun t => (hw t).1, fun t => ?_⟩, fun t => (hw t).2⟩
  have ge := (hw t).2
  have nn : 0 ≤ separation δ t := integral_nonneg fun _ => sq_nonneg _
  unfold gain at ge
  linarith

lemma agree (h : Safe δ) {t : V d} (he : separation δ t = 0) : δ =ᵐ[volume] id := by
  have a := (integral_eq_zero_iff_of_nonneg_ae
    (.of_forall fun x => sq_nonneg _) (dev_integrable h t)).mp he
  apply (ae_observe t).mp
  filter_upwards [a] with x hx
  simpa [sub_eq_zero] using hx

lemma cost_eq (ha : δ =ᵐ[volume] id) (t : V d) : cost δ t = d := by
  rw [← risk_id t]
  apply integral_congr_ae
  filter_upwards [(ae_observe t).mpr ha] with x hx
  rw [hx]

end Arche.Lessons.Astra.ClaimsDevProbStatisticsTwoMeansFlatHills2.Middle

import Mathlib
namespace Arche.Lessons.Astra.NtOscillation2.PV

open Set MeasureTheory Filter Topology intervalIntegral
noncomputable section

def cut (e x : ℝ) := (∫ u in (0:ℝ)..(1-e), 1 / Real.log u) + ∫ u in (1+e)..x, 1 / Real.log u

private def pole (u : ℝ) := 1 / (u - 1)
private def rem (u : ℝ) := if 0 ≤ u then 1 / Real.log u - pole u else 0

private lemma estimate (u : ℝ) : ‖rem u‖ ≤ 1 := by
  rw [Real.norm_eq_abs, rem]
  split_ifs with h
  · rcases h.eq_or_lt with rfl | hu
    · norm_num [pole]
    by_cases he : u = 1
    · simp [he,pole]
    have hp : 0 < Real.log u * (u - 1) := by
      rcases lt_or_gt_of_ne he with h|h
      · exact mul_pos_of_neg_of_neg (Real.log_neg hu h) (sub_neg.mpr h)
      · exact mul_pos (Real.log_pos h) (sub_pos.mpr h)
    have l := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hu) hu.le
    rw [mul_sub, mul_inv_cancel₀ hu.ne'] at l
    unfold pole
    rw [div_sub_div _ _ (left_ne_zero_of_mul hp.ne') (right_ne_zero_of_mul hp.ne'),
      abs_of_nonneg (div_nonneg (by linarith [Real.log_le_sub_one_of_pos hu]) hp.le),
      div_le_iff₀ hp]
    linarith
  · simp

private lemma ri (a b : ℝ) : IntervalIntegrable rem volume a b := by
  rw [intervalIntegrable_iff]
  refine (integrableOn_const (C := (1:ℝ)) measure_uIoc_lt_top.ne).mono' ?_
    (.of_forall estimate)
  unfold rem pole
  exact (Measurable.ite measurableSet_Ici (by fun_prop) measurable_const).aestronglyMeasurable

private lemma splitInt {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (h : b < 1 ∨ 1 < a) :
    (∫ u in a..b, 1 / Real.log u) = (∫ u in a..b, rem u) + ∫ u in a..b, pole u := by
  have c : ContinuousOn pole (uIcc a b) := by
    unfold pole
    refine continuousOn_const.div (continuousOn_id.sub continuousOn_const) ?_
    rw [uIcc_of_le hab]
    intro x hx
    exact sub_ne_zero.mpr (h.elim (fun k => (hx.2.trans_lt k).ne) (fun k => (k.trans_le hx.1).ne'))
  rw [← intervalIntegral.integral_add (ri a b) (c.intervalIntegrable)]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hab]
  intro x hx
  simp [rem,ha.trans hx.1]

private lemma cancel {e : ℝ} (he : 0 < e) (he' : e < 1) (x : ℝ) (hx : 2 ≤ x) :
    cut e x = (∫ u in (0:ℝ)..(1-e), rem u) - (∫ u in (2:ℝ)..(1+e), rem u) +
      ∫ u in (2:ℝ)..x, 1 / Real.log u := by
  have c {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
      IntervalIntegrable (fun u => 1 / Real.log u) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact continuousOn_const.div (continuousOn_id.log (fun u hu => (show 0 < u by
      linarith [hu.1]).ne')) (fun u hu => (Real.log_pos (ha.trans_le hu.1)).ne')
  have odd := integral_comp_sub_left (a := 0) (b := 1-e) pole 2
  rw [show 2-(1-e) = 1+e by ring,sub_zero,
    show (fun u => pole (2-u)) = fun u => -pole u by
      funext u; unfold pole; rw [show 2-u-1 = -(u-1) by ring,div_neg_eq_neg_div],
    intervalIntegral.integral_neg] at odd
  rw [cut, ← integral_add_adjacent_intervals (c (a := 1+e) (by linarith) (by linarith))
    (c (by norm_num) hx), splitInt le_rfl (by linarith) (.inl (by linarith)),
    splitInt (by linarith) (by linarith) (.inr (by linarith)), ← odd,
    integral_symm (1+e) 2]
  ring

theorem shift : ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x → Tendsto (fun e => cut e x) (𝓝[>] 0)
    (𝓝 (C + ∫ u in (2:ℝ)..x, 1 / Real.log u)) := by
  refine ⟨(∫ u in (0:ℝ)..1, rem u) - (∫ u in (2:ℝ)..1, rem u), fun x hx => ?_⟩
  have t : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have l := ((continuous_primitive ri 0).continuousAt.tendsto.comp
    ((tendsto_const_nhds (x := (1:ℝ))).sub t)).sub
      ((continuous_primitive ri 2).continuousAt.tendsto.comp
        ((tendsto_const_nhds (x := (1:ℝ))).add t))
  rw [sub_zero,add_zero] at l
  refine (l.add_const _).congr' ?_
  filter_upwards [self_mem_nhdsWithin, t.eventually (gt_mem_nhds zero_lt_one)] with e he he'
  exact (cancel he he' x hx).symm

end
end Arche.Lessons.Astra.NtOscillation2.PV

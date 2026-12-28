import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false
namespace Arche.Lessons.Astra.NtExplicit1.Principal
noncomputable section

open Set Filter MeasureTheory
open scoped Topology

private def regular (t : ℝ) := ∫ u in (0 : ℝ)..t, dslope Real.exp 0 u
private def ei (t : ℝ) := Real.log t + regular t

private lemma dr (t : ℝ) : HasDerivAt regular (dslope Real.exp 0 t) t := by
  have hc : Continuous (dslope Real.exp 0) := by
    rw [← continuousOn_univ, continuousOn_dslope (by simp)]
    exact ⟨Real.continuous_exp.continuousOn, Real.differentiableAt_exp⟩
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

private lemma de {t : ℝ} (ht : t ≠ 0) : HasDerivAt ei (Real.exp t / t) t := by
  convert (Real.hasDerivAt_log ht).add (dr t) using 1
  · rfl
  rw [dslope_of_ne _ ht, slope_def_field, sub_zero, Real.exp_zero]
  field_simp
  ring

private lemma bot : Tendsto ei atBot (𝓝 (limUnder atBot ei)) := by
  refine tendsto_limUnder_of_hasDerivAt_of_integrableOn_Iic (a := -1)
    (fun t ht => de (show t < 0 from lt_of_le_of_lt ht (by norm_num)).ne) ?_
  refine (integrableOn_exp_Iic (-1)).mono' (Real.measurable_exp.div measurable_id).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
  change t ≤ -1 at ht
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.exp_pos _), abs_of_neg (by linarith : t < 0)]
  exact div_le_self (Real.exp_pos _).le (by linarith)

/-- Normalize the primitive in logarithmic coordinates at minus infinity. -/
def li (x : ℝ) := ei (Real.log x) - limUnder atBot ei

private lemma hasDerivAt_li_exp {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun t => li (Real.exp t)) (Real.exp t / t) t := by
  simpa only [li, Real.log_exp] using (de ht).sub_const (limUnder atBot ei)

private lemma tendsto_li_exp_atBot : Tendsto (fun t => li (Real.exp t)) atBot (𝓝 0) := by
  simpa only [li, Real.log_exp, sub_self] using bot.sub_const (limUnder atBot ei)

private lemma cancels {f g : ℝ → ℝ} (hf : Tendsto f (𝓝[>] 0) (𝓝 1))
    (hg : Tendsto g (𝓝[>] 0) (𝓝 1))
    (hr : Tendsto (fun ε => Real.log (Real.log (f ε)) - Real.log (Real.log (g ε)))
      (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ε => li (f ε) - li (g ε)) (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous regular := continuous_iff_continuousAt.mpr fun t => (dr t).continuousAt
  have h := hr.add (((hc.tendsto _).comp (hf.log one_ne_zero)).sub
    ((hc.tendsto _).comp (hg.log one_ne_zero)))
  rw [sub_self, add_zero] at h
  refine h.congr fun ε => ?_
  simp only [li, ei, Function.comp_def]
  ring

theorem deriv_li {x : ℝ} (hx : 0 < x) (h : x ≠ 1) :
    HasDerivAt li (1 / Real.log x) x := by
  have hn : Real.log x ≠ 0 := by
    rcases lt_or_gt_of_ne h with h | h
    · exact (Real.log_neg hx h).ne
    exact (Real.log_pos h).ne'
  convert ((de hn).comp x (Real.hasDerivAt_log hx.ne')).sub_const (limUnder atBot ei) using 1
  · rfl
  rw [Real.exp_log hx]
  field_simp

private lemma below {b : ℝ} (hb : 0 < b) (hb' : b < 1) :
    (∫ t in (0 : ℝ)..b, 1 / Real.log t) = li b := by
  have h0 : Tendsto li (𝓝[>] 0) (𝓝 0) := by
    unfold li
    simpa [Function.comp_def] using
      (bot.comp Real.tendsto_log_nhdsGT_zero).sub_const (limUnder atBot ei)
  have hc : ContinuousOn (fun t => 1 / Real.log t) (Icc 0 b) := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    rcases ht.1.eq_or_lt with he | hp
    · subst t
      simp only [one_div, continuousAt_iff_punctured_nhds, Real.log_zero, inv_zero]
      exact tendsto_inv_atBot_zero.comp Real.tendsto_log_nhdsNE_zero
    exact continuousAt_const.div (Real.continuousAt_log hp.ne')
      (Real.log_neg hp (ht.2.trans_lt hb')).ne
  simpa only [sub_zero] using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hb
    (fun t ht => deriv_li ht.1 (ht.2.trans hb').ne)
    (ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hb.le]; exact hc))
    h0 ((deriv_li hb hb'.ne).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)

private lemma above {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    (∫ t in a..b, 1 / Real.log t) = li b - li a := by
  have hh : ∀ t ∈ uIcc a b, 1 < t := fun _ h => (lt_min ha hb).trans_le h.1
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => deriv_li (zero_lt_one.trans (hh t ht)) (hh t ht).ne')
    (ContinuousOn.intervalIntegrable fun t ht => ?_)
  exact (continuousAt_const.div
    (Real.continuousAt_log (zero_lt_one.trans (hh t ht)).ne')
    (Real.log_pos (hh t ht)).ne').continuousWithinAt

private lemma log_cut (a : ℝ) :
    Tendsto (fun ε : ℝ => Real.log (1 + a * ε) / ε) (𝓝[>] 0) (𝓝 a) := by
  have hd : HasDerivAt (fun t => Real.log (1 + a * t)) a 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).const_mul a).const_add 1).log (by simp)
  refine (hd.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE 0)).congr ?_
  intro ε
  simp [div_eq_inv_mul]

/-- The symmetric principal value in the original variable. -/
theorem usual {x : ℝ} (hx : 1 < x) :
    Tendsto (fun ε : ℝ => (∫ u in (0 : ℝ)..(1 - ε), 1 / Real.log u) +
      ∫ u in (1 + ε)..x, 1 / Real.log u) (𝓝[>] 0) (𝓝 (li x)) := by
  have he : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hp : Tendsto (fun ε : ℝ => 1 + ε) (𝓝[>] 0) (𝓝 1) := by
    simpa using he.const_add 1
  have hm : Tendsto (fun ε : ℝ => 1 - ε) (𝓝[>] 0) (𝓝 1) := by
    simpa using he.const_sub 1
  have hr : Tendsto (fun ε : ℝ => Real.log (Real.log (1 + ε)) -
      Real.log (Real.log (1 - ε))) (𝓝[>] 0) (𝓝 0) := by
    have hh := ((log_cut 1).log one_ne_zero).sub
      ((log_cut (-1)).log (neg_ne_zero.mpr one_ne_zero))
    rw [Real.log_neg_eq_log, sub_self] at hh
    refine hh.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with ε ⟨h0,h1⟩
    simp only [one_mul, neg_mul, ← sub_eq_add_neg]
    rw [Real.log_div (Real.log_pos (by linarith)).ne' h0.ne',
      Real.log_div (Real.log_neg (by linarith) (by linarith)).ne h0.ne']
    ring
  have hh := (tendsto_const_nhds (x := li x)).sub (cancels hp hm hr)
  rw [sub_zero] at hh
  refine hh.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with ε ⟨h0,h1⟩
  rw [below (sub_pos.mpr h1) (sub_lt_self _ h0), above (lt_add_of_pos_right _ h0) hx]
  ring

private def primitive (x y : ℝ) := -li (Real.exp (Real.log x * (1 - y)))

private lemma deriv_primitive {x y : ℝ} (hx : 1 < x) (hy : y ≠ 1) :
    HasDerivAt (primitive x) (x ^ (1 - y) / (1 - y)) y := by
  have hp := Real.log_pos hx
  have hne := sub_ne_zero.mpr (Ne.symm hy)
  have hd := (hasDerivAt_li_exp (mul_ne_zero hp.ne' hne)).comp y
    (((hasDerivAt_id' y).const_sub (1 : ℝ)).const_mul (Real.log x))
  convert hd.fun_neg using 1
  · rfl
  rw [Real.rpow_def_of_pos (zero_lt_one.trans hx)]
  field_simp

private lemma tendsto_primitive {x : ℝ} (hx : 1 < x) :
    Tendsto (primitive x) atTop (𝓝 0) := by
  have h : Tendsto (fun y : ℝ => 1 - y) atTop atBot := by
    simp only [sub_eq_add_neg]
    exact tendsto_atBot_add_const_left _ _ tendsto_neg_atTop_atBot
  unfold primitive
  simpa only [Function.comp_def, neg_zero] using
    (tendsto_li_exp_atBot.comp (h.const_mul_atBot (Real.log_pos hx))).neg

theorem tail {x ε : ℝ} (hx : 1 < x) (hε : 0 < ε) :
    IntegrableOn (fun y : ℝ => x ^ (1 - y) / (1 - y)) (Ioi (1 + ε)) := by
  refine integrableOn_Ioi_deriv_of_nonpos' (fun y hy => deriv_primitive hx ?_)
    (fun y hy => ?_) (tendsto_primitive hx)
  · exact (show 1 < y from (lt_add_of_pos_right _ hε).trans_le hy).ne'
  · exact div_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (zero_le_one.trans hx.le) _)
      (sub_nonpos.mpr ((lt_add_of_pos_right _ hε).trans hy).le)

private lemma cutoff {x ε : ℝ} (hx : 1 < x) (hε : 0 < ε) :
    (∫ y in (0 : ℝ)..(1 - ε), x ^ (1 - y) / (1 - y)) +
      (∫ y in Ioi (1 + ε), x ^ (1 - y) / (1 - y)) =
    li x - (li (x ^ ε) - li (x ^ (-ε))) := by
  have avoid : ∀ y ∈ uIcc (0 : ℝ) (1 - ε), y ≠ 1 := by
    intro y hy
    exact (hy.2.trans_lt (max_lt one_pos (sub_lt_self _ hε))).ne
  have hi : IntervalIntegrable (fun y : ℝ => x ^ (1 - y) / (1 - y)) volume 0 (1 - ε) := by
    apply ContinuousOn.intervalIntegrable
    intro y hy
    have hne := sub_ne_zero.mpr (Ne.symm (avoid y hy))
    have hx0 := (zero_lt_one.trans hx).ne'
    fun_prop (disch := assumption)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y hy => deriv_primitive hx (avoid y hy)) hi,
    integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun y hy => deriv_primitive hx
        (show 1 < y from (lt_add_of_pos_right _ hε).trans_le hy).ne')
      (tail hx hε) (tendsto_primitive hx)]
  simp only [primitive, sub_zero, mul_one, Real.exp_log (zero_lt_one.trans hx),
    sub_sub_cancel, show 1 - (1 + ε) = -ε by ring, Real.rpow_def_of_pos (zero_lt_one.trans hx)]
  ring

/-- Under u = x^(1-y), the omitted interval has endpoints with opposite logarithms. -/
theorem value {x : ℝ} (hx : 1 < x) :
    Tendsto (fun ε : ℝ => (∫ y in (0 : ℝ)..(1 - ε), x ^ (1 - y) / (1 - y)) +
      ∫ y in Ioi (1 + ε), x ^ (1 - y) / (1 - y)) (𝓝[>] 0) (𝓝 (li x)) := by
  have hx0 := zero_lt_one.trans hx
  have hp : Tendsto (fun ε : ℝ => x ^ ε) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun ε : ℝ => x ^ ε) := by fun_prop (disch := exact hx0.ne')
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hm : Tendsto (fun ε : ℝ => x ^ (-ε)) (𝓝[>] 0) (𝓝 1) := by
    simpa [Real.rpow_neg hx0.le] using hp.inv₀ one_ne_zero
  have hr : Tendsto (fun ε : ℝ => Real.log (Real.log (x ^ ε)) -
      Real.log (Real.log (x ^ (-ε)))) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr fun ε => ?_
    rw [Real.log_rpow hx0, Real.log_rpow hx0, neg_mul, Real.log_neg_eq_log, sub_self]
  have ht := (tendsto_const_nhds (x := li x)).sub
    (cancels hp hm hr)
  rw [sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (cutoff hx hε).symm

end
end Arche.Lessons.Astra.NtExplicit1.Principal

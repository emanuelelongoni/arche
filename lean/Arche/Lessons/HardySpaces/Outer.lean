import Arche.Lessons.HardySpaces.Boundary
import Mathlib.Analysis.SpecialFunctions.Log.PosLog
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp

/-! # Outer functions -/

open MeasureTheory Filter Topology Set Metric Complex ComplexConjugate
open scoped ENNReal NNReal Real

namespace Arche.Lessons.HardySpaces.Outer
noncomputable section
open Series Kernel Approach BlaschkeProduct Blaschke Boundary

variable {f F : ℂ → ℂ} {fs : Circle → ℂ} {p : ℝ≥0∞} {q : ℝ} {k : Circle → ℝ} {c : ℂ}

/-! ### Step 1 -/

/-- The mean value property for a function that is holomorphic on a disc of radius `ρ > r`. -/
lemma rep_re {ρ r : ℝ} {l : ℂ → ℂ} (dl : DifferentiableOn ℂ l (ball 0 ρ)) (h0 : 0 ≤ r) (hr : r < ρ)
    {z : ℂ} (hz : z ∈ D) : (l (r * z)).re = PI (fun ζ => (dil l r ζ).re) z := by
  have hρ : 0 < ρ := h0.trans_lt hr
  have ne : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have d : DifferentiableOn ℂ (fun w => l (ρ * w)) D := by
    refine dl.comp (by fun_prop) fun w hw => ?_
    rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hρ.le]
    nlinarith [mem_D.mp hw]
  have e : ∀ w : ℂ, (ρ : ℂ) * (((r / ρ : ℝ) : ℂ) * w) = r * w := fun w => by
    push_cast; field_simp
  have := reproduce_re d ⟨div_nonneg h0 hρ.le, (div_lt_one hρ).mpr hr⟩ hz
  simpa only [dil, e] using this

/-- Step 1. -/
lemma step_one (hf : DifferentiableOn ℂ f D) (nz : ∃ z ∈ D, f z ≠ 0) {r : ℝ} (g : Means.Good f r)
    {z : ℂ} (hz : z ∈ D) (h : f (r * z) ≠ 0) :
    Real.log ‖f (r * z)‖ ≤ PI (fun ζ => Real.log ‖dil f r ζ‖) z := by
  obtain ⟨ρ, hρ, l, dl, le, eq⟩ := Means.frame hf nz g.1.1 g.1.2 g.2
  have e : (fun ζ => Real.log ‖dil f r ζ‖) = fun ζ => (dil l r ζ).re := by
    ext ζ
    simp only [dil]
    rw [eq _ (Means.circ_norm g.1.1.le ζ), norm_exp, Real.log_exp]
  rw [e, ← rep_re dl g.1.1.le hρ hz, ← Real.log_exp (l (r * z)).re, ← norm_exp]
  refine Real.log_le_log (norm_pos_iff.mpr h) (le _ ?_)
  rw [norm_mul, norm_real, Real.norm_of_nonneg g.1.1.le]
  nlinarith [mem_D.mp hz, g.1.1]

/-! ### Step 2 -/

lemma log_bound {x : ℝ} (hx : 0 ≤ x) (hq : 0 < q) (q1 : q ≤ 1) : Real.log (1 + x) ≤ x ^ q / q := by
  have p1 : 0 < 1 + x := by linarith
  have a : (1 + x) ^ q ≤ 1 + x ^ q := by
    simpa using Real.rpow_add_le_add_rpow zero_le_one hx hq.le q1
  have b := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos p1 q)
  rw [Real.log_rpow p1] at b
  rw [le_div_iff₀ hq]
  linarith

lemma posLog_one_side {a b : ℝ} (hb : 0 ≤ b) (h : b ≤ a) :
    Real.posLog a - Real.posLog b ≤ Real.log (1 + (a - b)) := by
  rw [Real.posLog_eq_log_max_one (hb.trans h), Real.posLog_eq_log_max_one hb,
    ← Real.log_div (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) ?_
  have h1 : 1 ≤ max 1 b := le_max_left _ _
  have h2 : b ≤ max 1 b := le_max_right _ _
  rw [div_le_iff₀ (by positivity)]
  refine max_le ?_ ?_ <;> nlinarith

lemma posLog_diff (hq : 0 < q) (q1 : q ≤ 1) (x y : ℂ) :
    |Real.posLog ‖x‖ - Real.posLog ‖y‖| ≤ q⁻¹ * ‖x - y‖ ^ q := by
  have key : ∀ x y : ℂ, ‖y‖ ≤ ‖x‖ → |Real.posLog ‖x‖ - Real.posLog ‖y‖| ≤ q⁻¹ * ‖x - y‖ ^ q := by
    intro x y h
    have m : Real.posLog ‖y‖ ≤ Real.posLog ‖x‖ :=
      Real.posLog_le_posLog (by linarith [norm_nonneg y]) h
    rw [abs_of_nonneg (sub_nonneg.mpr m), inv_mul_eq_div]
    refine (posLog_one_side (norm_nonneg _) h).trans (le_trans ?_ (log_bound (norm_nonneg _) hq q1))
    have := norm_sub_norm_le x y
    exact Real.log_le_log (by linarith) (by linarith)
  rcases le_total ‖y‖ ‖x‖ with h | h
  · exact key x y h
  · rw [abs_sub_comm, norm_sub_rev]; exact key y x h

/-- Step 2. `ln⁺ |f_r| → ln⁺ |f^*|` in `L^1`. -/
lemma step_two (hp : p ≠ 0) (hf : MemH p f) (bf : IsBdry f fs) :
    Integrable (fun ζ => Real.posLog ‖fs ζ‖) m ∧
    Tendsto (fun r => ∫⁻ ζ, ‖Real.posLog ‖dil f r ζ‖ - Real.posLog ‖fs ζ‖‖ₑ ∂m) (𝓝[<] 1) (𝓝 0) := by
  obtain ⟨q', hq', qp'⟩ := expo hp
  let q := min q' 1
  have hq : 0 < q := lt_min hq' one_pos
  have q1 : q ≤ 1 := min_le_right _ _
  have hf' : MemH (ENNReal.ofReal q) f :=
    memH_mono ((ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans qp') hf
  have mfs := bdry_meas hf.1.continuousOn bf
  obtain ⟨lim, nm⟩ := finite_exp hq hf' bf
  have bd : ∀ x y : ℂ, ‖Real.posLog ‖x‖ - Real.posLog ‖y‖‖ₑ ≤
      ENNReal.ofReal q⁻¹ * ‖x - y‖ₑ ^ q := fun x y => by
    rw [← ofReal_norm, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le,
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (posLog_diff hq q1 x y)
  constructor
  · refine ⟨Real.continuous_posLog.comp_aestronglyMeasurable mfs.norm, ?_⟩
    refine lt_of_le_of_lt (b := ∫⁻ ζ, ENNReal.ofReal q⁻¹ * ‖fs ζ‖ₑ ^ q ∂m)
      (lintegral_mono fun ζ => ?_) ?_
    · simpa using bd (fs ζ) 0
    · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← pw hq mfs, nm]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.rpow_lt_top_of_nonneg hq.le hf'.2.ne)
  · have t := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal q⁻¹) lim (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at t
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t (fun _ => zero_le)
      fun r => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono fun ζ => bd _ _

/-! ### Step 3 -/

/-- `ln⁻ |w|`, with the value `∞` for `w = 0`. -/
def lm (w : ℂ) : ℝ≥0∞ := (-(ENNReal.log ‖w‖ₑ)).toENNReal

lemma lm_cont : Continuous lm := by
  have h1 : Continuous fun w : ℂ => ENNReal.log ‖w‖ₑ := ENNReal.continuous_log.comp continuous_eNorm
  exact EReal.continuous_toENNReal.comp (continuous_neg.comp h1)

lemma lm_zero : lm 0 = ∞ := by simp [lm]

lemma lm_ne {w : ℂ} (h : w ≠ 0) : lm w = ENNReal.ofReal (Real.posLog ‖w‖⁻¹) := by
  rw [lm, ← ofReal_norm, ENNReal.log_ofReal_of_pos (norm_pos_iff.mpr h), ← EReal.coe_neg,
    EReal.real_coe_toENNReal, ← Real.log_inv, Real.posLog_apply, ENNReal.ofReal_max]
  simp

/-- Step 3, for one point `z` with `f z ≠ 0`. -/
lemma step_three (hp : p ≠ 0) (hf : MemH p f) (bf : IsBdry f fs) {z : ℂ} (hz : z ∈ D)
    (h : f z ≠ 0) : (∀ᵐ ζ ∂m, fs ζ ≠ 0) ∧ Integrable (fun ζ => Real.log ‖fs ζ‖) m ∧
      Real.log ‖f z‖ ≤ PI (fun ζ => Real.log ‖fs ζ‖) z := by
  have nz : ∃ z ∈ D, f z ≠ 0 := ⟨z, hz, h⟩
  have cf := hf.1.continuousOn
  have mfs := bdry_meas cf bf
  obtain ⟨iU, lim⟩ := step_two hp hf bf
  obtain ⟨u, hu, ut⟩ := Means.good_tendsto hf.1 nz 1 one_pos le_rfl
  have hu' : ∀ n, u n ∈ Ico (0 : ℝ) 1 := fun n => ⟨(hu n).2.1.1.le, (hu n).2.1.2⟩
  let U : ℕ → Circle → ℝ := fun n ζ => Real.posLog ‖dil f (u n) ζ‖
  have cU : ∀ n, Continuous (U n) := fun n =>
    Real.continuous_posLog.comp (cont_dil cf (hu' n)).norm
  have t1 : Tendsto (fun n => PI (U n) z) atTop (𝓝 (PI (fun ζ => Real.posLog ‖fs ζ‖) z)) := by
    refine tendsto_iff_eNorm_sub_tendsto_zero.mpr ?_
    obtain ⟨c, hc, bd⟩ := PI_bound (E := ℝ) hz
    have t2 := ENNReal.Tendsto.const_mul (a := c) (lim.comp ut) (Or.inr hc)
    rw [mul_zero] at t2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t2 (fun _ => zero_le)
      fun n => ?_
    simp only []
    rw [← PI_sub (cont_int (cU n)) iU hz]
    exact bd _
  have t2 : Tendsto (fun n => f (u n * z)) atTop (𝓝 (f z)) := by
    have c : ContinuousAt f z := cf.continuousAt (openD.mem_nhds hz)
    have : Continuous fun r : ℝ => (r : ℂ) * z := by fun_prop
    have t := ((this.tendsto 1).mono_left nhdsWithin_le_nhds).comp ut
    rw [ofReal_one, one_mul] at t
    exact c.tendsto.comp t
  set K := PI (fun ζ => Real.posLog ‖fs ζ‖) z - Real.log ‖f z‖
  have t3 : Tendsto (fun n => PI (U n) z - Real.log ‖f (u n * z)‖) atTop (𝓝 K) :=
    t1.sub (t2.norm.log (norm_ne_zero_iff.mpr h))
  have pos := P_pos hz
  have mP : Measurable fun ζ => ENNReal.ofReal (P z ζ) := (cont_P hz).measurable.ennreal_ofReal
  have le : ∀ᶠ n in atTop, ∫⁻ ζ, ENNReal.ofReal (P z ζ) * lm (dil f (u n) ζ) ∂m ≤
      ENNReal.ofReal (PI (U n) z - Real.log ‖f (u n * z)‖) := by
    filter_upwards [t2.eventually_ne h] with n hn
    have ne : ∀ ζ, dil f (u n) ζ ≠ 0 := fun ζ => (hu n).2.2 _ (Means.circ_norm (hu' n).1 ζ)
    have c1 : Continuous fun ζ => Real.log ‖dil f (u n) ζ‖ :=
      (cont_dil cf (hu' n)).norm.log fun ζ => norm_ne_zero_iff.mpr (ne ζ)
    have c2 : Continuous fun ζ => Real.posLog ‖dil f (u n) ζ‖⁻¹ :=
      Real.continuous_posLog.comp ((cont_dil cf (hu' n)).norm.inv₀ fun ζ => norm_ne_zero_iff.mpr (ne ζ))
    have e1 : ∫⁻ ζ, ENNReal.ofReal (P z ζ) * lm (dil f (u n) ζ) ∂m =
        ENNReal.ofReal (PI (fun ζ => Real.posLog ‖dil f (u n) ζ‖⁻¹) z) := by
      rw [PI, ofReal_integral_eq_lintegral_ofReal (smul_int (cont_int c2) hz)
        (ae_of_all _ fun ζ => mul_nonneg (pos ζ).le Real.posLog_nonneg)]
      refine lintegral_congr fun ζ => ?_
      rw [lm_ne (ne ζ), smul_eq_mul, ENNReal.ofReal_mul (pos ζ).le]
    have e2 : PI (fun ζ => Real.posLog ‖dil f (u n) ζ‖⁻¹) z =
        PI (U n) z - PI (fun ζ => Real.log ‖dil f (u n) ζ‖) z := by
      rw [← PI_sub (cont_int (cU n)) (cont_int c1) hz]
      congr 1; ext ζ
      simp only [Pi.sub_apply, U]
      linarith [Real.posLog_sub_posLog_inv (x := ‖dil f (u n) ζ‖)]
    rw [e1, e2]
    exact ENNReal.ofReal_le_ofReal (by linarith [step_one hf.1 nz (hu n).2 hz hn])
  have fa : ∫⁻ ζ, ENNReal.ofReal (P z ζ) * lm (fs ζ) ∂m ≤ ENNReal.ofReal K := by
    calc ∫⁻ ζ, ENNReal.ofReal (P z ζ) * lm (fs ζ) ∂m
        = ∫⁻ ζ, liminf (fun n => ENNReal.ofReal (P z ζ) * lm (dil f (u n) ζ)) atTop ∂m := by
          refine lintegral_congr_ae ?_
          filter_upwards [bf] with ζ hζ
          exact (ENNReal.Tendsto.const_mul ((lm_cont.tendsto _).comp (hζ.comp ut))
            (Or.inr ENNReal.ofReal_ne_top)).liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ ζ, ENNReal.ofReal (P z ζ) * lm (dil f (u n) ζ) ∂m) atTop :=
          lintegral_liminf_le fun n => mP.mul (lm_cont.comp (cont_dil cf (hu' n))).measurable
      _ ≤ liminf (fun n => ENNReal.ofReal (PI (U n) z - Real.log ‖f (u n * z)‖)) atTop :=
          liminf_le_liminf le
      _ = ENNReal.ofReal K := (ENNReal.tendsto_ofReal t3).liminf_eq
  have aelm : AEMeasurable (fun ζ => lm (fs ζ)) m :=
    (lm_cont.comp_aestronglyMeasurable mfs).aemeasurable
  have ne : ∀ᵐ ζ ∂m, fs ζ ≠ 0 := by
    filter_upwards [ae_lt_top' (mP.aemeasurable.mul aelm) (fa.trans_lt ENNReal.ofReal_lt_top).ne]
      with ζ h1 h2
    simp only [Pi.mul_apply] at h1
    rw [h2, lm_zero, ENNReal.mul_top (by simpa using pos ζ)] at h1
    exact lt_irrefl _ h1
  -- the negative part is integrable
  have mV : AEStronglyMeasurable (fun ζ => Real.posLog ‖fs ζ‖⁻¹) m := by
    exact (Real.continuous_posLog.measurable.comp_aemeasurable
      mfs.norm.aemeasurable.inv).aestronglyMeasurable
  have Kp : ∫⁻ ζ, ‖P z ζ • Real.posLog ‖fs ζ‖⁻¹‖ₑ ∂m ≤ ENNReal.ofReal K := by
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) fa
    filter_upwards [ne] with ζ hζ
    rw [lm_ne hζ, ← ENNReal.ofReal_mul (pos ζ).le, smul_eq_mul,
      Real.eNorm_of_nonneg (mul_nonneg (pos ζ).le Real.posLog_nonneg)]
  have iPV : Integrable (fun ζ => P z ζ • Real.posLog ‖fs ζ‖⁻¹) m :=
    ⟨(cont_P hz).aestronglyMeasurable.smul mV, Kp.trans_lt ENNReal.ofReal_lt_top⟩
  have iV : Integrable (fun ζ => Real.posLog ‖fs ζ‖⁻¹) m := by
    have ci : Continuous fun ζ => (P z ζ)⁻¹ := (cont_P hz).inv₀ fun ζ => (pos ζ).ne'
    obtain ⟨c, hc⟩ := isCompact_univ.exists_bound_of_continuousOn ci.continuousOn
    refine (iPV.bdd_mul (c := c) ci.aestronglyMeasurable
      (ae_of_all _ fun ζ => hc ζ (mem_univ _))).congr (ae_of_all _ fun ζ => ?_)
    simp only [smul_eq_mul]
    rw [inv_mul_cancel_left₀ (pos ζ).ne']
  have ed : (fun ζ => Real.log ‖fs ζ‖) =
      (fun ζ => Real.posLog ‖fs ζ‖) - fun ζ => Real.posLog ‖fs ζ‖⁻¹ :=
    funext fun ζ => (Real.posLog_sub_posLog_inv).symm
  refine ⟨ne, ed ▸ iU.sub iV, ?_⟩
  rw [ed, PI_sub iU iV hz]
  have K0 : 0 ≤ K := ge_of_tendsto t3 (Filter.Eventually.of_forall fun n => by
    by_contra hc
    exact hc (by
      by_cases hn : f (u n * z) = 0
      · rw [hn, norm_zero, Real.log_zero, sub_zero]
        exact integral_nonneg fun ζ => mul_nonneg (pos ζ).le Real.posLog_nonneg
      · have h1 := step_one hf.1 nz (hu n).2 hz hn
        have h2 : PI (fun ζ => Real.log ‖dil f (u n) ζ‖) z ≤ PI (U n) z := by
          have ne : ∀ ζ, dil f (u n) ζ ≠ 0 := fun ζ =>
            (hu n).2.2 _ (Means.circ_norm (hu' n).1 ζ)
          have c1 : Continuous fun ζ => Real.log ‖dil f (u n) ζ‖ :=
            (cont_dil cf (hu' n)).norm.log fun ζ => norm_ne_zero_iff.mpr (ne ζ)
          exact integral_mono (smul_int (cont_int c1) hz) (smul_int (cont_int (cU n)) hz) fun ζ =>
            mul_le_mul_of_nonneg_left (le_max_right _ _) (pos ζ).le
        linarith))
  have : PI (fun ζ => Real.posLog ‖fs ζ‖⁻¹) z ≤ K := by
    have h1 := (eNorm_integral_le_lintegral_eNorm (μ := m)
      fun ζ => P z ζ • Real.posLog ‖fs ζ‖⁻¹).trans Kp
    rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff K0] at h1
    exact (le_abs_self _).trans h1
  linarith

lemma part_a (hp : p ≠ 0) (hf : MemH p f) (nz : ∃ z ∈ D, f z ≠ 0) (bf : IsBdry f fs) :
    (∀ᵐ ζ ∂m, fs ζ ≠ 0) ∧ Integrable (fun ζ => Real.log ‖fs ζ‖) m ∧
      ∀ z ∈ D, ‖f z‖ ≤ Real.exp (PI (fun ζ => Real.log ‖fs ζ‖) z) := by
  obtain ⟨w, hw, h⟩ := nz
  obtain ⟨h1, h2, -⟩ := step_three hp hf bf hw h
  refine ⟨h1, h2, fun z hz => ?_⟩
  by_cases h0 : f z = 0
  · rw [h0, norm_zero]; exact (Real.exp_pos _).le
  · exact (Real.log_le_iff_le_exp (norm_pos_iff.mpr h0)).mp (step_three hp hf bf hz h0).2.2

/-! ### Step 4 -/

lemma H_int (hk : Integrable k m) {z : ℂ} (hz : z ∈ D) : Integrable (fun ζ => H z ζ * (k ζ : ℂ)) m := by
  obtain ⟨c, hc⟩ := isCompact_univ.exists_bound_of_continuousOn (cont_H hz).continuousOn
  exact hk.ofReal.bdd_mul (c := c) (cont_H hz).aestronglyMeasurable
    (ae_of_all _ fun ζ => hc ζ (mem_univ _))

lemma re_H (hk : Integrable k m) {z : ℂ} (hz : z ∈ D) :
    (∫ ζ, H z ζ * (k ζ : ℂ) ∂m).re = PI k z := by
  have := reCLM.integral_comp_comm (H_int hk hz)
  simp only [reCLM_apply, re_mul_ofReal, ← P_eq_re] at this
  exact this.symm

lemma norm_outer (hk : Integrable k m) {z : ℂ} (hz : z ∈ D) :
    ‖outer c k z‖ = ‖c‖ * Real.exp (PI k z) := by
  rw [outer, norm_mul, norm_exp, re_H hk hz]

/-- `∫ (ζ + z)/(ζ - z) k dm` is a power series in `z`. -/
lemma H_series (hk : Integrable k m) {z : ℂ} (hz : z ∈ D) :
    HasSum (fun n : ℕ => (if n = 0 then coeff (fun ζ => (k ζ : ℂ)) 0
      else 2 * coeff (fun ζ => (k ζ : ℂ)) n) * z ^ n) (∫ ζ, H z ζ * (k ζ : ℂ) ∂m) := by
  let κ : Circle → ℂ := fun ζ => (k ζ : ℂ)
  have iκ : Integrable κ m := hk.ofReal
  have i : ∀ n : ℤ, Integrable (fun ζ => κ ζ * (ζ : ℂ) ^ (-n)) m := fun n =>
    iκ.mul_bdd (c := 1) (cont_zpow _).aestronglyMeasurable (ae_of_all _ fun ζ => (norm_zpow ζ _).le)
  let a : ℕ → ℂ := fun n => if n = 0 then 1 else 2
  have ab : ∀ n, ‖a n‖ ≤ 2 := fun n => by by_cases h : n = 0 <;> simp [a, h]
  let T : ℕ → Circle → ℂ := fun n ζ => a n * z ^ n * (κ ζ * (ζ : ℂ) ^ (-(n : ℤ)))
  have nT : ∀ n ζ, ‖T n ζ‖ = ‖a n‖ * ‖z‖ ^ n * ‖κ ζ‖ := fun n ζ => by
    simp only [T, norm_mul, norm_pow, norm_zpow, mul_one]
  have z1 := mem_D.mp hz
  have geo := summable_geometric_of_lt_one (norm_nonneg z) z1
  have S := hasSum_integral_of_summable_integral_norm (μ := m) (F := T)
    (fun n => (i n).const_mul _) (by
      simp_rw [nT, integral_const_mul]
      refine Summable.mul_right _ (Summable.of_nonneg_of_le (fun n => by positivity)
        (fun n => mul_le_mul_of_nonneg_right (ab n) (by positivity)) (geo.mul_left 2)))
  have pt : ∀ ζ : Circle, ∑' n, T n ζ = H z ζ * κ ζ := fun ζ => by
    have g := hasSum_geometric_of_norm_lt_one (ξ := z * (ζ : ℂ)⁻¹) (by simpa using z1)
    have g2 := ((g.mul_left 2).sub (hasSum_ite_eq 0 (1 : ℂ))).mul_right (κ ζ)
    have hζ := Circle.coe_ne_zero ζ
    have e : (2 * (1 - z * (ζ : ℂ)⁻¹)⁻¹ - 1) * κ ζ = H z ζ * κ ζ := by
      congr 1
      have n1 := sub_ne hz ζ
      have : 1 - z * (ζ : ℂ)⁻¹ = (ζ - z) / ζ := by field_simp
      rw [this, H, inv_div]
      field_simp
      ring
    rw [← e]
    refine (g2.congr_fun fun n => ?_).tsum_eq
    by_cases h : n = 0
    · subst h; simp [T, a]; ring
    · simp [T, a, h, mul_pow]; ring
  simp_rw [pt] at S
  refine S.congr_fun fun n => ?_
  simp only [T]
  rw [integral_const_mul]
  by_cases h : n = 0
  · subst h; simp [a, coeff, κ]
  · simp only [a, h, ite_false, coeff, κ]; ring

lemma outer_diff (hk : Integrable k m) : DifferentiableOn ℂ (outer c k) D :=
  (ps_diff fun _ hz => H_series hk hz).cexp.const_mul c

lemma PI_mono {g k : Circle → ℝ} (hg : Integrable g m) (hk : Integrable k m) (h : g ≤ᵐ[m] k) {z : ℂ}
    (hz : z ∈ D) : PI g z ≤ PI k z :=
  integral_mono_ae (smul_int hg hz) (smul_int hk hz)
    (h.mono fun ζ hζ => mul_le_mul_of_nonneg_left hζ (P_pos hz ζ).le)

lemma PI_const (c : ℝ) {z : ℂ} (hz : z ∈ D) : PI (fun _ => c) z = c := by
  simp only [PI, smul_eq_mul]
  rw [integral_mul_const, total hz, one_mul]

/-- The functions `G_1` and `G_2`. -/
lemma bounded_factor (hk : Integrable k m) (h : ∀ ζ, 0 ≤ k ζ) :
    ∃ g, IsBdry (outer 1 (-k)) g ∧ ∀ᵐ ζ ∂m, ‖g ζ‖ = Real.exp (-k ζ) := by
  have le : ∀ z ∈ D, ‖outer 1 (-k) z‖ ≤ 1 := fun z hz => by
    rw [norm_outer hk.neg hz, norm_one, one_mul, Real.exp_le_one_iff]
    have := PI_mono hk.neg (integrable_const 0) (ae_of_all _ fun ζ => neg_nonpos.mpr (h ζ)) hz
    rwa [PI_const 0 hz] at this
  obtain ⟨g, bg⟩ := exists_bdry ENNReal.top_ne_zero (memH_bdd (outer_diff hk.neg) le ∞)
  refine ⟨g, bg, ?_⟩
  filter_upwards [bg, Radial.boundary hk.neg] with ζ h1 h2
  refine tendsto_nhds_unique h1.norm ?_
  have := (Real.continuous_exp.tendsto _).comp h2
  refine this.congr' (near.mono fun r hr => ?_)
  simp only [Function.comp, dil]
  rw [norm_outer hk.neg (rcirc hr ζ), norm_one, one_mul]

lemma limits (h : OuterFor k F) :
    ∃ Fs, IsBdry F Fs ∧ ∀ᵐ ζ ∂m, ‖Fs ζ‖ = Real.exp (k ζ) := by
  obtain ⟨hk, c, hc, eq⟩ := h
  have ip := hk.pos_part
  have im := hk.neg_part
  obtain ⟨g₁, b₁, n₁⟩ := bounded_factor ip fun ζ => le_max_right _ _
  obtain ⟨g₂, b₂, n₂⟩ := bounded_factor im fun ζ => le_max_right _ _
  have quo : ∀ z ∈ D, F z = c * (outer 1 (-fun ζ => max (-k ζ) 0) z /
      outer 1 (-fun ζ => max (k ζ) 0) z) := fun z hz => by
    rw [eq hz]
    simp only [outer, one_mul]
    rw [← exp_sub, ← integral_sub (H_int im.neg hz) (H_int ip.neg hz)]
    congr 3; ext ζ
    rw [← mul_sub]; congr 1
    rw [← ofReal_sub]; congr 1
    simp only [Pi.neg_apply]
    rcases le_total 0 (k ζ) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  refine ⟨fun ζ => c * (g₂ ζ / g₁ ζ), ?_, ?_⟩
  · filter_upwards [b₁, b₂, n₁] with ζ h1 h2 h3
    have ne : g₁ ζ ≠ 0 := norm_ne_zero_iff.mp (h3 ▸ (Real.exp_pos _).ne')
    exact ((h2.div h1 ne).const_mul c).congr' (near.mono fun r hr => (quo _ (rcirc hr ζ)).symm)
  · filter_upwards [n₁, n₂] with ζ h1 h2
    rw [norm_mul, hc, one_mul, norm_div, h1, h2, ← Real.exp_sub]
    congr 1
    rcases le_total 0 (k ζ) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring

/-- The exponential function is convex: `exp P[k] ≤ P[e^k]`. -/
lemma exp_PI (hk : Integrable k m) (he : Integrable (fun ζ => Real.exp (k ζ)) m) {z : ℂ} (hz : z ∈ D) :
    Real.exp (PI k z) ≤ PI (fun ζ => Real.exp (k ζ)) z := by
  set a := PI k z
  have i1 : Integrable (fun ζ => Real.exp a * (k ζ - a) + Real.exp a) m :=
    ((hk.sub (integrable_const a)).const_mul _).add (integrable_const _)
  have h := PI_mono i1 he (ae_of_all _ fun ζ => ?_) hz
  · refine le_trans (le_of_eq ?_) h
    simp only [PI, smul_eq_mul]
    have e : (fun ζ => P z ζ * (Real.exp a * (k ζ - a) + Real.exp a)) = fun ζ =>
        Real.exp a * (P z ζ * k ζ) + (Real.exp a - Real.exp a * a) * P z ζ := by ext; ring
    have i2 : Integrable (fun ζ => P z ζ * k ζ) m := smul_int hk hz
    rw [e, integral_add (i2.const_mul _) ((cont_int (cont_P hz)).const_mul _),
      integral_const_mul, integral_const_mul, total hz]
    change _ = Real.exp a * a + _
    ring
  · have := Real.add_one_le_exp (k ζ - a)
    calc Real.exp a * (k ζ - a) + Real.exp a = Real.exp a * (k ζ - a + 1) := by ring
      _ ≤ Real.exp a * Real.exp (k ζ - a) := by gcongr
      _ = Real.exp (k ζ) := by rw [← Real.exp_add]; congr 1; ring

lemma mem_of (hp : p ≠ 0) (h : OuterFor k F) (he : MemLp (fun ζ => Real.exp (k ζ)) p m) :
    MemH p F := by
  obtain ⟨hk, c, hc, eq⟩ := h
  have dF : DifferentiableOn ℂ F D := (outer_diff hk).congr eq
  have nF : ∀ z ∈ D, ‖F z‖ = Real.exp (PI k z) := fun z hz => by
    rw [eq hz, norm_outer hk hz, hc, one_mul]
  rcases eq_or_ne p ∞ with rfl | ht
  · let M := (eLpNorm (fun ζ => Real.exp (k ζ)) ∞ m).toReal
    have b : ∀ᵐ ζ ∂m, Real.exp (k ζ) ≤ M := by
      have := ae_le_eLpNormEssSup (f := fun ζ => Real.exp (k ζ)) (μ := m)
      filter_upwards [this] with ζ h
      rw [← eLpNorm_exponent_top he.aestronglyMeasurable, Real.eNorm_of_nonneg (Real.exp_pos _).le] at h
      exact (ENNReal.ofReal_le_iff_le_toReal he.eLpNorm_ne_top).mp h
    have M0 : 0 < M := by
      obtain ⟨ζ, h⟩ := b.exists
      exact (Real.exp_pos _).trans_le h
    refine memH_bdd dF (c := M) (fun z hz => ?_) ∞
    rw [nF z hz, ← Real.le_log_iff_exp_le M0, ← PI_const (Real.log M) hz]
    exact PI_mono hk (integrable_const _)
      (b.mono fun ζ h => (Real.le_log_iff_exp_le M0).mpr h) hz
  · have hq := ENNReal.toReal_pos hp ht
    set q := p.toReal
    have pe : p = ENNReal.ofReal q := (ENNReal.ofReal_toReal ht).symm
    have ie : Integrable (fun ζ => Real.exp (q * k ζ)) m := by
      refine (he.integrable_norm_rpow hp ht).congr (ae_of_all _ fun ζ => ?_)
      simp only [Real.norm_of_nonneg (Real.exp_pos _).le]
      rw [← Real.exp_mul, mul_comm]
    have h1 : ∀ z ∈ D, ‖F z‖ₑ ^ q ≤ ‖PI (fun ζ => Real.exp (q * k ζ)) z‖ₑ := fun z hz => by
      have e : PI (fun ζ => q * k ζ) z = q * PI k z := by
        simp only [PI, smul_eq_mul]
        rw [← integral_const_mul]
        congr 1; ext; ring
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le, ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal (le_trans ?_ (le_abs_self _))
      rw [nF z hz, ← Real.exp_mul, mul_comm, ← e]
      exact exp_PI (hk.const_mul q) ie hz
    refine ⟨dF, lt_of_le_of_lt (b := eLpNorm (fun ζ => Real.exp (q * k ζ)) 1 m ^ q⁻¹)
      (iSup₂_le fun r hr => ?_) (ENNReal.rpow_lt_top_of_nonneg (by positivity)
        (memLp_one_iff_integrable.mpr ie).eLpNorm_ne_top)⟩
    rw [ENNReal.le_rpow_inv_iff hq, pe, pw hq (cont_dil dF.continuousOn hr).aestronglyMeasurable]
    refine le_trans ?_ (contraction le_rfl (memLp_one_iff_integrable.mpr ie) hr)
    rw [eLpNorm_one_eq_lintegral_eNorm (cont_PI ie hr).aestronglyMeasurable]
    exact lintegral_mono fun ζ => h1 _ (rcirc hr ζ)

/-- `ana.hardy.outer.proof`. Part (a): for `f ∈ H^p`, `0 < p ≤ ∞`, not constant `0`, and its boundary
function `fs`: `fs ≠ 0` a.e., `ln |fs|` is integrable and `|f(z)| ≤ exp P[ln |fs|](z)`. Part (b): an
outer function `F` that belongs to `k` has radial limits a.e., of absolute value `e^k`, and
`F ∈ H^p` if and only if `e^k ∈ L^p`. Last, two outer functions whose radial limits have the same
absolute values a.e. differ by a constant factor of absolute value `1`. -/
theorem outer :
    (∀ (p : ℝ≥0∞) (f : ℂ → ℂ) (fs : Circle → ℂ), p ≠ 0 → MemH p f → (∃ z ∈ D, f z ≠ 0) →
      IsBdry f fs → (∀ᵐ ζ ∂m, fs ζ ≠ 0) ∧ Integrable (fun ζ => Real.log ‖fs ζ‖) m ∧
        ∀ z ∈ D, ‖f z‖ ≤ Real.exp (∫ ζ, P z ζ * Real.log ‖fs ζ‖ ∂m)) ∧
    (∀ (k : Circle → ℝ) (F : ℂ → ℂ), OuterFor k F →
      (∃ Fs, IsBdry F Fs ∧ ∀ᵐ ζ ∂m, ‖Fs ζ‖ = Real.exp (k ζ)) ∧
        ∀ p : ℝ≥0∞, p ≠ 0 → (MemH p F ↔ MemLp (fun ζ => Real.exp (k ζ)) p m)) ∧
    ∀ (F G : ℂ → ℂ) (Fs Gs : Circle → ℂ), Outer F → Outer G → IsBdry F Fs → IsBdry G Gs →
      (∀ᵐ ζ ∂m, ‖Fs ζ‖ = ‖Gs ζ‖) → ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ z ∈ D, F z = c * G z := by
  refine ⟨fun p f fs hp hf nz bf => part_a hp hf nz bf, fun k F h => ⟨limits h, fun p hp =>
    ⟨fun hF => ?_, mem_of hp h⟩⟩, ?_⟩
  · obtain ⟨Fs, bF, nF⟩ := limits h
    have := (((Boundary.boundary p hp).1 F hF).2 Fs bF).1.1.norm
    exact this.ae_eq nF
  · rintro F G Fs Gs ⟨k, hF⟩ ⟨l, hG⟩ bF bG e
    obtain ⟨Fs', bF', nF⟩ := limits hF
    obtain ⟨Gs', bG', nG⟩ := limits hG
    have kl : k =ᵐ[m] l := by
      filter_upwards [nF, nG, bdry_unique bF bF', bdry_unique bG bG', e] with ζ h1 h2 h3 h4 h5
      rw [h3, h4, h1, h2] at h5
      exact Real.exp_injective h5
    obtain ⟨-, c, hc, eF⟩ := hF
    obtain ⟨-, d, hd, eG⟩ := hG
    have d0 : d ≠ 0 := norm_ne_zero_iff.mp (by rw [hd]; exact one_ne_zero)
    refine ⟨c / d, by rw [norm_div, hc, hd, div_one], fun z hz => ?_⟩
    have : ∫ ζ, H z ζ * (k ζ : ℂ) ∂m = ∫ ζ, H z ζ * (l ζ : ℂ) ∂m :=
      integral_congr_ae (kl.mono fun ζ h => by simp only [h])
    rw [eF hz, eG hz, HardySpaces.outer, HardySpaces.outer, this]
    field_simp

end
end Arche.Lessons.HardySpaces.Outer

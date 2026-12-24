import Arche.Lessons.HardySpaces.Beurling
import Arche.Lessons.HardySpaces.Outer
import Arche.Lessons.HardySpaces.Singular
import Mathlib.Analysis.Convex.Integral

open MeasureTheory Filter Topology Set Complex ComplexConjugate Polynomial
open scoped ENNReal NNReal Real

namespace Arche.Lessons.HardySpaces.Szego
noncomputable section

open Singular (d d_le le_d poly_int)

/-- `w dm`. -/
def wm (w : Circle → ℝ) : Measure Circle := m.withDensity fun ζ => ENNReal.ofReal (w ζ)

variable {w : Circle → ℝ}

lemma fin (hw : Integrable w m) : IsFiniteMeasure (wm w) := isFiniteMeasure_withDensity_ofReal hw.2

lemma int_wm (h0 : ∀ ζ, 0 ≤ w ζ) (hw : Integrable w m) (g : Circle → ℝ) :
    ∫ ζ, g ζ ∂(wm w) = ∫ ζ, g ζ * w ζ ∂m := by
  rw [wm, integral_withDensity_eq_integral_toReal_smul₀ hw.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
  simp only [ENNReal.toReal_ofReal (h0 ζ), smul_eq_mul, mul_comm]

lemma poly_w (hw : Integrable w m) (p : ℂ[X]) :
    Integrable (fun ζ : Circle => ‖p.eval (ζ : ℂ)‖ ^ 2 * w ζ) m := by
  have ch : Continuous fun ζ : Circle => ‖p.eval (ζ : ℂ)‖ ^ 2 := by fun_prop
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn ch.continuousOn
  exact hw.bdd_mul ch.aestronglyMeasurable (ae_of_all _ fun ζ => hK ζ (mem_univ ζ))

/-- A polynomial lies in `H²`, and it is its own boundary function. -/
lemma poly_H (p : ℂ[X]) : MemH 2 (fun z => p.eval z) ∧ IsBdry (fun z => p.eval z) fun ζ => p.eval (ζ : ℂ) := by
  have c : Continuous fun z : ℂ => p.eval z := by fun_prop
  constructor
  · obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn c.continuousOn
    refine ⟨p.differentiable.differentiableOn, lt_of_le_of_lt (iSup₂_le fun r hr => ?_)
      (ENNReal.ofReal_lt_top (r := K))⟩
    refine (eLpNorm_le_of_ae_bound (cont_dil c.continuousOn hr).aestronglyMeasurable
      (ae_of_all _ fun ζ => hK _ (by simpa using (mem_D.mp (rcirc hr ζ)).le))).trans ?_
    simp
  · refine ae_of_all _ fun ζ => ?_
    have : Continuous fun r : ℝ => p.eval ((r : ℂ) * ζ) := by fun_prop
    simpa [Rad, dil] using (this.tendsto 1).mono_left nhdsWithin_le_nhds

/-- Step 1: `d(w dm) ≥ exp ∫ ln w dm`. -/
lemma step1 (h0 : ∀ ζ, 0 ≤ w ζ) (hw : Integrable w m) (pos : ∀ᵐ ζ ∂m, 0 < w ζ)
    (hl : Integrable (fun ζ => Real.log (w ζ)) m) :
    Real.exp (∫ ζ, Real.log (w ζ) ∂m) ≤ d (wm w) := by
  refine le_d fun p hp => ?_
  obtain ⟨hH, bd⟩ := poly_H p
  obtain ⟨nz, ip, ineq⟩ := Outer.outer.1 2 _ _ two_ne_zero hH ⟨0, by simp [D], by simp [hp]⟩ bd
  have a : 0 ≤ ∫ ζ : Circle, Real.log ‖p.eval (ζ : ℂ)‖ ∂m := by
    have := ineq 0 (by simp [D])
    simp only [hp, norm_one, show ∀ ζ : Circle, P 0 ζ = 1 from fun ζ => by simp [P], one_mul] at this
    exact Real.one_le_exp_iff.mp this
  let g : Circle → ℝ := fun ζ => 2 * Real.log ‖p.eval (ζ : ℂ)‖ + Real.log (w ζ)
  have ig : Integrable g m := (ip.const_mul 2).add hl
  have eg : (fun ζ => Real.exp (g ζ)) =ᵐ[m] fun ζ : Circle => ‖p.eval (ζ : ℂ)‖ ^ 2 * w ζ := by
    filter_upwards [nz, pos] with ζ h1 h2
    simp only [g]
    rw [Real.exp_add, Real.exp_log h2, two_mul, Real.exp_add, Real.exp_log (norm_pos_iff.mpr h1), sq]
  rw [int_wm h0 hw]
  calc Real.exp (∫ ζ, Real.log (w ζ) ∂m) ≤ Real.exp (∫ ζ, g ζ ∂m) := by
        refine Real.exp_le_exp.mpr ?_
        rw [integral_add (ip.const_mul 2) hl, integral_const_mul]; linarith
    _ ≤ ∫ ζ, Real.exp (g ζ) ∂m := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn
        isClosed_univ (ae_of_all _ fun _ => mem_univ _) ig ((poly_w hw p).congr eg.symm)
    _ = _ := integral_congr_ae eg

/-- Part (b) of `ana.hardy.beurling` for the constant `F(0)`. -/
lemma dense {F : ℂ → ℂ} (h2 : MemH 2 F) (hF : Outer F) (h0 : F 0 ≠ 0) {ε : ℝ} (he : 0 < ε) :
    ∃ q : ℂ[X], hnorm 2 (fun z => q.eval z * F z - F 0) < ENNReal.ofReal ε := by
  have c : MemH 2 (fun _ => F 0) := by simpa using (poly_H (C (F 0))).1
  obtain ⟨q, hq⟩ := (Beurling.beurling.2.2.2 F h2 ⟨0, by simp [D], h0⟩).mpr hF _ c
    (ENNReal.ofReal ε) (by simpa using he)
  refine ⟨q, lt_of_le_of_lt (iSup₂_mono fun r hr => le_of_eq ?_) hq⟩
  rw [← eLpNorm_neg]
  congr 1
  ext ζ; simp [dil]

/-- For functions in `H²`: `|f(0)| ≤ ‖f‖₂`. -/
lemma at_zero {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f D) : ‖f 0‖ₑ ≤ hnorm 2 f := by
  have := Means.point two_pos hf (z := 0) (by simp [D])
  rw [show ENNReal.ofReal 2 = 2 by simp] at this
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
    ENNReal.ofReal_one, div_one] at this
  rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), ofReal_norm] at this
  exact (ENNReal.rpow_le_rpow_iff two_pos).mp this

lemma limit (v : ℝ) :
    Tendsto (fun ε : ℝ => ((v + ε) / (1 - ε / v)) ^ 2) (𝓝[>] 0) (𝓝 (v ^ 2)) := by
  have : ContinuousAt (fun ε : ℝ => ((v + ε) / (1 - ε / v)) ^ 2) 0 := by
    refine ContinuousAt.pow (ContinuousAt.div (continuousAt_const.add continuousAt_id)
      (continuousAt_const.sub (continuousAt_id.div_const v)) ?_) 2
    show 1 - 0 / v ≠ 0
    simp
  simpa using this.tendsto.mono_left nhdsWithin_le_nhds

/-- Step 2: `d(w dm) ≤ exp ∫ ln w dm`. -/
lemma step2 (h0 : ∀ ζ, 0 ≤ w ζ) (hw : Integrable w m) (pos : ∀ᵐ ζ ∂m, 0 < w ζ)
    (hl : Integrable (fun ζ => Real.log (w ζ)) m) :
    d (wm w) ≤ Real.exp (∫ ζ, Real.log (w ζ) ∂m) := by
  let k : Circle → ℝ := fun ζ => 1 / 2 * Real.log (w ζ)
  let F := outer 1 k
  have ik : Integrable k m := hl.const_mul _
  have hF : OuterFor k F := ⟨ik, 1, norm_one, fun _ _ => rfl⟩
  have ek : ∀ᵐ ζ ∂m, Real.exp (k ζ) ^ 2 = w ζ := by
    filter_upwards [pos] with ζ h
    rw [← Real.exp_natCast_mul]
    simp only [k]
    rw [show ((2 : ℕ) : ℝ) * (1 / 2 * Real.log (w ζ)) = Real.log (w ζ) by push_cast; ring, Real.exp_log h]
  obtain ⟨⟨Fs, bF, nF⟩, mem⟩ := Outer.outer.2.1 k F hF
  have F2 : MemH 2 F := (mem 2 two_ne_zero).mpr ((memLp_two_iff_integrable_sq
    (Real.continuous_exp.comp_aestronglyMeasurable ik.aestronglyMeasurable)).mpr
      (hw.congr (ek.mono fun ζ h => h.symm)))
  -- the value at `0`
  set I := ∫ ζ, Real.log (w ζ) ∂m
  set v := Real.exp (1 / 2 * I)
  have v0 : 0 < v := Real.exp_pos _
  have F0 : F 0 = v := by
    simp only [F, outer, one_mul, v]
    have : ∀ ζ : Circle, H 0 ζ = 1 := fun ζ => by
      simp [H]
    simp only [this, one_mul]
    rw [integral_complex_ofReal, integral_const_mul, ofReal_exp]
  have vv : v ^ 2 = Real.exp I := by
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  rw [← vv]
  -- the mean square of a polynomial with the weight `w`
  have sq (p : ℂ[X]) : ENNReal.ofReal (∫ ζ : Circle, ‖p.eval (ζ : ℂ)‖ ^ 2 ∂(wm w)) =
      hnorm 2 (fun z => p.eval z * F z) ^ (2 : ℝ) := by
    have b : IsBdry (fun z => p.eval z * F z) fun ζ => p.eval (ζ : ℂ) * Fs ζ := by
      filter_upwards [(poly_H p).2, bF] with ζ h1 h2
      exact h1.mul h2
    have M : MemH 2 (fun z => p.eval z * F z) := by
      obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
        (f := fun z => p.eval z) (by fun_prop)
      refine ⟨p.differentiable.differentiableOn.mul F2.1, lt_of_le_of_lt (b := ENNReal.ofReal K * hnorm 2 F)
        (iSup₂_le fun r hr => ?_) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top F2.2)⟩
      refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := dil F r) (c := K) ?_ (ae_of_all _ fun ζ => ?_) 2).trans ?_
      · exact (cont_dil (p.differentiable.differentiableOn.mul F2.1).continuousOn hr).aestronglyMeasurable
      · simp only [dil, norm_mul]
        gcongr
        exact hK _ (by simpa using (mem_D.mp (rcirc hr ζ)).le)
      · gcongr
        exact le_iSup₂ (f := fun (r : ℝ) (_ : r ∈ Ico (0 : ℝ) 1) => eLpNorm (dil F r) 2 m) r hr
    obtain ⟨mb, nb, -⟩ := (((Boundary.boundary 2 two_ne_zero).1 _ M).2 _ b).1
    rw [← nb, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      mb.aestronglyMeasurable, ← ENNReal.rpow_mul, int_wm h0 hw,
      ofReal_integral_eq_lintegral_ofReal (poly_w hw p) (ae_of_all _ fun ζ => by
        have := h0 ζ; positivity)]
    simp only [ENNReal.toReal_ofNat, one_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      inv_mul_cancel₀, ENNReal.rpow_one]
    refine lintegral_congr_ae ?_
    filter_upwards [ek, nF] with ζ h1 h2
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), norm_mul, h2,
      Real.rpow_two, mul_pow, h1]
  -- the polynomials of Beurling's theorem
  have est : ∀ ε ∈ Ioo 0 v, d (wm w) ≤ ((v + ε) / (1 - ε / v)) ^ 2 := by
    intro ε he
    obtain ⟨q, hq⟩ := dense F2 ⟨k, hF⟩ (by rw [F0]; exact_mod_cast v0.ne') he.1
    rw [F0] at hq
    have dq : DifferentiableOn ℂ (fun z => q.eval z * F z - v) D :=
      (q.differentiable.differentiableOn.mul F2.1).sub_const _
    have q0 : ‖q.eval 0 - 1‖ * v ≤ ε := by
      have := (at_zero dq).trans hq.le
      rw [F0, ← sub_one_mul, ← ofReal_norm, norm_mul, norm_real, Real.norm_of_nonneg v0.le] at this
      exact (ENNReal.ofReal_le_ofReal_iff he.1.le).mp this
    have low : 1 - ε / v ≤ ‖q.eval 0‖ := by
      have h1 : ‖q.eval 0 - 1‖ ≤ ε / v := (le_div_iff₀ v0).mpr q0
      have h2 := norm_sub_norm_le (1 : ℂ) (q.eval 0)
      rw [norm_one, norm_sub_rev] at h2
      linarith
    have l0 : 0 < 1 - ε / v := sub_pos.mpr ((div_lt_one v0).mpr he.2)
    have qn : q.eval 0 ≠ 0 := norm_pos_iff.mp (l0.trans_le low)
    have up : hnorm 2 (fun z => q.eval z * F z) ≤ ENNReal.ofReal (v + ε) := by
      refine iSup₂_le fun r hr => ?_
      have c1 := (cont_dil dq.continuousOn hr).aestronglyMeasurable (μ := m)
      have e : dil (fun z => q.eval z * F z) r = dil (fun z => q.eval z * F z - v) r + fun _ => (v : ℂ) := by
        ext ζ; simp [dil]
      rw [e, add_comm v, ENNReal.ofReal_add he.1.le v0.le]
      refine (eLpNorm_add_le one_le_two).trans (add_le_add ?_ ?_)
      · exact (le_iSup₂ (f := fun (r : ℝ) (_ : r ∈ Ico (0 : ℝ) 1) =>
          eLpNorm (dil (fun z => q.eval z * F z - v) r) 2 m) r hr).trans hq.le
      · rw [eLpNorm_const _ two_ne_zero (NeZero.ne m)]
        simp [← ofReal_norm, abs_of_pos v0]
    have sq' : ∫ ζ : Circle, ‖q.eval (ζ : ℂ)‖ ^ 2 ∂(wm w) ≤ (v + ε) ^ 2 := by
      have := (sq q).trans_le (ENNReal.rpow_le_rpow up (by norm_num))
      rw [ENNReal.ofReal_rpow_of_nonneg (by linarith [he.1]) (by norm_num), Real.rpow_two] at this
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp this
    calc d (wm w) ≤ ∫ ζ : Circle, ‖(C (q.eval 0)⁻¹ * q).eval (ζ : ℂ)‖ ^ 2 ∂(wm w) :=
          d_le _ (by simp [inv_mul_cancel₀ qn])
      _ = (∫ ζ : Circle, ‖q.eval (ζ : ℂ)‖ ^ 2 ∂(wm w)) / ‖q.eval 0‖ ^ 2 := by
          simp only [eval_mul, eval_C, norm_mul, norm_inv, mul_pow, integral_const_mul]
          rw [inv_pow, div_eq_inv_mul]
      _ ≤ (v + ε) ^ 2 / (1 - ε / v) ^ 2 := by gcongr
      _ = _ := (div_pow _ _ _).symm
  exact ge_of_tendsto (limit v) (by filter_upwards [Ioo_mem_nhdsGT v0] with ε he using est ε he)

/-- Step 3: if `ln w` is not integrable, then `d(w dm) = 0`. -/
lemma step3 (h0 : ∀ ζ, 0 ≤ w ζ) (hw : Integrable w m)
    (no : ¬ ((∀ᵐ ζ ∂m, 0 < w ζ) ∧ Integrable (fun ζ => Real.log (w ζ)) m)) : d (wm w) = 0 := by
  have nn : 0 ≤ d (wm w) := le_d fun p _ => integral_nonneg fun _ => by positivity
  by_contra ne
  have dp : 0 < d (wm w) := lt_of_le_of_ne nn (Ne.symm ne)
  apply no
  let e : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have e0 : ∀ n, 0 < e n := fun n => Nat.one_div_pos_of_nat
  have e1 : ∀ n, e n ≤ 1 := fun n => by
    simp only [e]; rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
  have iw (n : ℕ) : Integrable (fun ζ => w ζ + e n) m := hw.add (integrable_const _)
  have il (n : ℕ) : Integrable (fun ζ => Real.log (w ζ + e n)) m := by
    refine ((iw n).add (integrable_const |Real.log (e n)|)).mono'
      (Real.measurable_log.comp_aemeasurable (iw n).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
      (ae_of_all _ fun ζ => ?_)
    have a1 := Real.log_le_log (e0 n) (show e n ≤ w ζ + e n by linarith [h0 ζ])
    have a2 := Real.log_le_self (show 0 ≤ w ζ + e n by linarith [h0 ζ, e0 n])
    have a3 := neg_abs_le (Real.log (e n))
    have a4 := abs_nonneg (Real.log (e n))
    rw [Real.norm_eq_abs, abs_le, Pi.add_apply]
    constructor <;> linarith [h0 ζ, e0 n]
  -- by Step 2 the integrals of `ln (w + ε)` are bounded below
  have low (n : ℕ) : Real.log (d (wm w)) ≤ ∫ ζ, Real.log (w ζ + e n) ∂m := by
    rw [Real.log_le_iff_le_exp dp]
    have := fin (iw n)
    have le : wm w ≤ wm fun ζ => w ζ + e n := withDensity_mono (ae_of_all _ fun ζ =>
      ENNReal.ofReal_le_ofReal (by linarith [e0 n]))
    exact (Singular.d_mono le).trans (step2 (fun ζ => by linarith [h0 ζ, e0 n]) (iw n)
      (ae_of_all _ fun ζ => by linarith [h0 ζ, e0 n]) (il n))
  -- monotone convergence for `w + 1 - ln (w + ε)`
  let g : ℕ → Circle → ℝ := fun n ζ => (w ζ + 1) - Real.log (w ζ + e n)
  have g0 : ∀ n ζ, 0 ≤ g n ζ := fun n ζ => by
    have := Real.log_le_self (show 0 ≤ w ζ + e n by linarith [h0 ζ, e0 n])
    simp only [g]; linarith [e1 n]
  have ig (n : ℕ) : Integrable (g n) m := (hw.add (integrable_const 1)).sub (il n)
  let G : Circle → ℝ≥0∞ := fun ζ => if w ζ = 0 then ∞ else ENNReal.ofReal ((w ζ + 1) - Real.log (w ζ))
  have te : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have lim : ∀ ζ, Tendsto (fun n => ENNReal.ofReal (g n ζ)) atTop (𝓝 (G ζ)) := by
    intro ζ
    by_cases h : w ζ = 0
    · simp only [G, g, h, ite_true, zero_add]
      refine ENNReal.tendsto_ofReal_atTop.comp ?_
      have : Tendsto (fun n => Real.log (e n)) atTop atBot :=
        Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨te, Eventually.of_forall e0⟩)
      simpa [sub_eq_add_neg] using tendsto_atTop_add_const_left _ 1 (tendsto_neg_atBot_atTop.comp this)
    · simp only [G, ite_eq_right h]
      refine ENNReal.tendsto_ofReal (tendsto_const_nhds.sub ?_)
      have := (Real.continuousAt_log h).tendsto.comp (by simpa using te.const_add (w ζ) :
        Tendsto (fun n => w ζ + e n) atTop (𝓝 (w ζ)))
      exact this
  have mono : ∀ ζ, Monotone fun n => ENNReal.ofReal (g n ζ) := by
    intro ζ a b ab
    refine ENNReal.ofReal_le_ofReal (sub_le_sub_left (Real.log_le_log (by linarith [h0 ζ, e0 b]) ?_) _)
    have : e b ≤ e a := by simp only [e]; gcongr
    linarith
  have conv := lintegral_tendsto_of_tendsto_of_monotone
    (fun n => (ig n).aestronglyMeasurable.aemeasurable.ennreal_ofReal) (ae_of_all m mono) (ae_of_all m lim)
  have bound : ∫⁻ ζ, G ζ ∂m ≤ ENNReal.ofReal (∫ ζ, (w ζ + 1) ∂m - Real.log (d (wm w))) := by
    refine le_of_tendsto' conv fun n => ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (ig n) (ae_of_all _ (g0 n))]
    refine ENNReal.ofReal_le_ofReal ?_
    have : ∫ ζ, g n ζ ∂m = _ := integral_sub (hw.add (integrable_const 1)) (il n)
    rw [this]
    linarith [low n]
  have mG : AEMeasurable G m :=
    aemeasurable_of_tendsto_metrizable_ae atTop
      (fun n => (ig n).aestronglyMeasurable.aemeasurable.ennreal_ofReal) (ae_of_all _ lim)
  have Gf := ae_lt_top' mG (bound.trans_lt ENNReal.ofReal_lt_top).ne
  have pos : ∀ᵐ ζ ∂m, 0 < w ζ := Gf.mono fun ζ h => lt_of_le_of_ne (h0 ζ) fun k => by
    simp [G, ← k] at h
  refine ⟨pos, ?_⟩
  have ml : AEStronglyMeasurable (fun ζ => Real.log (w ζ)) m :=
    (Real.measurable_log.comp_aemeasurable hw.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  have iG : Integrable (fun ζ => (w ζ + 1) - Real.log (w ζ)) m := by
    refine ⟨(hw.add (integrable_const 1)).aestronglyMeasurable.sub ml, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ζ => by
      have := Real.log_le_self (h0 ζ); simp only [Pi.zero_apply]; linarith)]
    refine lt_of_le_of_lt (lintegral_mono_ae (pos.mono fun ζ h => ?_)) (bound.trans_lt ENNReal.ofReal_lt_top)
    simp only [G, ite_eq_right h.ne']; exact le_rfl
  refine ((hw.add (integrable_const 1)).sub iG).congr (ae_of_all _ fun ζ => ?_)
  simp

/-- ana.hardy.szego.proof. The measure is `dμ = w dm + dσ` with `w ≥ 0` integrable and `σ`
concentrated on a null set of `m`. As `Real.log 0 = 0`, the condition that `ln w` is integrable is
written as `w > 0` almost everywhere and `log w` integrable. -/
theorem szego (μ σ : Measure Circle) [IsFiniteMeasure μ] (w : Circle → ℝ) (h0 : ∀ ζ, 0 ≤ w ζ)
    (hw : Integrable w m) (hσ : σ ⟂ₘ m) (hμ : μ = m.withDensity (fun ζ => ENNReal.ofReal (w ζ)) + σ) :
    ((∀ᵐ ζ ∂m, 0 < w ζ) ∧ Integrable (fun ζ => Real.log (w ζ)) m →
      ⨅ p : {p : ℂ[X] // p.eval 0 = 1}, ∫ ζ : Circle, ‖p.1.eval (ζ : ℂ)‖ ^ 2 ∂μ =
        Real.exp (∫ ζ, Real.log (w ζ) ∂m)) ∧
    (¬ ((∀ᵐ ζ ∂m, 0 < w ζ) ∧ Integrable (fun ζ => Real.log (w ζ)) m) →
      ⨅ p : {p : ℂ[X] // p.eval 0 = 1}, ∫ ζ : Circle, ‖p.1.eval (ζ : ℂ)‖ ^ 2 ∂μ = 0) := by
  have s : d μ = d (wm w) := Singular.singular hμ hσ
  change (_ → d μ = _) ∧ (_ → d μ = 0)
  rw [s]
  exact ⟨fun ⟨pos, hl⟩ => le_antisymm (step2 h0 hw pos hl) (step1 h0 hw pos hl), step3 h0 hw⟩

end
end Arche.Lessons.HardySpaces.Szego

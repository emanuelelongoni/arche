import Mathlib

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace Arche.Lessons.Astra.ProbEvidence1.Asymptotic
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {I : ℝ}

omit [IsProbabilityMeasure P] in
/-- Divide by the approximate slope only on the good event. There is no
need to select the slope measurably. -/
private lemma negligible (hI : 0 < I) (W H : ℕ → Ω → ℝ)
    (tail : ∀ M : ℝ, 0 < M → ∀ᶠ n in atTop, P {w | M ≤ |W n w|} ≤ ENNReal.ofReal (I/M^2))
    (ha : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => P {w | ¬ ∃ c : ℝ, |c - I| < ε ∧
      W n w = H n w * c}) atTop (𝓝 0)) :
    TendstoInMeasure P (H - fun n w => W n w / I) atTop 0 := by
  rw [tendstoInMeasure_iff_norm]
  intro η hη
  refine tendsto_order.2 ⟨fun a ha => (not_lt_of_ge bot_le ha).elim, fun κ hκ => ?_⟩
  have ht : Tendsto (fun m : ℝ => I/m^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
  have ht' : Tendsto (fun m : ℝ => ENNReal.ofReal (I/m^2)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp ht
  obtain ⟨M, hm, hk⟩ := ((eventually_gt_atTop (0 : ℝ)).and (ht'.eventually (gt_mem_nhds hκ))).exists
  have inv : ContinuousAt (fun c : ℝ => c⁻¹) I := continuousAt_inv₀ hI.ne'
  obtain ⟨δ, hd, hc⟩ := Metric.continuousAt_iff.mp inv (η/M) (by positivity)
  have he := (tendsto_const_nhds (x := ENNReal.ofReal (I/M^2))).add
    (ha (min δ I) (lt_min hd hI))
  rw [add_zero] at he
  filter_upwards [tail M hm, he.eventually (gt_mem_nhds hk)] with n hn hn'
  refine lt_of_le_of_lt ?_ hn'
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans (add_le_add_left hn _))
  intro w hw
  change η ≤ ‖H n w - W n w / I - (0 : ℝ)‖ at hw
  rw [sub_zero, Real.norm_eq_abs] at hw
  by_cases h : M ≤ |W n w|
  · exact Or.inl h
  refine Or.inr ?_
  rintro ⟨c, hci, eq⟩
  have hcz : c ≠ 0 := by
    have := (abs_lt.mp (lt_min_iff.mp hci).2).1
    linarith
  have hdiff : |c⁻¹ - I⁻¹| < η/M := by
    simpa [Real.dist_eq] using hc (x := c) (by simpa [Real.dist_eq] using (lt_min_iff.mp hci).1)
  have hrep : H n w - W n w / I = W n w * (c⁻¹ - I⁻¹) := by
    rw [mul_sub, ← div_eq_mul_inv, ← div_eq_mul_inv, eq, mul_div_cancel_right₀ _ hcz]
  rw [hrep, abs_mul] at hw
  exact (not_lt_of_ge hw) (calc
    _ ≤ M * |c⁻¹ - I⁻¹| := mul_le_mul_of_nonneg_right (le_of_not_ge h) (abs_nonneg _)
    _ < M * (η/M) := mul_lt_mul_of_pos_left hdiff hm
    _ = η := mul_div_cancel₀ _ hm.ne')

theorem asymptotic (hI : 0 < I) (Y H : ℕ → Ω → ℝ)
    (my : ∀ i, Measurable (Y i)) (mh : ∀ i, Measurable (H i))
    (hi : iIndepFun Y P) (hd : ∀ i, IdentDistrib (Y i) (Y 0) P P)
    (hy : Integrable (fun w => Y 0 w ^ 2) P) (h0 : ∫ w, Y 0 w ∂P = 0)
    (h2 : ∫ w, Y 0 w ^ 2 ∂P = I)
    (ha : ∀ ε : ℝ, 0 < ε → Tendsto (fun (n : ℕ) => P {w | ¬ ∃ c : ℝ, |c - I| < ε ∧
      (Real.sqrt n)⁻¹ * (∑ i ∈ Finset.range n, Y i w) = H n w * c}) atTop (𝓝 0)) :
    TendstoInDistribution H atTop id (fun _ => P) (gaussianReal 0 (1 / I).toNNReal) := by
  let W := fun (n : ℕ) (w : Ω) => (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, Y i w
  have lp : MemLp (Y 0) 2 P := (memLp_two_iff_integrable_sq (my 0).aestronglyMeasurable).2 hy
  have lpi (i : ℕ) := (hd i).memLp_iff.mpr lp
  have hv : variance (Y 0) P = I := by
    rw [variance_eq_integral (my 0).aemeasurable, h0]
    simpa using h2
  have tail (M : ℝ) (hm : 0 < M) :
      ∀ᶠ n in atTop, P {w | M ≤ |W n w|} ≤ ENNReal.ofReal (I/M^2) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hnr : 0 < (n : ℝ) := by exact_mod_cast hn
    have lpw : MemLp (W n) 2 P :=
      (memLp_finsetSum (Finset.range n) fun i _ => lpi i).const_mul _
    have mw : ∫ w, W n w ∂P = 0 := by
      unfold W
      rw [integral_const_mul, integral_finsetSum _ fun i _ => (lpi i).integrable (by norm_num)]
      simp [fun i => (hd i).integral_eq.trans h0]
    have vw : variance (W n) P = I := by
      have es : (fun w => ∑ i ∈ Finset.range n, Y i w) = ∑ i ∈ Finset.range n, Y i := by
        ext w; simp
      unfold W
      rw [variance_const_mul, es, IndepFun.variance_sum (fun i _ => lpi i)
        (fun i _ j _ hij => hi.indepFun hij)]
      simp [fun i => (hd i).variance_eq.trans hv, inv_pow, Real.sq_sqrt hnr.le, hnr.ne']
    simpa only [mw, vw, sub_zero] using meas_ge_le_variance_div_sq lpw hm
  have law : HasLaw (fun x : ℝ => I*x) (gaussianReal 0 (variance (Y 0) P).toNNReal)
      (gaussianReal 0 (1/I).toNNReal) := by
    refine ⟨by fun_prop, ?_⟩
    rw [gaussianReal_map_const_mul, mul_zero, hv]
    congr 1
    rw [← NNReal.coe_inj, NNReal.coe_mul, Real.coe_toNNReal (1/I) (show 0 ≤ 1 / I by positivity),
      Real.coe_toNNReal I hI.le]
    change (I : ℝ) ^ 2 * (1/I) = I
    field_simp
  have clt : TendstoInDistribution W atTop (fun x : ℝ => I*x) (fun _ => P)
      (gaussianReal 0 (1/I).toNNReal) := by
    simpa only [h0, mul_zero, sub_zero, W] using
      tendstoInDistribution_inv_sqrt_mul_sum_sub law lp hi hd
  have scaled : TendstoInDistribution (fun n w => W n w / I) atTop id (fun _ => P)
      (gaussianReal 0 (1/I).toNNReal) := by
    simpa only [Function.comp_def, mul_div_cancel_left₀ _ hI.ne'] using!
      clt.continuous_comp (g := fun x => x/I) (by fun_prop)
  exact tendstoInDistribution_of_tendstoInMeasure_sub H id scaled (negligible hI W H tail ha)
    (fun i => (mh i).aemeasurable)

end Arche.Lessons.Astra.ProbEvidence1.Asymptotic

import Arche.Lessons.Astra.ProbLine1.Laws
import Arche.Lessons.Astra.ProbLine1.Chi

open MeasureTheory ProbabilityTheory Set Filter Topology Real

namespace Arche.Lessons.Astra.ProbLine1.Tails
open Shared
noncomputable section

local instance chiProb (k : ℕ) : IsProbabilityMeasure (chi k) := by
  unfold chi
  apply (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr; infer_instance

local instance studentProb (k : ℕ) : IsProbabilityMeasure (student k) := by
  unfold student
  apply (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr; infer_instance

/-- Normal central probability at the given squared scale. -/
def G (c q : ℝ) := (gaussianReal 0 1).real {z | |z| ≤ c * √q}
private def F (x : ℝ) := ∫ t in (0 : ℝ)..x, gaussianPDFReal 0 1 t
private lemma pdf_cont : Continuous (gaussianPDFReal 0 1) := by
  unfold gaussianPDFReal
  fun_prop

private lemma dF (x : ℝ) : HasDerivAt F (gaussianPDFReal 0 1 x) x :=
  intervalIntegral.integral_hasDerivAt_right (pdf_cont.intervalIntegrable _ _)
    pdf_cont.aestronglyMeasurable.stronglyMeasurableAtFilter pdf_cont.continuousAt

variable {c : ℝ}

private lemma formula (hc : 0 < c) : G c = fun q => F (c * √q) - F (-(c * √q)) := by
  funext q
  have he : {z : ℝ | |z| ≤ c * √q} = Icc (-(c * √q)) (c * √q) :=
    by ext z; simp only [mem_ofPred_eq, mem_Icc, abs_le]
  have hh : -(c * √q) ≤ c * √q := neg_le_self (by positivity)
  rw [G, he, measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _)),
    F, F, intervalIntegral.integral_interval_sub_left
      (pdf_cont.intervalIntegrable _ _) (pdf_cont.intervalIntegrable _ _),
    intervalIntegral.integral_of_le hh, integral_Icc_eq_integral_Ioc]

lemma continuous_G (hc : 0 < c) : Continuous (G c) := by
  have h : Continuous F := continuous_iff_continuousAt.mpr fun x => (dF x).continuousAt
  rw [formula hc]
  fun_prop

lemma bound (c q : ℝ) : ‖G c q‖ ≤ 1 := by
  rw [G, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
  exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ

def D (c q : ℝ) := c / √(2 * π * q) * exp (-(c^2 * q) / 2)

lemma derivative (hc : 0 < c) {q : ℝ} (hq : 0 < q) :
    HasDerivAt (G c) (D c q) q := by
  have d := (Real.hasDerivAt_sqrt hq.ne').const_mul c
  rw [formula hc]
  convert ((dF _).comp q d).sub ((dF _).comp q d.neg) using 1
  all_goals try rfl
  simp only [D, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, Pi.neg_apply, neg_sq, mul_pow,
    Real.sq_sqrt hq.le, Real.sqrt_mul (show 0 ≤ 2 * π by positivity)]
  ring

lemma decreasing (hc : 0 < c) {u v : ℝ} (hu : 0 < u) (huv : u < v) :
    D c v < D c u := by
  unfold D
  have hv := hu.trans huv
  refine lt_of_lt_of_le (mul_lt_mul_of_pos_right (div_lt_div_of_pos_left hc
    (show 0 < √(2 * π * u) by positivity)
    (Real.sqrt_lt_sqrt (by positivity) (mul_lt_mul_of_pos_left huv (by positivity))))
    (exp_pos _)) ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  gcongr

/-- Strict supporting line at squared scale one, by the mean value theorem. -/
lemma tangent (hc : 0 < c) {q : ℝ} (hq : 0 ≤ q) (hne : q ≠ 1) :
    G c q < G c 1 + D c 1 * (q - 1) := by
  rcases hne.lt_or_gt with h | h
  · obtain ⟨x,hx,e⟩ := exists_hasDerivAt_eq_slope (G c) (D c) h (continuous_G hc).continuousOn
      (fun _ hy => derivative hc (hq.trans_lt hy.1))
    have r := decreasing hc (hq.trans_lt hx.1) hx.2
    rw [e, lt_div_iff₀ (sub_pos.mpr h)] at r
    linarith
  · obtain ⟨x,hx,e⟩ := exists_hasDerivAt_eq_slope (G c) (D c) h (continuous_G hc).continuousOn
      (fun _ hy => derivative hc (zero_lt_one.trans hy.1))
    have r := decreasing hc zero_lt_one hx.1
    rw [e, div_lt_iff₀ (sub_pos.mpr h)] at r
    linarith

/-- Integrate the normal central probabilities against the law of Q. -/
lemma average {k : ℕ} (hk : 0 < k) (c : ℝ) :
    (student k).real {t | |t| ≤ c} = ∫ q, G c (q / k) ∂chi k := by
  let A := {z : ℝ × ℝ | |z.1 / √(z.2 / k)| ≤ c}
  have ma : MeasurableSet A := by unfold A; measurability
  rw [student, map_measureReal_apply (by fun_prop) (by measurability)]
  change ((gaussianReal 0 1).prod (chi k)).real A = _
  rw [← integral_indicator_one ma, integral_prod_symm _ (Integrable.indicator (integrable_const (1 : ℝ)) ma : Integrable (A.indicator (1 : ℝ × ℝ → ℝ)) ((gaussianReal 0 1).prod (chi k)))]
  apply integral_congr_ae
  filter_upwards [Laws.chiPos hk] with q hq
  have he : (fun z => A.indicator (1 : ℝ × ℝ → ℝ) (z,q)) =
      {z : ℝ | |z| ≤ c * √(q / k)}.indicator 1 := by
    funext z
    have hp : 0 < √(q / k) := by positivity
    simp only [A, Set.indicator, mem_ofPred_eq, Pi.one_apply, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  rw [he, integral_indicator_one (by measurability), G]

private lemma tail (μ : Measure ℝ) [IsProbabilityMeasure μ] (c : ℝ) :
    μ.real {t | c < |t|} = 1 - μ.real {t | |t| ≤ c} := by
  rw [← probReal_compl_eq_one_sub (by measurability)]
  congr 1
  ext
  simp

private lemma standard (c : ℝ) :
    (gaussianReal 0 1).real {t | c < |t|} = 1 - G c 1 := by
  rw [tail]
  simp [G]

private lemma comparison (k : ℕ) (hk : 0 < k) (c : ℝ) (hc : 0 < c)
    (hd : chi k = gammaMeasure ((k:ℝ)/2) (1/2))
    (hm : (∫ q, q ∂chi k) = k) (hi : Integrable id (chi k)) :
    (gaussianReal 0 1).real {z | c < |z|} < (student k).real {z | c < |z|} := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  let f := fun q : ℝ => G c (q / k)
  let g := fun q : ℝ => G c 1 + D c 1 * (q / k - 1)
  have hdiv : Integrable (fun q : ℝ => q / k - 1) (chi k) :=
    (hi.div_const (k : ℝ)).sub (integrable_const _)
  have hg : Integrable g (chi k) := (integrable_const _).add (hdiv.const_mul _)
  have hf : Integrable f (chi k) := by
    apply (integrable_const (1 : ℝ)).mono'
    · exact ((continuous_G hc).comp (continuous_id.div_const _)).aestronglyMeasurable
    · exact ae_of_all _ fun q => bound _ _
  have hn : NullSingletonClass (chi k) := by rw [hd,gammaMeasure]; infer_instance
  have hlt : ∀ᵐ q ∂chi k, f q < g q := by
    filter_upwards [Laws.chiPos hk, (chi k).ae_ne k] with q hp hne
    exact tangent hc (div_pos hp hk').le (mt (div_eq_one_iff_eq hk'.ne').mp hne)
  have hle : f ≤ᵐ[chi k] g := hlt.mono fun _ h => h.le
  have hstrict : (∫ q, f q ∂chi k) < ∫ q, g q ∂chi k := by
    apply lt_of_le_of_ne (integral_mono_ae hf hg hle)
    intro he
    obtain ⟨_,h,e⟩ := (hlt.and ((integral_eq_iff_of_ae_le hf hg hle).mp he)).exists
    exact h.ne e
  have eg : (∫ q, g q ∂chi k) = G c 1 := by
    unfold g
    rw [integral_add (integrable_const _) (hdiv.const_mul _), integral_const_mul,
      integral_sub (show Integrable (fun q : ℝ => q / k) (chi k) from hi.div_const _) (integrable_const _), integral_div, hm]
    simp [div_self hk'.ne']
  rw [standard, tail, average hk, sub_lt_sub_iff_left]
  exact hstrict.trans_eq eg

private def seqLaw := Measure.infinitePi (fun _ : ℕ => gaussianReal 0 1)
local instance seqProb : IsProbabilityMeasure seqLaw := by unfold seqLaw; infer_instance

private def Q (k : ℕ) (ω : ℕ → ℝ) := ∑ i ∈ Finset.range k, (ω i)^2

private lemma qLaw (k : ℕ)
    (hiid : chi k = (Measure.pi (fun _ : Fin k => gaussianReal 0 1)).map
      (fun z => ∑ i, (z i)^2)) :
    HasLaw (Q k) (chi k) seqLaw := by
  have hi : iIndepFun (fun i (ω : ℕ → ℝ) => ω i) seqLaw :=
    iIndepFun_infinitePi (P := fun _ : ℕ => gaussianReal 0 1) (X := fun _ => id)
      (fun _ => measurable_id)
  have he (i : Fin k) : HasLaw (fun ω : ℕ → ℝ => ω i) (gaussianReal 0 1) seqLaw :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => gaussianReal 0 1) i.val).hasLaw
  have hj : iIndepFun (fun (i : Fin k) (ω : ℕ → ℝ) => ω i) seqLaw :=
    hi.precomp Fin.val_injective
  have h := hj.hasLaw_pi he
  rw [hiid]
  have hh := (hasLaw_map (show AEMeasurable (fun z : Fin k → ℝ => ∑ i, (z i)^2)
    (Measure.pi (fun _ => gaussianReal 0 1)) by exact (show Measurable (fun z : Fin k → ℝ => ∑ i, (z i)^2) by fun_prop).aemeasurable)).fun_comp h
  convert hh using 1
  funext ω
  exact (Fin.sum_univ_eq_sum_range (fun i => (ω i)^2) k).symm

/-- All sample lengths on one probability space, with the same standard
normals retained when a new square is appended. -/
private lemma strong : ∀ᵐ ω ∂seqLaw, Tendsto (fun n => Q n ω / n) atTop (𝓝 1) := by
  let X := fun i (ω : ℕ → ℝ) => (ω i)^2
  have hi : iIndepFun X seqLaw :=
    iIndepFun_infinitePi (P := fun _ : ℕ => gaussianReal 0 1) (X := fun _ x => x^2)
      (by fun_prop)
  have he (i : ℕ) : HasLaw (X i) ((gaussianReal 0 1).map (fun x => x^2)) seqLaw :=
    (hasLaw_map (show Measurable (fun x : ℝ => x^2) by fun_prop).aemeasurable).fun_comp
      (measurePreserving_eval_infinitePi (fun _ : ℕ => gaussianReal 0 1) i).hasLaw
  have hint : Integrable (X 0) seqLaw :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => gaussianReal 0 1) 0).hasLaw.integrable_comp
      (IsGaussian.memLp_two_id (μ := gaussianReal 0 1)).integrable_sq
  have hm : (∫ ω, X 0 ω ∂seqLaw) = 1 := by
    rw [(he 0).integral_eq, integral_map (by fun_prop) (by fun_prop)]
    have e := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id'.aemeasurable] at e
    simpa using e
  have h := strong_law_ae_real X hint (fun _ _ h => hi.indepFun h)
    (fun i => (he i).identDistrib (he 0))
  rw [hm] at h
  exact h

private lemma convergence (c : ℝ) (hc : 0 < c)
    (hiid : ∀ k, chi k = (Measure.pi (fun _ : Fin k => gaussianReal 0 1)).map
      (fun z => ∑ i, (z i)^2)) :
    Tendsto (fun k => (student k).real {z | c < |z|}) atTop
      (𝓝 ((gaussianReal 0 1).real {z | c < |z|})) := by
  let f (k : ℕ) (ω : ℕ → ℝ) := G c (Q k ω / k)
  have conv (k : ℕ) : Continuous (f k) := by
    unfold f
    apply (continuous_G hc).comp
    unfold Q
    fun_prop
  have t : Tendsto (fun k => ∫ ω, f k ω ∂seqLaw) atTop
      (𝓝 (∫ _ : ℕ → ℝ, G c 1 ∂seqLaw)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun k => (conv k).aestronglyMeasurable) (integrable_const _)
      (fun _ => ae_of_all _ fun _ => bound _ _) ?_
    filter_upwards [strong] with ω h
    exact ((continuous_G hc).tendsto 1).comp h
  simp only [integral_const,probReal_univ,one_smul] at t
  rw [standard]
  refine (tendsto_const_nhds.sub t).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  rw [tail,average hk]
  have m : AEStronglyMeasurable (fun q : ℝ => G c (q / k)) (chi k) :=
    ((continuous_G hc).comp (continuous_id.div_const _)).aestronglyMeasurable
  exact congrArg (fun x => 1 - x) ((qLaw k (hiid k)).integral_comp m)

/-- Part (b). A strict loss of central mass for each finite positive k. -/
theorem strict (k : ℕ) (hk : 0 < k) (c : ℝ) (hc : 0 < c) :
    (gaussianReal 0 1).real {z | c < |z|} < (student k).real {z | c < |z|} :=
  comparison k hk c hc (Chi.density k hk) (Chi.mean k) (Chi.integrable k)

/-- Part (c). The excess tail probability vanishes as the degrees of freedom grow. -/
theorem limit (c : ℝ) (hc : 0 < c) :
    Tendsto (fun k => (student k).real {z | c < |z|}) atTop
      (𝓝 ((gaussianReal 0 1).real {z | c < |z|})) :=
  convergence c hc Chi.iid

end
end Arche.Lessons.Astra.ProbLine1.Tails

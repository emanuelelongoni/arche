import Mathlib

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace Arche.Lessons.Astra.AnaIntegrateAnalysis1.Vitali

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {F : ℕ → X → ℂ} {f : X → ℂ}

def tail (μ : Measure X) (f : X → ℂ) (M : ℝ) :=
  ∫ x in {x | M < ‖f x‖}, ‖f x‖ ∂μ

def Small (μ : Measure X) (F : ℕ → X → ℂ) :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, ∀ n, tail μ (F n) M < ε

lemma energy (hf : Integrable f μ) :
    eLpNorm f 1 μ = ENNReal.ofReal (∫ x, ‖f x‖ ∂μ) := by
  rw [eLpNorm_one_eq_lintegral_eNorm hf.1, ofReal_integral_norm_eq_lintegral_eNorm hf]

lemma decrease (hf : Integrable f μ) {M N : ℝ} (h : M ≤ N) : tail μ f N ≤ tail μ f M :=
  setIntegral_mono_set hf.norm.integrableOn (Eventually.of_forall fun _ => norm_nonneg _)
    (Eventually.of_forall fun _ hx => lt_of_le_of_lt h hx)

lemma tail_meas (hf : Integrable f μ) (M : ℝ) : NullMeasurableSet {x | M < ‖f x‖} μ :=
  aestronglyMeasurable_const.nullMeasurableSet_lt hf.norm.1

variable [IsFiniteMeasure μ]

lemma finite_limit (hF : ∀ n, Integrable (F n) μ) (hf : Measurable f)
    (h : TendstoInMeasure μ F atTop f) (small : Small μ F) : Integrable f μ := by
  obtain ⟨m, hm⟩ := small 1 one_pos
  let M := max m 0
  have pos : 0 ≤ M := le_max_right _ _
  have bound (n : ℕ) : (∫ x, ‖F n x‖ ∂μ) ≤ 1 + μ.real univ * M := by
    let A := {x | M < ‖F n x‖}
    have ms := tail_meas (hF n) M
    rw [← integral_add_compl₀ ms (hF n).norm]
    apply add_le_add ((decrease (hF n) (le_max_left m 0)).trans (hm n).le)
    calc
      _ ≤ ∫ _ in Aᶜ, M ∂μ := by
        refine integral_mono_ae (hF n).norm.integrableOn (integrable_const _) ?_
        filter_upwards [ae_restrict_mem₀ ms.compl] with x hx using le_of_not_gt hx
      _ ≤ _ := by
        rw [setIntegral_const,smul_eq_mul]
        exact mul_le_mul_of_nonneg_right (measureReal_mono (subset_univ _)) pos
  obtain ⟨u,_,hu⟩ := h.exists_seq_tendsto_ae
  have b (n : ℕ) : eLpNorm (F (u n)) 1 μ ≤ ENNReal.ofReal (1 + μ.real univ * M) := by
    rw [energy (hF _)]
    exact ENNReal.ofReal_le_ofReal (bound _)
  have lim := Lp.eLpNorm_le_of_ae_tendsto (f := F ∘ u) (Eventually.of_forall b)
    (fun n => (hF _).1) hf.aestronglyMeasurable hu
  exact memLp_one_iff_integrable.mp ((memLp_iff_eLpNorm_of_ne_zero one_ne_zero).mpr (lim.trans_lt ENNReal.ofReal_lt_top))

omit [IsFiniteMeasure μ] in
/-- Small sets for the limit and the finite initial segment, then Markov for the tail. -/
lemma necessary (hF : ∀ n, Integrable (F n) μ) (hf : Integrable f μ)
    (h : Tendsto (fun n => ∫ x, ‖F n x - f x‖ ∂μ) atTop (𝓝 0)) : Small μ F := by
  have lp : Tendsto (fun n => eLpNorm (F n - f) 1 μ) atTop (𝓝 0) := by
    simp only [fun n => energy ((hF n).sub hf), Pi.sub_apply]
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp h
  have ui := unifIntegrable_of_tendsto_Lp le_rfl ENNReal.one_ne_top
    (fun n => memLp_one_iff_integrable.mpr (hF n)) (memLp_one_iff_integrable.mpr hf) lp
  obtain ⟨C,hC⟩ := h.bddAbove_range
  have full : UniformIntegrable F 1 μ := by
    refine ⟨ui,lt_of_le_of_lt (iSup_le fun n => ?_) (ENNReal.ofReal_lt_top
      (r := C + ∫ x, ‖f x‖ ∂μ))⟩
    rw [energy (hF n)]
    apply ENNReal.ofReal_le_ofReal
    refine le_trans ?_ (add_le_add_left (hC (mem_range_self n)) _)
    change _ ≤ (∫ x, ‖(F n - f) x‖ ∂μ) + _
    rw [← integral_add ((hF n).sub hf).norm hf.norm]
    exact integral_mono (hF n).norm (((hF n).sub hf).norm.add hf.norm) fun x => by
      simpa using norm_sub_le_norm_sub_add_norm_sub (F n x) (f x) 0
  intro ε he
  obtain ⟨M, hM⟩ := full.spec one_ne_zero ENNReal.one_ne_top (ENNReal.ofReal_pos.mpr (half_pos he))
  refine ⟨M,fun n => ?_⟩
  have m := nullMeasurableSet_le aemeasurable_const (hF n).1.nnNorm.aemeasurable
    (f := fun _ => M)
  have b := hM n
  rw [eLpNorm_indicator_eq_eLpNorm_restrict m,energy (hF n).integrableOn] at b
  refine lt_of_le_of_lt ?_ (half_lt_self he)
  refine le_trans ?_ ((ENNReal.ofReal_le_ofReal_iff (half_pos he).le).mp b)
  exact setIntegral_mono_set (hF n).norm.integrableOn (Eventually.of_forall fun _ => norm_nonneg _)
    (Eventually.of_forall fun x hx => show M ≤ ‖F n x‖₊ from
      (show (M:ℝ) ≤ ‖F n x‖ from le_of_lt hx))

def clip (M : ℝ) (z : ℂ) := if ‖z‖ ≤ M then z else (M/‖z‖) • z

variable {M : ℝ}

lemma clip_bound (hm : 0 < M) (z : ℂ) : ‖clip M z‖ ≤ M := by
  unfold clip
  split
  · assumption
  · rename_i h
    have hz : 0 < ‖z‖ := hm.trans (lt_of_not_ge h)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hm hz),div_mul_cancel₀ _ hz.ne']

lemma residual (_hm : 0 < M) (z : ℂ) (h : M < ‖z‖) :
    z - clip M z = (1-M/‖z‖) • z := by
  rw [clip,ite_eq_right (not_le.mpr h),sub_smul,one_smul]

lemma proj (hm : 0 < M) (z w : ℂ) (hw : ‖w‖ ≤ M) :
    ⟪z-clip M z, w-clip M z⟫ ≤ 0 := by
  by_cases h : ‖z‖ ≤ M
  · simp [clip,h]
  have hz : 0 < ‖z‖ := hm.trans (lt_of_not_ge h)
  rw [residual hm z (lt_of_not_ge h),real_inner_smul_left]
  refine mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ((div_le_one hz).mpr (lt_of_not_ge h).le)) ?_
  rw [inner_sub_right,clip,ite_eq_right h,real_inner_smul_right,real_inner_self_eq_norm_sq,
    show M/‖z‖ * ‖z‖^2 = ‖z‖ * M by field_simp]
  exact sub_nonpos.mpr ((real_inner_le_norm z w).trans (mul_le_mul_of_nonneg_left hw hz.le))

lemma contraction (hm : 0 < M) (z w : ℂ) : ‖clip M z-clip M w‖ ≤ ‖z-w‖ := by
  have a := proj hm z _ (clip_bound hm w)
  have b := proj hm w _ (clip_bound hm z)
  have c := real_inner_le_norm (z-w) (clip M z-clip M w)
  have d := real_inner_self_eq_norm_sq (clip M z-clip M w)
  simp only [inner_sub_left,inner_sub_right] at a b c d
  nlinarith [norm_nonneg (z-w)]

def excess (M : ℝ) (f : X → ℂ) := {x | M < ‖f x‖}.indicator (fun x => ‖f x‖)

omit [MeasurableSpace X] in
lemma error (hm : 0 < M) (f : X → ℂ) (x : X) :
    ‖f x - clip M (f x)‖ ≤ excess M f x := by
  unfold excess
  by_cases h : M < ‖f x‖
  · have hx := hm.trans h
    rw [indicator_of_mem h,residual hm _ h,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr ((div_le_one hx).mpr h.le)),sub_mul,one_mul,
      div_mul_cancel₀ _ hx.ne']
    linarith
  · simp [h,clip,le_of_not_gt h]

lemma estimate (hm : 0 < M) {δ : ℝ} (hd : 0 < δ) {g : X → ℂ}
    (hg : Integrable g μ) (hf : Integrable f μ) :
    (∫ x, ‖g x - f x‖ ∂μ) ≤ tail μ g M + tail μ f M + μ.real univ * δ +
      μ.real {x | δ ≤ ‖g x - f x‖} * (2*M) := by
  let S := {x | δ ≤ ‖g x - f x‖}
  have ms : NullMeasurableSet S μ := aestronglyMeasurable_const.nullMeasurableSet_le (hg.sub hf).norm.1
  have i : Integrable (excess M g) μ := hg.norm.integrableOn.integrable_indicator₀ (tail_meas hg M)
  have j : Integrable (excess M f) μ := hf.norm.integrableOn.integrable_indicator₀ (tail_meas hf M)
  have k : Integrable (fun _ : X => δ) μ := integrable_const _
  have l : Integrable (S.indicator (fun _ => 2*M)) μ :=
    (integrable_const _).integrableOn.integrable_indicator₀ ms
  calc
    _ ≤ ∫ x, excess M g x + excess M f x + δ + S.indicator (fun _ => 2*M) x ∂μ := by
      refine integral_mono (hg.sub hf).norm (((i.add j).add k).add l) fun x => ?_
      change ‖g x - f x‖ ≤ excess M g x + excess M f x + δ + S.indicator (fun _ => 2*M) x
      have u := norm_sub_le_norm_sub_add_norm_sub (g x) (clip M (g x)) (f x)
      have v := norm_sub_le_norm_sub_add_norm_sub (clip M (g x)) (clip M (f x)) (f x)
      rw [norm_sub_rev (clip M (f x)) (f x)] at v
      have h := error hm g x
      have h' := error hm f x
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx]
        linarith [norm_sub_le (clip M (g x)) (clip M (f x)),clip_bound hm (g x),clip_bound hm (f x)]
      · rw [indicator_of_notMem hx]
        have e : ‖g x-f x‖ < δ := lt_of_not_ge hx
        linarith [contraction hm (g x) (f x)]
    _ = _ := by
      have ij : Integrable (fun x => excess M g x + excess M f x) μ := i.add j
      have ijk : Integrable (fun x => excess M g x + excess M f x + δ) μ := ij.add k
      rw [integral_add ijk l,integral_add ij k,integral_add i j]
      unfold excess tail
      rw [integral_indicator₀ (tail_meas hg M),integral_indicator₀ (tail_meas hf M),
        integral_const,integral_indicator₀ ms,setIntegral_const,smul_eq_mul,smul_eq_mul]

theorem exactly_when (hF : ∀ n, Integrable (F n) μ) (hf : Measurable f)
    (h : TendstoInMeasure μ F atTop f) :
    (Integrable f μ ∧ Tendsto (fun n => ∫ x, ‖F n x - f x‖ ∂μ) atTop (𝓝 0)) ↔ Small μ F := by
  refine ⟨fun a => necessary hF a.1 a.2, fun small => ?_⟩
  have fi := finite_limit hF hf h small
  refine ⟨fi,Metric.tendsto_nhds.mpr fun ε he => ?_⟩
  let δ := ε / (3 + μ.real univ)
  have den : 0 < 3 + μ.real univ := by positivity
  have hd : 0 < δ := div_pos he den
  have budget : δ*(3 + μ.real univ) = ε := div_mul_cancel₀ _ den.ne'
  obtain ⟨a,ha⟩ := small δ hd
  have single : Small μ (fun _ => f) :=
    necessary (fun _ => fi) fi (by simp)
  obtain ⟨b,hb⟩ := single δ hd
  let M := max 1 (max a b)
  have hm : 0 < M := lt_of_lt_of_le one_pos (le_max_left _ _)
  have u := (tendstoInMeasure_iff_measureReal_norm.mp h δ hd).mul_const (2*M)
  rw [zero_mul] at u
  filter_upwards [u.eventually (gt_mem_nhds hd)] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  have v := (decrease (hF n) (show a ≤ M by unfold M; exact le_max_of_le_right (le_max_left _ _))).trans_lt (ha n)
  have w := (decrease fi (show b ≤ M by unfold M; exact le_max_of_le_right (le_max_right _ _))).trans_lt (hb 0)
  exact lt_of_le_of_lt (estimate hm hd (hF n) fi) (by linarith)

end Arche.Lessons.Astra.AnaIntegrateAnalysis1.Vitali

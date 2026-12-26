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

lemma residual (hm : 0 < M) (z : ℂ) (h : M < ‖z‖) :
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

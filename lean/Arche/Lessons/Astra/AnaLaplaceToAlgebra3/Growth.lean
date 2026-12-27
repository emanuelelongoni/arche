import Arche.Lessons.Astra.AnaLaplaceToAlgebra3.Shared

open MeasureTheory Set Filter Real
open scoped Topology
open Arche.Lessons.Astra.AnaLaplaceToAlgebra3.Shared

namespace Arche.Lessons.Astra.AnaLaplaceToAlgebra3.Growth

noncomputable section

def Nice (f : Signal) := ContinuousOn f (Ioi 0) ∧ IntegrableOn f (Ioi 0) ∧
  ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ 1, ‖f t‖ ≤ C

variable {f g : Signal} {a b t : ℝ}

private lemma nice (hf : Moderate a f) (hab : a < b) :
    Nice (fun t => weight (b : ℂ) t * f t) := by
  have hc : Continuous (weight (b : ℂ)) := by unfold weight; fun_prop
  refine ⟨hc.continuousOn.mul hf.2.1, weighted hf (by simpa using hab), ?_⟩
  obtain ⟨C,hC,h⟩ := hf.2.2.2
  refine ⟨C,hC, fun r hr => ?_⟩
  rw [norm_mul, norm_weight, Complex.ofReal_re]
  refine (mul_le_mul_of_nonneg_left (h _ hr) (exp_pos _).le).trans ?_
  rw [mul_left_comm, ← exp_add]
  apply mul_le_of_le_one_right hC
  rw [exp_le_one_iff, ← add_mul]
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)

private def cut (f g : Signal) (t : ℝ) : Signal :=
  (Iio (t/2)).indicator fun s => f (t-s) * g s

private def halfConv (f g : Signal) (t : ℝ) := ∫ s in Ioi (0 : ℝ), cut f g t s

private lemma half_eq (f g : Signal) (ht : 0 < t) :
    halfConv f g t = ∫ s in (0 : ℝ)..t/2, f (t-s)*g s := by
  unfold halfConv cut
  rw [setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, intervalIntegral.integral_of_le
    (by positivity), integral_Ioc_eq_integral_Ioo]

private lemma half_integrable (hf : Nice f) (hg : Nice g) (ht : 0 < t) :
    IntervalIntegrable (fun s => f (t-s)*g s) volume 0 (t/2) := by
  have hc : ContinuousOn (fun s => f (t-s)) (Icc 0 (t/2)) :=
    hf.1.comp (by fun_prop : ContinuousOn (fun s => t-s) _) (fun s hs => by
      rw [mem_Ioi]; linarith [hs.2])
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]
  exact Integrable.bdd_mul (hg.2.1.mono_set Ioc_subset_Ioi_self)
    ((hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs => hM _ (Ioc_subset_Icc_self hs))

private lemma split (hf : Nice f) (hg : Nice g) (ht : 0 < t) :
    conv f g t = halfConv f g t + halfConv g f t := by
  have he : (fun s => g (t-(t-s)) * f (t-s)) = (fun s => f (t-s) * g s) := by
    funext s; rw [sub_sub_cancel, mul_comm]
  have hi := ((half_integrable hg hf ht).comp_sub_left t).symm
  rw [he,sub_zero,show t-t/2 = t/2 by ring] at hi
  have hw := intervalIntegral.integral_comp_sub_left (a := t/2) (b := t)
    (fun s => g (t-s)*f s) t
  rw [he, sub_self, show t-t/2 = t/2 by ring] at hw
  unfold conv
  rw [half_eq f g ht, half_eq g f ht, ← hw, intervalIntegral.integral_add_adjacent_intervals
    (half_integrable hf hg ht) hi, intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo]

private lemma cut_le {C : ℝ} (hC : 0 ≤ C) (h : ∀ r ∈ Icc (t/2) t, ‖f r‖ ≤ C) :
    ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), ‖cut f g t s‖ ≤ C * ‖g s‖ := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  unfold cut
  by_cases hst : s ∈ Iio (t/2)
  · rw [indicator_of_mem hst, norm_mul]
    exact mul_le_mul_of_nonneg_right (h _ ⟨by linarith [mem_Iio.mp hst],
      sub_le_self _ (mem_Ioi.mp hs).le⟩) (norm_nonneg _)
  · rw [indicator_of_notMem hst, norm_zero]; positivity

private lemma half_cont (hf : Nice f) (hg : Nice g) :
    ContinuousOn (halfConv f g) (Ioi 0) := by
  intro t ht
  change 0 < t at ht
  have hc := hf.1.mono (show Icc (t/4) (2*t) ⊆ Ioi 0 from
    fun _ h => lt_of_lt_of_le (by positivity : 0 < t/4) h.1)
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hm : 0 ≤ M := (norm_nonneg _).trans (hM t ⟨by linarith,by linarith⟩)
  have hn : Ioo (t/2) (2*t) ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
  apply ContinuousAt.continuousWithinAt
  refine continuousAt_of_dominated (F := cut f g) ?_ ?_ (hg.2.1.norm.const_mul M) ?_
  · filter_upwards [hn] with u hu
    unfold cut
    rw [aestronglyMeasurable_indicator_iff measurableSet_Iio,
      Measure.restrict_restrict measurableSet_Iio, inter_comm, Ioi_inter_Iio]
    have h := (intervalIntegrable_iff_integrableOn_Ioc_of_le
      (by linarith [hu.1] : 0 ≤ u/2)).mp (half_integrable hf hg (by linarith [hu.1]))
    exact (h.mono_set Ioo_subset_Ioc_self).aestronglyMeasurable
  · filter_upwards [hn] with u hu
    apply cut_le hm
    intro r hr
    exact hM r ⟨by linarith [hu.1,hr.1], hr.2.trans hu.2.le⟩
  · have ha : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ t/2 := by
      simp [ae_iff]
    filter_upwards [ae_restrict_of_ae ha] with s hs
    rcases hs.lt_or_gt with h|h
    · have hp : 0 < t-s := by linarith
      have hcont : ContinuousAt (fun u => f (u-s) * g s) t :=
        ((hf.1.continuousAt (isOpen_Ioi.mem_nhds hp)).comp
          (f := fun u => u-s) (by fun_prop)).mul continuousAt_const
      refine hcont.congr ?_
      filter_upwards [lt_mem_nhds (show 2*s < t by linarith)] with u hu
      exact (indicator_of_mem (show s ∈ Iio (u/2) from by rw [mem_Iio]; linarith)
        (fun s => f (u-s)*g s)).symm
    · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
      filter_upwards [gt_mem_nhds (show t < 2*s by linarith)] with u hu
      exact (indicator_of_notMem (show s ∉ Iio (u/2) from by rw [mem_Iio]; linarith)
        (fun s => f (u-s)*g s)).symm

private lemma half_bound (hf : Nice f) (hg : Nice g) :
    ∃ B : ℝ, ∀ t ≥ 2, ‖halfConv f g t‖ ≤ B := by
  obtain ⟨C,hC,h⟩ := hf.2.2
  refine ⟨∫ s in Ioi (0 : ℝ), C * ‖g s‖, fun t ht => ?_⟩
  exact norm_integral_le_of_norm_le (hg.2.1.norm.const_mul C)
    (cut_le hC (fun r hr => h r (by linarith [hr.1])))

private lemma conv_reg (hf : Nice f) (hg : Nice g) :
    ContinuousOn (conv f g) (Ioi 0) ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ 1, ‖conv f g t‖ ≤ C := by
  have hc : ContinuousOn (conv f g) (Ioi 0) :=
    ((half_cont hf hg).add (half_cont hg hf)).congr (fun _ ht => split hf hg ht)
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc.mono (show Icc (1 : ℝ) 2 ⊆ Ioi 0 from fun _ h => zero_lt_one.trans_le h.1))
  obtain ⟨B,hB⟩ := half_bound hf hg
  obtain ⟨D,hD⟩ := half_bound hg hf
  refine ⟨hc, max M (B+D), le_max_of_le_left ((norm_nonneg _).trans (hM 1 ⟨le_rfl,
    by norm_num⟩)), fun t ht => ?_⟩
  rcases le_total t 2 with h|h
  · exact le_max_of_le_left (hM t ⟨ht,h⟩)
  · rw [split hf hg (by linarith)]
    exact le_max_of_le_right ((norm_add_le _ _).trans (add_le_add (hB t h) (hD t h)))

private lemma weight_conv (f g : Signal) (p : ℂ) :
    conv (fun t => weight p t * f t) (fun t => weight p t * g t) =
      fun t => weight p t * conv f g t := by
  funext t
  unfold conv
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s _
  have h : weight p (t-s) * weight p s = weight p t := by
    unfold weight; rw [← Complex.exp_add, Complex.ofReal_sub]; ring_nf
  dsimp only
  rw [← h]
  ring

theorem growth {a b : ℝ} {f g : Signal} (hf : Moderate a f) (hg : Moderate a g)
    (hab : a < b) (hi : IntegrableOn (fun t => weight (b:ℂ) t * conv f g t) (Ioi 0)) :
    Moderate b (conv f g) := by
  have hr := conv_reg (nice hf hab) (nice hg hab)
  rw [weight_conv] at hr
  have hw : Continuous (fun t => (weight (b:ℂ) t)⁻¹) := by
    unfold weight
    exact Continuous.inv₀ (by fun_prop) (fun _ => Complex.exp_ne_zero _)
  have he : (fun t => (weight (b:ℂ) t)⁻¹ * (weight (b:ℂ) t * conv f g t)) = conv f g := by
    funext t
    exact inv_mul_cancel_left₀ (Complex.exp_ne_zero _) _
  refine ⟨hf.1.trans hab.le, ?_, ?_, ?_⟩
  · exact he ▸ (hw.continuousOn.mul hr.1)
  · obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hw.continuousOn (s := Icc (0 : ℝ) 1))
    have hu := Integrable.bdd_mul (hi.mono_set (show Ioc (0:ℝ) 1 ⊆ Ioi 0 from Ioc_subset_Ioi_self))
      hw.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => hM t (Ioc_subset_Icc_self ht))
    rw [he] at hu
    exact hu
  · obtain ⟨C,hC,h⟩ := hr.2
    refine ⟨C,hC, fun t ht => ?_⟩
    have hn := h t ht
    rw [norm_mul, norm_weight,Complex.ofReal_re,neg_mul,exp_neg, inv_mul_eq_div] at hn
    exact (div_le_iff₀ (exp_pos _)).mp hn

end

end Arche.Lessons.Astra.AnaLaplaceToAlgebra3.Growth

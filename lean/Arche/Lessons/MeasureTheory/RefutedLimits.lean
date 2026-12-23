import Mathlib

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

namespace Arche.Lessons.MeasureTheory.RefutedLimits

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

noncomputable def ray (n : ℕ) := (Ici (n : ℝ)).indicator (fun _ => (1 : ℝ≥0∞))

/-- ana.measure.false-decreasing.witness -/
theorem decreasing :
    (∀ n, Measurable (ray n)) ∧ Antitone ray ∧
    (∀ x, Tendsto (fun n => ray n x) atTop (𝓝 0)) ∧
    (∀ n, (∫⁻ x, ray n x) = ∞) ∧ (∫⁻ _ : ℝ, (0 : ℝ≥0∞)) = 0 := by
  refine ⟨fun _ => measurable_const.indicator measurableSet_Ici, ?_, ?_, ?_, by simp⟩
  · intro i j hij x
    unfold ray
    by_cases h : x ∈ Ici (j : ℝ)
    · rw [indicator_of_mem h, indicator_of_mem (Ici_subset_Ici.mpr (Nat.cast_le.mpr hij) h)]
    · simp [indicator_of_notMem h]
  · intro x
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop x)] with n hn
    exact (indicator_of_notMem (not_le.mpr hn : x ∉ Ici (n : ℝ)) _).symm
  · intro n
    simp [ray, lintegral_indicator measurableSet_Ici, Real.volume_Ici]

/-- ana.measure.false-decreasing.witness, the finite-integral correction. -/
theorem finiteFirst {f : ℕ → X → ℝ≥0∞} {F : X → ℝ≥0∞}
    (hf : ∀ n, Measurable (f n)) (dec : Antitone f)
    (lim : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (F x)))
    (fin : (∫⁻ x, f 0 x ∂μ) ≠ ∞) :
    Tendsto (fun n => ∫⁻ x, f n x ∂μ) atTop (𝓝 (∫⁻ x, F x ∂μ)) := by
  let C := ∫⁻ x, f 0 x ∂μ
  have cap (n) : f n ≤ f 0 := dec (Nat.zero_le n)
  have last : F ≤ f 0 := fun x =>
    le_of_tendsto (lim x) (Eventually.of_forall fun n => cap n x)
  have conv := lintegral_tendsto_of_tendsto_of_monotone
    (μ := μ) (f := fun n x => f 0 x - f n x) (F := fun x => f 0 x - F x)
    (fun n => ((hf 0).sub (hf n)).aemeasurable)
    (Eventually.of_forall fun x i j hij => tsub_le_tsub_left (dec hij x) _)
    (by
      filter_upwards [ae_lt_top (hf 0) fin] with x hx
      exact ENNReal.Tendsto.sub tendsto_const_nhds (lim x) (Or.inl hx.ne))
  have recover (u : X → ℝ≥0∞) (hu : Measurable u) (le : u ≤ f 0) :
      C - (∫⁻ x, f 0 x - u x ∂μ) = ∫⁻ x, u x ∂μ := by
    rw [lintegral_sub' hu.aemeasurable (ne_top_of_le_ne_top fin (lintegral_mono le))
      (Eventually.of_forall le), ENNReal.sub_sub_cancel fin (lintegral_mono le)]
  have t := ENNReal.Tendsto.sub (tendsto_const_nhds (x := C)) conv (Or.inl fin)
  rw [recover F (ENNReal.measurable_of_tendsto hf (tendsto_pi_nhds.mpr lim)) last] at t
  exact t.congr' (Eventually.of_forall fun n => recover _ (hf n) (cap n))

noncomputable def spike (n : ℕ) :=
  (Ioo (0 : ℝ) (1 / (n + 1 : ℝ))).indicator (fun _ => (n + 1 : ℝ))

/-- ana.measure.false-pointwise.witness -/
theorem pointwise :
    (∀ n x, 0 ≤ spike n x) ∧
    (∀ n, IntegrableOn (spike n) (Icc 0 1)) ∧
    (∀ x, Tendsto (fun n => spike n x) atTop (𝓝 0)) ∧
    (∀ n, (∫ x in Icc (0 : ℝ) 1, spike n x) = 1) ∧
    ¬ Tendsto (fun n => ∫ x in Icc (0 : ℝ) 1, spike n x) atTop (𝓝 0) := by
  have mass (n : ℕ) : (∫ x in Icc (0 : ℝ) 1, spike n x) = 1 := by
    have sub : Ioo (0 : ℝ) (1 / (n + 1 : ℝ)) ⊆ Icc 0 1 :=
      fun x hx => ⟨hx.1.le, hx.2.le.trans (one_div_le_one_div_of_le
        (by norm_num : (0 : ℝ) < 1) (by simp) |>.trans (by norm_num))⟩
    unfold spike
    rw [integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul,
      measureReal_def, Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr sub,
      Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal (by positivity)]
    field_simp
  refine ⟨fun n x => indicator_nonneg (fun _ _ => by positivity) x,
    fun n => (integrable_const _).indicator measurableSet_Ioo, ?_, mass, ?_⟩
  · intro x
    apply tendsto_const_nhds.congr'
    by_cases hx : 0 < x
    · filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually
        (gt_mem_nhds hx)] with n hn
      exact (indicator_of_notMem (fun h => hn.not_ge h.2.le :
        x ∉ Ioo 0 (1 / (n + 1 : ℝ))) _).symm
    · exact Eventually.of_forall fun n => (indicator_of_notMem
        (fun h => hx h.1 : x ∉ Ioo 0 (1 / (n + 1 : ℝ))) _).symm
  · simp_rw [mass]
    exact fun h => one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)

noncomputable def block (n : ℕ) :=
  (Icc (n : ℝ) (n + 1 : ℝ)).indicator (fun _ => (1 : ℝ))

/-- ana.measure.false-egorov.witness -/
theorem escaping :
    (∀ n, Measurable (block n)) ∧
    (∀ x, Tendsto (fun n => block n x) atTop (𝓝 0)) ∧
    ∀ B : Set ℝ, TendstoUniformlyOn block (fun _ => 0) atTop Bᶜ → 1 ≤ volume B := by
  refine ⟨fun _ => measurable_const.indicator measurableSet_Icc, ?_, ?_⟩
  · intro x
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop x)] with n hn
    exact (indicator_of_notMem (fun h => hn.not_ge h.1 : x ∉ Icc (n : ℝ) (n+1)) _).symm
  · intro B h
    obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.mp h 1 one_pos).exists
    have sub : Icc (n : ℝ) (n+1) ⊆ B := by
      intro x hx
      by_contra hb
      simpa [block, hx] using hn x hb
    simpa [Real.volume_Icc] using measure_mono (μ := volume) sub

end Arche.Lessons.MeasureTheory.RefutedLimits

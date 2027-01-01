import Arche.Lessons.Astra.AnaMeasureHeatAndGrids1.Shared

/-! The closed-set bound via continuous distance cutoffs. -/

namespace Arche.Lessons.Astra.AnaMeasureHeatAndGrids1.Closed

open Set Metric MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section

variable {X : Type*} [MetricSpace X]

/-- At index zero the cutoff is identically one. Positive indices give the functions of Step 5. -/
def cutoff (F : Set X) (l : ℕ) (x : X) : ℝ := max 0 (1 - l * infDist x F)

theorem continuous_cutoff (F : Set X) (l : ℕ) : Continuous (cutoff F l) :=
  continuous_const.max (continuous_const.sub (continuous_const.mul (continuous_infDist_pt F)))

theorem cutoff_antitone (F : Set X) (x : X) : Antitone fun l => cutoff F l x := by
  intro l m hlm
  exact max_le_max_left 0 (sub_le_sub_left
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlm) infDist_nonneg) 1)

theorem cutoff_norm (F : Set X) (l : ℕ) (x : X) : ‖cutoff F l x‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ cutoff F l x from le_max_left _ _)]
  simpa [cutoff] using cutoff_antitone F x (Nat.zero_le l)

theorem cutoff_one {F : Set X} {x : X} (hx : x ∈ F) (l : ℕ) : cutoff F l x = 1 := by
  simp [cutoff, infDist_zero_of_mem hx]

theorem indicator_le_cutoff (F : Set X) (l : ℕ) : F.indicator 1 ≤ cutoff F l := by
  intro x
  by_cases hx : x ∈ F
  · rw [indicator_of_mem hx, cutoff_one hx]
    exact le_rfl
  · rw [indicator_of_notMem hx]
    exact le_max_left _ _

/-- At positive distance from a closed set the cutoffs are eventually zero. -/
theorem tendsto_cutoff {F : Set X} (hF : IsClosed F) (hne : F.Nonempty) (x : X) :
    Tendsto (fun l => cutoff F l x) atTop (𝓝 (F.indicator 1 x)) := by
  by_cases hx : x ∈ F
  · simp only [indicator_of_mem hx, Pi.one_apply, cutoff_one hx]
    exact tendsto_const_nhds
  · rw [indicator_of_notMem hx]
    have hd := (hF.notMem_iff_infDist_pos hne).mp hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (1 / infDist x F))] with l hl
    exact (max_eq_left (sub_nonpos.mpr ((div_le_iff₀ hd).mp hl))).symm

variable [MeasurableSpace X] [BorelSpace X]

private theorem mass_le_integral (μ : Measure X) [IsProbabilityMeasure μ]
    {F : Set X} (hF : IsClosed F) (l : ℕ) :
    μ F ≤ ENNReal.ofReal (∫ x, cutoff F l x ∂μ) := by
  have hi : Integrable (cutoff F l) μ :=
    (integrable_const (1 : ℝ)).mono' (continuous_cutoff F l).aestronglyMeasurable
      (Eventually.of_forall (cutoff_norm F l))
  have hi' : Integrable (F.indicator (1 : X → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hF.measurableSet
  have h := integral_mono hi' hi (indicator_le_cutoff F l)
  rw [integral_indicator_one hF.measurableSet] at h
  exact (ofReal_measureReal (μ := μ) (s := F)).symm.le.trans (ENNReal.ofReal_le_ofReal h)

private theorem cutoff_integrals (ν : Measure X) [IsProbabilityMeasure ν]
    {F : Set X} (hF : IsClosed F) (hne : F.Nonempty) :
    Tendsto (fun l => ENNReal.ofReal (∫ x, cutoff F l x ∂ν)) atTop (𝓝 (ν F)) := by
  have h := tendsto_integral_of_dominated_convergence (μ := ν) (F := cutoff F)
    (f := F.indicator 1) (fun _ => (1 : ℝ))
    (fun l => (continuous_cutoff F l).aestronglyMeasurable)
    (integrable_const 1) (fun l => Eventually.of_forall (cutoff_norm F l))
    (Eventually.of_forall (tendsto_cutoff hF hne))
  rw [integral_indicator_one hF.measurableSet] at h
  rw [← ofReal_measureReal (μ := ν) (s := F)]
  exact (ENNReal.continuous_ofReal.tendsto _).comp h

/-- Part (b) for any weakly convergent sequence, in particular any such subsequence in (a). -/
theorem bound
    (μ : ℕ → Measure X) (ν : Measure X)
    (hμ : ∀ i, IsProbabilityMeasure (μ i)) (hν : IsProbabilityMeasure ν)
    (hw : Shared.Weak μ ν) (F : Set X) (hF : IsClosed F) :
    limsup (fun i => μ i F) atTop ≤ ν F ∧ ((∀ i, μ i F = 1) → ν F = 1) := by
  have lim : limsup (fun i => μ i F) atTop ≤ ν F := by
    rcases F.eq_empty_or_nonempty with rfl | hne
    · simp [limsup_const]
    refine ge_of_tendsto (cutoff_integrals ν hF hne) (Eventually.of_forall fun l => ?_)
    have hl := (ENNReal.continuous_ofReal.tendsto _).comp
      (hw (cutoff F l) (continuous_cutoff F l))
    exact (limsup_le_limsup (Eventually.of_forall fun i =>
      mass_le_integral (μ i) hF l)).trans_eq hl.limsup_eq
  refine ⟨lim, fun hall => le_antisymm prob_le_one ?_⟩
  simpa only [hall, limsup_const] using lim

end

end Arche.Lessons.Astra.AnaMeasureHeatAndGrids1.Closed

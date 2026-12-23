import Arche.Lessons.Interpolation.HardyLittlewoodSobolev

open MeasureTheory Measure Filter Set
open scoped ENNReal
noncomputable section
namespace Arche.Lessons.Interpolation.FalsePotentialEndpoint
open SharedB

/-- The line as the space of dimension one: a point is given by its coordinate. -/
def coord : Space 1 ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

lemma coord_apply (x : Space 1) : coord x = x 0 := rfl

lemma coord_preserving : MeasurePreserving coord volume volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).trans
    (volume_preserving_funUnique (Fin 1) ℝ)

lemma norm_coord (x y : Space 1) : ‖x - y‖ = |coord x - coord y| := by
  rw [EuclideanSpace.norm_eq, coord_apply, coord_apply]
  simp [Real.sqrt_sq_eq_abs]

/-- The indicator of the unit interval. -/
def f (y : Space 1) : ℂ := (Icc (0 : ℝ) 1).indicator 1 (coord y)

lemma f_meas : Measurable f := (measurable_one.indicator measurableSet_Icc).comp coord.measurable

/-- The norm of `f` is one. -/
lemma f_norm : eLpNorm f 1 volume = 1 := by
  rw [eLpNorm_one_eq_lintegral_eNorm f_meas.aestronglyMeasurable]
  have e : ∀ y, ‖f y‖ₑ = (fun t => (Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ≥0∞) t) (coord y) := by
    intro y
    by_cases h : coord y ∈ Icc (0 : ℝ) 1
    · simp only [f, indicator_of_mem h, Pi.one_apply, eNorm_one]
    · simp only [f, indicator_of_notMem h, eNorm_zero]
  simp only [e]
  rw [coord_preserving.lintegral_comp (measurable_one.indicator measurableSet_Icc),
    lintegral_indicator_one measurableSet_Icc, Real.volume_Icc]
  simp

lemma f_mem : MemLp f 1 volume := by
  rw [memLp_iff_eLpNorm_of_ne_zero one_ne_zero, f_norm]; exact ENNReal.one_lt_top

/-- To the right of the interval the potential is at least `1 / √x`. -/
lemma large {x : Space 1} (hx : 1 < coord x) :
    .ofReal ((coord x) ^ (-(1 / 2) : ℝ)) ≤ ‖potential (1 / 2) f x‖ₑ := by
  set a := coord x with ha
  have pos {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 < a - t := by linarith [ht.2]
  have e : potential (1 / 2) f x = ((∫ t in Icc (0 : ℝ) 1, (a - t) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal, ← integral_indicator measurableSet_Icc,
      ← coord_preserving.integral_comp coord.measurableEmbedding]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [f, norm_coord, ← ha]
    by_cases h : coord y ∈ Icc (0 : ℝ) 1
    · have := pos h
      rw [indicator_of_mem h, indicator_of_mem h, abs_of_pos this, Pi.one_apply, one_div,
        ← Complex.ofReal_inv, ← Real.rpow_neg this.le]
      norm_num
    · rw [indicator_of_notMem h, indicator_of_notMem h, zero_div]
  have ii : IntegrableOn (fun t : ℝ => (a - t) ^ (-(1 / 2) : ℝ)) (Icc 0 1) :=
    ContinuousOn.integrableOn_Icc fun t ht =>
      ((continuousAt_const.sub continuousAt_id).rpow_const (.inl (pos ht).ne')).continuousWithinAt
  have low : a ^ (-(1 / 2) : ℝ) ≤ ∫ t in Icc (0 : ℝ) 1, (a - t) ^ (-(1 / 2) : ℝ) := by
    have := setIntegral_mono_on (integrableOn_const (by simp)) ii measurableSet_Icc
      (f := fun _ : ℝ => a ^ (-(1 / 2) : ℝ)) fun t ht =>
        Real.rpow_le_rpow_of_nonpos (pos ht) (by linarith [ht.1]) (by norm_num)
    simpa using this
  rw [e, ← ofReal_norm, Complex.norm_real]
  exact ENNReal.ofReal_le_ofReal (low.trans (le_abs_self _))

/-- The potential is not in `L ^ 2`. -/
lemma not_square : eLpNorm (potential (1 / 2) f) 2 volume = ∞ := by
  have inf : ∫⁻ t in Ioi (1 : ℝ), .ofReal t⁻¹ = ∞ := by
    by_contra h
    refine not_integrableOn_Ioi_inv (a := 1)
      ⟨measurable_inv.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal ((ae_restrict_mem measurableSet_Ioi).mono fun t ht =>
      inv_nonneg.mpr (zero_le_one.trans (le_of_lt ht)))]
    exact lt_top_iff_ne_top.mpr h
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    (potential_measurable f_meas.aestronglyMeasurable), ENNReal.toReal_ofNat]
  suffices H : ∫⁻ x, ‖potential (1 / 2) f x‖ₑ ^ (2 : ℝ) = ∞ by
    rw [H, ENNReal.top_rpow_of_pos (by norm_num)]
  refine top_le_iff.mp ?_
  rw [← inf, ← lintegral_indicator measurableSet_Ioi, ← coord_preserving.lintegral_comp
    (measurable_inv.ennreal_ofReal.indicator measurableSet_Ioi)]
  refine lintegral_mono fun x => ?_
  by_cases h : coord x ∈ Ioi (1 : ℝ)
  · have x0 : 0 < coord x := zero_lt_one.trans h
    rw [indicator_of_mem h]
    refine le_of_eq_of_le ?_ (ENNReal.rpow_le_rpow (large h) zero_le_two)
    rw [ENNReal.ofReal_rpow_of_pos (by positivity), ← Real.rpow_mul x0.le]
    norm_num [Real.rpow_neg_one]
  · rw [indicator_of_notMem h]; exact zero_le

/-- ana.interpolation.false-potential-endpoint.witness. The claim of
ana.interpolation.false-potential-endpoint fails for `n = 1` and `α = 1/2`: the potential of the
indicator of the unit interval is not in `L ^ 2`, although it is in the weak space. -/
theorem certificate :
    (eLpNorm f 1 volume = 1 ∧
      (∀ x : Space 1, 1 < x 0 → .ofReal (1 / √(x 0)) ≤ ‖potential (1 / 2) f x‖ₑ) ∧
      eLpNorm (potential (1 / 2) f) (.ofReal ((1 : ℕ) / ((1 : ℕ) - 1 / 2))) volume = ∞) ∧
    (¬ ∀ (n : ℕ) (α : ℝ), 0 < α → α < n → ∃ C : NNReal, ∀ g : Space n → ℂ, MemLp g 1 volume →
      eLpNorm (potential α g) (.ofReal (n / (n - α))) volume ≤ C * eLpNorm g 1 volume) ∧
    ∃ C : NNReal, ∀ g : Space 1 → ℂ, MemLp g 1 volume → ∀ t : ℝ, 0 < t →
      volume {x | t < ‖potential (1 / 2) g x‖} ≤
        (C * eLpNorm g 1 volume / .ofReal t) ^ (2 : ℝ) := by
  have two : ENNReal.ofReal ((1 : ℕ) / ((1 : ℕ) - 1 / 2)) = 2 := by norm_num
  refine ⟨⟨f_norm, fun x hx => ?_, by rw [two]; exact not_square⟩, fun h => ?_, ?_⟩
  · refine le_of_eq_of_le ?_ (large hx)
    have : (0 : ℝ) ≤ x 0 := by linarith
    rw [coord_apply, Real.rpow_neg this, Real.sqrt_eq_rpow, one_div]
  · obtain ⟨C, hC⟩ := h 1 (1 / 2) (by norm_num) (by norm_num)
    have := hC f f_mem
    rw [two, not_square, f_norm, mul_one] at this
    exact ENNReal.coe_ne_top (top_le_iff.mp this)
  · obtain ⟨C, hC⟩ := (HardyLittlewoodSobolev.certificate (n := 1) (α := 1 / 2)
      (by norm_num) (by norm_num)).2
    refine ⟨C, fun g hg t ht => ?_⟩
    have := (hC g hg).2 t ht
    rwa [show ((1 : ℕ) : ℝ) / ((1 : ℕ) - 1 / 2) = 2 by norm_num] at this

end Arche.Lessons.Interpolation.FalsePotentialEndpoint


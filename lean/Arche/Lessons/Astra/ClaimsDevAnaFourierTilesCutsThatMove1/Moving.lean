import Mathlib

open MeasureTheory Set FourierTransform
open scoped ENNReal ComplexConjugate

namespace Arche.Lessons.Astra.ClaimsDevAnaFourierTilesCutsThatMove1.Moving

noncomputable section

abbrev Signal := Lp ℂ 2 (volume : Measure ℝ)

/-- The L² Fourier multiplier of the half-open cut, keeping exactly ω < a. -/
def cut (f : Signal) (a : ℝ) : Signal :=
  𝓕⁻ (((Lp.memLp (𝓕 f)).indicator (measurableSet_Iio (a := a)).nullMeasurableSet).toLp _)

/-- Evaluate the representative for the chosen height at the point itself. -/
def movingCut (f : Signal) (ξ : ℝ → ℝ) (x : ℝ) : ℂ := cut f (ξ x) x

theorem cut_fourier (f : Signal) (a : ℝ) :
    (⇑(𝓕 (cut f a) : Signal)) =ᵐ[volume] (Iio a).indicator (𝓕 f : Signal) := by
  rw [cut, fourier_fourierInv_eq]
  exact MemLp.coeFn_toLp _

/-- Only finitely many representatives are used. Each contributes on one fibre. -/
private lemma by_fibres (P : ℝ → ℝ → ℂ) (hm : ∀ a, Measurable (P a))
    (hp : ∀ a, MemLp (P a) 2 volume) {ξ : ℝ → ℝ} (hξ : Measurable ξ)
    (hfin : (range ξ).Finite) :
    Measurable (fun x => P (ξ x) x) ∧ MemLp (fun x => P (ξ x) x) 2 volume := by
  classical
  let piece (a : ℝ) := {x | ξ x = a}.indicator (P a)
  have he : (fun x => P (ξ x) x) = fun x => ∑ a ∈ hfin.toFinset, piece a x := by
    funext x
    have hx : ξ x ∈ hfin.toFinset := hfin.mem_toFinset.mpr (mem_range_self x)
    rw [Finset.sum_eq_single_of_mem (ξ x) hx]
    · exact (indicator_of_mem (s := {y | ξ y = ξ x}) (a := x) rfl (P (ξ x))).symm
    · intro a _ ha
      exact indicator_of_notMem (s := {y | ξ y = a}) (a := x) (Ne.symm ha) (P a)
  have hs (a : ℝ) : MeasurableSet {x | ξ x = a} :=
    measurableSet_eq_fun hξ measurable_const
  rw [he]
  exact ⟨Finset.measurable_sum _ fun a _ => (hm a).indicator (hs a),
    memLp_finsetSum _ fun a _ => (hp a).indicator (hs a).nullMeasurableSet⟩

theorem movingCut_lp (f : Signal) {ξ : ℝ → ℝ} (hξ : Measurable ξ)
    (hfin : (range ξ).Finite) :
    Measurable (movingCut f ξ) ∧ MemLp (movingCut f ξ) 2 volume :=
  by_fibres (fun a => cut f a) (fun a => (Lp.stronglyMeasurable (cut f a)).measurable)
    (fun a => Lp.memLp (cut f a)) hξ hfin

/-- Replacing each cut by another representative is harmless, since there are
only finitely many exceptional null sets to discard. -/
theorem movingCut_congr (f : Signal) {ξ : ℝ → ℝ} (hfin : (range ξ).Finite)
    (P : ℝ → ℝ → ℂ) (hP : ∀ a ∈ range ξ, P a =ᵐ[volume] ⇑(cut f a)) :
    (fun x => P (ξ x) x) =ᵐ[volume] movingCut f ξ := by
  have hall : ∀ᵐ x, ∀ a ∈ range ξ, P a x = cut f a x :=
    (ae_ball_iff hfin.countable).mpr hP
  filter_upwards [hall] with x hx using hx (ξ x) (mem_range_self x)

/-- Every pairing in the hypothesis is an actual integrable product. -/
theorem pairing_integrable {F h : ℝ → ℂ} (hp : MemLp F 2 volume)
    {E : Set ℝ} (hE : MeasurableSet E) (hfin : volume E ≠ ∞)
    (hm : Measurable h) (hon : ∀ x ∈ E, ‖h x‖ ≤ 1) (hoff : ∀ x ∉ E, h x = 0) :
    Integrable (fun x => F x * conj (h x)) := by
  have hh : MemLp h 2 volume := by
    refine (memLp_indicator_const 2 hE.nullMeasurableSet (1 : ℝ) (Or.inr hfin)).mono'
      hm.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ E
    · simpa only [indicator_of_mem hx] using hon x hx
    · simp [hx, hoff x hx]
  exact hp.integrable_mul hh.star

/-- On a positive level set the phase is defined without any zero denominator.
The restricted integral of the norm is finite by L² on a set of finite measure. -/
lemma phase_test {F : ℝ → ℂ} (hm : Measurable F) (hp : MemLp F 2 volume)
    {t : ℝ} (ht : 0 < t) (E : Set ℝ) (hE : MeasurableSet E) (hfin : volume E ≠ ∞)
    (hgt : ∀ x ∈ E, t < ‖F x‖) :
    ∃ h : ℝ → ℂ, Measurable h ∧ (∀ x ∈ E, ‖h x‖ = 1) ∧ (∀ x ∉ E, h x = 0) ∧
      Integrable (fun x => F x * conj (h x)) ∧
      t * volume.real E ≤ ‖∫ x, F x * conj (h x)‖ := by
  let h := E.indicator (fun x => F x / (‖F x‖ : ℂ))
  have hm' : Measurable h := (hm.div hm.norm.complex_ofReal).indicator hE
  have hn (x : ℝ) (hx : x ∈ E) : ‖h x‖ = 1 := by
    rw [show h x = _ from indicator_of_mem hx _, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _), div_self (ht.trans (hgt x hx)).ne']
  have hz (x : ℝ) (hx : x ∉ E) : h x = 0 := indicator_of_notMem hx _
  refine ⟨h, hm', hn, hz, pairing_integrable hp hE hfin hm' (fun x hx => (hn x hx).le) hz, ?_⟩
  have hid : (fun x => F x * conj (h x)) =
      E.indicator (fun x => (‖F x‖ : ℂ)) := by
    funext x
    by_cases hx : x ∈ E
    · have hne := Complex.ofReal_ne_zero.mpr (ht.trans (hgt x hx)).ne'
      simp only [h, indicator_of_mem hx, map_div₀, Complex.conj_ofReal, ← mul_div_assoc,
        Complex.mul_conj', sq, mul_div_cancel_right₀ _ hne]
    · simp [hz x hx, hx]
  have : IsFiniteMeasure (volume.restrict E) := isFiniteMeasure_restrict.mpr hfin
  have hi : IntegrableOn (fun x => ‖F x‖) E volume :=
    ((hp.restrict E).integrable (by norm_num)).norm
  rw [hid, integral_indicator hE, integral_complex_ofReal, Complex.norm_real, Real.norm_eq_abs]
  exact (setIntegral_ge_of_const_le_real hE hfin (fun x hx => (hgt x hx).le) hi).trans
    (le_abs_self _)

/-- m5. The restricted tests imply the weak estimate for the actual moving cut. -/
theorem weak_cut (ξ : ℝ → ℝ) (hξ : Measurable ξ) (hfin : (range ξ).Finite)
    (f : Signal) (C : ℝ)
    (test : ∀ E : Set ℝ, MeasurableSet E → volume E ≠ ∞ →
      ∀ h : ℝ → ℂ, Measurable h → (∀ x ∈ E, ‖h x‖ ≤ 1) → (∀ x ∉ E, h x = 0) →
        ‖∫ x, movingCut f ξ x * conj (h x)‖ ≤ C * Real.sqrt (volume.real E) * ‖f‖)
    (t : ℝ) (ht : 0 < t) :
    volume {x | t < ‖movingCut f ξ x‖} ≤ ENNReal.ofReal (C ^ 2 * ‖f‖ ^ 2 / t ^ 2) := by
  obtain ⟨hm, hp⟩ := movingCut_lp f hξ hfin
  let E := {x | t < ‖movingCut f ξ x‖}
  have hE : MeasurableSet E := measurableSet_lt measurable_const hm.norm
  have ht' : (⟨t, ht.le⟩ : NNReal) ≠ 0 := NNReal.coe_ne_zero.mp ht.ne'
  have hfinite : volume E ≠ ∞ :=
    (lt_of_le_of_lt (measure_mono (fun _ hx => NNReal.coe_le_coe.mp (le_of_lt hx)))
      (hp.meas_ge_lt_top two_ne_zero ENNReal.ofNat_ne_top ht')).ne
  obtain ⟨h, hmeas, hon, hoff, _, lower⟩ :=
    phase_test hm hp ht E hE hfinite fun _ hx => hx
  have upper := lower.trans (test E hE hfinite h hmeas (fun x hx => (hon x hx).le) hoff)
  have bound : volume.real E ≤ C ^ 2 * ‖f‖ ^ 2 / t ^ 2 := by
    rcases (measureReal_nonneg (μ := volume) (s := E)).eq_or_lt with hzero | hpos
    · rw [← hzero]
      positivity
    have hs := Real.sqrt_pos.mpr hpos
    have sq := Real.sq_sqrt hpos.le
    have cancel : t * Real.sqrt (volume.real E) ≤ C * ‖f‖ := by
      apply le_of_mul_le_mul_right _ hs
      rw [mul_assoc, ← pow_two, sq]
      exact upper.trans_eq (by ring)
    have sqle := pow_le_pow_left₀ (mul_pos ht hs).le cancel 2
    rw [mul_pow, mul_pow, sq] at sqle
    exact (le_div_iff₀ (sq_pos_of_pos ht)).mpr ((mul_comm _ _).le.trans sqle)
  exact (ENNReal.ofReal_toReal hfinite).symm.le.trans (ENNReal.ofReal_le_ofReal bound)

end

end Arche.Lessons.Astra.ClaimsDevAnaFourierTilesCutsThatMove1.Moving

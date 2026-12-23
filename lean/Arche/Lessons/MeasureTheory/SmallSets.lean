import Mathlib

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

namespace Arche.Lessons.MeasureTheory.SmallSets

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- ana.measure.small-sets.proof -/
theorem small {g : X → ℝ} (hg : Integrable g μ) (pos : 0 ≤ᵐ[μ] g)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ B, MeasurableSet B → μ B < ENNReal.ofReal δ →
      (∫ x in B, g x ∂μ) < ε := by
  let t := fun (n : ℕ) x => min (g x) (n : ℝ)
  have hi (n) : Integrable (t n) μ := by
    refine hg.mono' ((hg.aemeasurable.inf aemeasurable_const).aestronglyMeasurable) ?_
    filter_upwards [pos] with x hx
    change 0 ≤ g x at hx
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min hx (Nat.cast_nonneg n))]
    exact min_le_left _ _
  have conv := integral_tendsto_of_tendsto_of_monotone hi hg
    (Eventually.of_forall fun x i j h => min_le_min le_rfl (Nat.cast_le.mpr h))
    (Eventually.of_forall fun x => tendsto_const_nhds.congr'
      ((tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (g x))).mono
        fun n hn => (min_eq_left hn).symm))
  obtain ⟨m, hm, near⟩ := ((eventually_ge_atTop 1).and
    (conv.eventually (lt_mem_nhds (show (∫ x, g x ∂μ) - ε / 2 < ∫ x, g x ∂μ by
      linarith)))).exists
  have tail : (∫ x, g x - t m x ∂μ) < ε / 2 := by
    rw [integral_sub hg (hi m)]
    linarith
  have mp : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  refine ⟨ε / (2 * m), by positivity, fun B _ hb => ?_⟩
  have fin := hb.trans ENNReal.ofReal_lt_top
  have : IsFiniteMeasure (μ.restrict B) := ⟨by simpa using fin⟩
  have size := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hb
  rw [ENNReal.toReal_ofReal (by positivity), lt_div_iff₀ (by positivity)] at size
  have bounded := integral_mono (hi m).integrableOn
    (integrable_const (μ := μ.restrict B) (m : ℝ)) (fun x => min_le_right _ _)
  rw [setIntegral_const, smul_eq_mul, measureReal_def] at bounded
  have rest := setIntegral_le_integral (s := B) (hg.sub (hi m))
    (Eventually.of_forall fun x => sub_nonneg.mpr (min_le_left _ _))
  simp only [Pi.sub_apply, integral_sub hg.integrableOn (hi m).integrableOn] at rest
  linarith

end Arche.Lessons.MeasureTheory.SmallSets

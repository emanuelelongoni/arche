import Arche.Lessons.Astra.GrpCrystalPatterns2.RoundSqueeze
import Arche.Lessons.SumsOfSquares.Minkowski

/-! The ellipsoid grows in the complementary directions until Minkowski applies. -/

namespace Arche.Lessons.Astra.GrpCrystalPatterns2.RoundVolume

open Shared RoundBase RoundSqueeze Module Filter MeasureTheory
open scoped Classical Topology InnerProductSpace ENNReal

noncomputable section

variable {n : ℕ}

private def body (T : OrthCoords n) : Set (Vec n) :=
  T ⁻¹' Metric.closedBall (0 : MetricVec n) (Real.sqrt (1 / 2))

private theorem body_pos (T : OrthCoords n) : 0 < volume (body T) := by
  have hc : Continuous T := T.toLinearMap.continuous_of_finiteDimensional
  have ho : IsOpen (T ⁻¹' Metric.ball (0 : MetricVec n) (Real.sqrt (1 / 2))) :=
    Metric.isOpen_ball.preimage hc
  refine (ho.measure_pos volume ⟨0, ?_⟩).trans_le (measure_mono
    (Set.preimage_mono Metric.ball_subset_closedBall))
  simp [Metric.mem_ball]

private def deform (T : OrthCoords n) (E : Plane n) (t : ℝ) : Module.End ℝ (Vec n) :=
  T.symm.toLinearMap.comp ((squeeze E t).comp T.toLinearMap)

private theorem deform_det (T : OrthCoords n) (E : Plane n) (t : ℝ) :
    LinearMap.det (deform T E t) = t ^ finrank ℝ Eᗮ := by
  exact (LinearMap.det_conj (squeeze E t) T.symm).trans (squeeze_det E t)

/-- Step 3. Pulling back the fixed ellipsoid multiplies its volume by the
reciprocal of `t` for every complementary dimension. -/
private theorem volume_deform (T : OrthCoords n) (E : Plane n) {t : ℝ} (ht : 0 < t) :
    volume (deform T E t ⁻¹' body T) =
      (ENNReal.ofReal (t ^ finrank ℝ Eᗮ))⁻¹ * volume (body T) := by
  have hd : 0 < t ^ finrank ℝ Eᗮ := by positivity
  have hdet : LinearMap.det (deform T E t) ≠ 0 := by rw [deform_det]; exact hd.ne'
  rw [Measure.addHaar_preimage_linearMap volume hdet, deform_det,
    abs_of_pos (inv_pos.mpr hd), ENNReal.ofReal_inv_of_pos hd]

private theorem large (T : OrthCoords n) {E : Plane n} (he : E ≠ ⊤) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ 2 ^ n < volume (deform T E t ⁻¹' body T) := by
  have hd : 0 < finrank ℝ Eᗮ := Module.finrank_pos_iff.mpr
    (Submodule.nontrivial_iff_ne_bot.mpr (mt Submodule.orthogonal_eq_bot_iff.mp he))
  have hl : Tendsto (fun t : ℝ => ENNReal.ofReal (t ^ finrank ℝ Eᗮ * 2 ^ n))
      (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => ENNReal.ofReal (t ^ finrank ℝ Eᗮ * 2 ^ n)) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    simpa [ContinuousWithinAt, zero_pow hd.ne'] using hc.continuousWithinAt (x := 0) (s := Set.Ioi 0)
  have small := hl.eventually_lt_const (body_pos T)
  have hp : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hu : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t < 1 :=
    (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ht, ht', hvol⟩ := (hp.and (hu.and small)).exists
  have hpow : 0 < t ^ finrank ℝ Eᗮ := by positivity
  have hp' := (ENNReal.ofReal_pos.mpr hpow).ne'
  refine ⟨t, ht, ht', ?_⟩
  rw [volume_deform T E ht, ← ENNReal.mul_lt_mul_iff_right hp' ENNReal.ofReal_ne_top,
    ← mul_assoc, ENNReal.mul_inv_cancel hp' ENNReal.ofReal_ne_top, one_mul]
  simpa only [ENNReal.ofReal_mul hpow.le, ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_ofNat] using hvol

/-- A nonzero integer vector becomes too short under sufficient shrinking. -/
theorem short (hn : 1 ≤ n) (T : OrthCoords n) {E : Plane n} (he : E ≠ ⊤) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∃ z : ZVec n, z ≠ 0 ∧ lengthAt T E t (embedZ z) < 1 := by
  obtain ⟨t, ht, ht', hvol⟩ := large T he
  let C := deform T E t ⁻¹' body T
  have hc : Continuous T := T.toLinearMap.continuous_of_finiteDimensional
  have hm : MeasurableSet C :=
    ((Metric.isClosed_closedBall.preimage hc).preimage
      (deform T E t).continuous_of_finiteDimensional).measurableSet
  have hs : ∀ x ∈ C, -x ∈ C := by
    intro x hx
    simpa [C, body, Metric.mem_closedBall] using hx
  have hv : Convex ℝ C :=
    ((convex_closedBall _ _).linear_preimage T.toLinearMap).linear_preimage (deform T E t)
  obtain ⟨z, hz, hzC⟩ := Arche.Lessons.SumsOfSquares.Minkowski.minkowski hn
    (1 : Matrix (Fin n) (Fin n) ℝ) (by simp) C hm hs hv (by simpa [C] using hvol)
  rw [Matrix.one_mulVec] at hz hzC
  refine ⟨t, ht, ht', z, ?_, ?_⟩
  · intro h
    exact hz (show embedZ z = 0 by rw [h, embedZ_zero])
  · change T (deform T E t (embedZ z)) ∈ Metric.closedBall 0 (Real.sqrt (1 / 2)) at hzC
    have h : ‖squeeze E t (T (embedZ z))‖ ≤ Real.sqrt (1 / 2) := by
      simpa [Metric.mem_closedBall, deform] using hzC
    exact ((Real.le_sqrt (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp h).trans_lt
      (by norm_num)

end

end Arche.Lessons.Astra.GrpCrystalPatterns2.RoundVolume

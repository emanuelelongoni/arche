import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# The area of a cap of the height `1/2`

The case of the theorem of Archimedes that `geo.shapes.sphere.proof` cites: the part of the unit
sphere with `x ≤ -1/2` has the area `π`, and the whole sphere has the area `4π`. The area of a part
of the sphere is three times the volume of the cone over it (`Measure.toSphere` of Mathlib). The
volume of the cone is computed from its plane sections.
-/

noncomputable section
namespace Arche.Lessons.Next.N10Shapes.SphereCap
open MeasureTheory Set Metric
open scoped ENNReal Pointwise

abbrev E3 := EuclideanSpace ℝ (Fin 3)
/-- The unit sphere. -/
abbrev S := sphere (0 : E3) 1

/-- The area on the unit sphere. -/
def area : Measure S := (volume : Measure E3).toSphere

/-- The area of the sphere is `4π`. -/
theorem total : area univ = ENNReal.ofReal (4 * Real.pi) := by
  rw [area, Measure.toSphere_apply_univ, EuclideanSpace.volume_ball_fin_three,
    finrank_euclideanSpace_fin, ENNReal.ofReal_one, one_pow, one_mul,
    show ((3:ℕ):ℝ≥0∞) = ENNReal.ofReal 3 by simp, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1; ring

lemma norm_sq (y : E3) : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

/-- The cone over the cap, as a set in the product of a line and a plane. -/
def T : Set (ℝ × (Fin 2 → ℝ)) :=
  {p | p.1 < 0 ∧ p.2 0 ^ 2 + p.2 1 ^ 2 < 1 - p.1 ^ 2 ∧ p.2 0 ^ 2 + p.2 1 ^ 2 ≤ 3 * p.1 ^ 2}

lemma meas_T : MeasurableSet T := by
  have : T = {p : ℝ × (Fin 2 → ℝ) | p.1 < 0} ∩
      ({p | p.2 0 ^ 2 + p.2 1 ^ 2 < 1 - p.1 ^ 2} ∩
        {p | p.2 0 ^ 2 + p.2 1 ^ 2 ≤ 3 * p.1 ^ 2}) := rfl
  rw [this]
  exact (measurableSet_lt (by fun_prop) (by fun_prop)).inter
    ((measurableSet_lt (by fun_prop) (by fun_prop)).inter
      (measurableSet_le (by fun_prop) (by fun_prop)))

lemma ball_eq (r : ℝ) : (WithLp.ofLp : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) ⁻¹'
    {w | w 0 ^ 2 + w 1 ^ 2 < r} = ball 0 √r := by
  ext w
  rw [mem_ball_zero_iff, Real.lt_sqrt (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two]
  rfl

lemma closedBall_eq {r : ℝ} (hr : 0 ≤ r) :
    (WithLp.ofLp : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) ⁻¹'
    {w | w 0 ^ 2 + w 1 ^ 2 ≤ r} = closedBall 0 √r := by
  ext w
  rw [mem_closedBall_zero_iff, Real.le_sqrt (norm_nonneg _) hr, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two]
  rfl

/-- The area of a disc with the radius `√r`. -/
lemma disc_lt {r : ℝ} (hr : 0 ≤ r) :
    volume {w : Fin 2 → ℝ | w 0 ^ 2 + w 1 ^ 2 < r} = ENNReal.ofReal (Real.pi * r) := by
  rw [← (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
    (measurableSet_lt (by fun_prop) (by fun_prop)).nullMeasurableSet, ball_eq,
    EuclideanSpace.volume_ball_fin_two, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
    Real.sq_sqrt hr, ← ENNReal.ofReal_mul hr, mul_comm]

lemma disc_le {r : ℝ} (hr : 0 ≤ r) :
    volume {w : Fin 2 → ℝ | w 0 ^ 2 + w 1 ^ 2 ≤ r} = ENNReal.ofReal (Real.pi * r) := by
  rw [← (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
    (measurableSet_le (by fun_prop) (by fun_prop)).nullMeasurableSet, closedBall_eq hr,
    EuclideanSpace.volume_closedBall_fin_two, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
    Real.sq_sqrt hr, ← ENNReal.ofReal_mul hr, mul_comm]

/-- The plane section at the height `x` is a disc. -/
lemma section_T (x : ℝ) : volume (Prod.mk x ⁻¹' T) = (Ioc (-1:ℝ) 0).indicator
    (fun x => ENNReal.ofReal (Real.pi * min (3 * x ^ 2) (1 - x ^ 2))) x := by
  by_cases h : x ∈ Ioc (-1:ℝ) 0
  · rw [indicator_of_mem h]
    have p1 : 0 ≤ 1 - x ^ 2 := by nlinarith [h.1, h.2]
    rcases h.2.lt_or_eq with h0 | h0
    · rcases lt_or_ge (3 * x ^ 2) (1 - x ^ 2) with k | k
      · rw [min_eq_left k.le, ← disc_le (by positivity)]
        congr 1; ext w
        exact ⟨fun t => t.2.2, fun t => ⟨h0, lt_of_le_of_lt t k, t⟩⟩
      · rw [min_eq_right k, ← disc_lt p1]
        congr 1; ext w
        exact ⟨fun t => t.2.1, fun t => ⟨h0, t, (le_of_lt t).trans k⟩⟩
    · subst h0
      have : Prod.mk (0:ℝ) ⁻¹' T = ∅ := by
        ext w; simp [T]
      rw [this]; simp
  · rw [indicator_of_notMem h]
    have : Prod.mk x ⁻¹' T = ∅ := by
      ext w
      simp only [T, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2, -⟩
      refine h ⟨?_, h1.le⟩
      nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
    rw [this, measure_empty]

lemma integral_T : ∫ x in (-1:ℝ)..0, Real.pi * min (3 * x ^ 2) (1 - x ^ 2) = Real.pi / 3 := by
  have c : Continuous fun x : ℝ => Real.pi * min (3 * x ^ 2) (1 - x ^ 2) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := -1/2)
    (c.intervalIntegrable _ _) (c.intervalIntegrable _ _)]
  have e1 : ∫ x in (-1:ℝ)..(-1/2), Real.pi * min (3 * x ^ 2) (1 - x ^ 2) =
      ∫ x in (-1:ℝ)..(-1/2), Real.pi * (1 - x ^ 2) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le (by norm_num)] at hx
    rw [min_eq_right (by nlinarith [hx.1, hx.2])]
  have e2 : ∫ x in (-1/2:ℝ)..0, Real.pi * min (3 * x ^ 2) (1 - x ^ 2) =
      ∫ x in (-1/2:ℝ)..0, Real.pi * (3 * x ^ 2) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le (by norm_num)] at hx
    rw [min_eq_left (by nlinarith [hx.1, hx.2])]
  rw [e1, e2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (by simp) (by simp)]
  norm_num; ring

lemma volume_T : volume T = ENNReal.ofReal (Real.pi / 3) := by
  have c : Continuous fun x : ℝ => Real.pi * min (3 * x ^ 2) (1 - x ^ 2) := by fun_prop
  rw [Measure.volume_eq_prod, Measure.prod_apply meas_T]
  simp_rw [section_T]
  rw [lintegral_indicator measurableSet_Ioc, ← ofReal_integral_eq_lintegral_ofReal
    (c.integrableOn_Icc.mono_set Ioc_subset_Icc_self), ← intervalIntegral.integral_of_le
    (by norm_num), integral_T]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact mul_nonneg Real.pi_pos.le (le_min (by positivity) (by nlinarith [hx.1, hx.2]))

/-- The cap of the points with `x ≤ -1/2`. -/
def cap : Set S := {s | (s : E3) 0 ≤ -1/2}

/-- The segments from `0` to the points of the cap fill the cone. -/
lemma cone : Ioo (0:ℝ) 1 • ((↑) '' cap : Set E3) =
    WithLp.ofLp ⁻¹' (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (0 : Fin 3) ⁻¹' T) := by
  ext y
  have key : y ∈ (WithLp.ofLp ⁻¹' (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (0 : Fin 3) ⁻¹' T) :
      Set E3) ↔ y 0 < 0 ∧ y 1 ^ 2 + y 2 ^ 2 < 1 - y 0 ^ 2 ∧ y 1 ^ 2 + y 2 ^ 2 ≤ 3 * y 0 ^ 2 :=
    Iff.rfl
  rw [key]
  constructor
  · rintro ⟨r, hr, _, ⟨s, hs, rfl⟩, rfl⟩
    have n := norm_sq (s : E3)
    rw [norm_eq_of_mem_sphere s] at n
    have hs' : (s : E3) 0 ≤ -1/2 := hs
    have r0 := hr.1
    have r1 := hr.2
    have r2 : r ^ 2 < 1 := by nlinarith
    simp only [PiLp.smul_apply, smul_eq_mul]
    refine ⟨by nlinarith, ?_, ?_⟩
    · nlinarith [mul_pos r0 r0]
    · have : 1 ≤ 4 * (s : E3) 0 ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg r)]
  · rintro ⟨h0, h1, h2⟩
    have n := norm_sq y
    have hy : y ≠ 0 := by rintro rfl; simp at h0
    have p : 0 < ‖y‖ := norm_pos_iff.2 hy
    refine ⟨‖y‖, ⟨p, by nlinarith⟩, ‖y‖⁻¹ • y, ⟨⟨‖y‖⁻¹ • y, by
      simp [norm_smul, p.ne']⟩, ?_, rfl⟩, by simp [smul_smul, p.ne']⟩
    change ‖y‖⁻¹ * y 0 ≤ -1/2
    have : ‖y‖ ≤ -2 * y 0 := abs_le_of_sq_le_sq' (by nlinarith) (by linarith) |>.2
    rw [inv_mul_le_iff₀ p]; linarith

/-- The cap has the area `π`, `2π` times its height, a quarter of `4π`. -/
theorem area_cap : area cap = ENNReal.ofReal Real.pi := by
  have m : MeasurableSet cap := (isClosed_le (by fun_prop) continuous_const).measurableSet
  have mT := (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (0 : Fin 3)).measurable meas_T
  rw [area, Measure.toSphere_apply' _ m, cone,
    (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage mT.nullMeasurableSet,
    (volume_preserving_piFinSuccAbove (fun _ => ℝ) (0 : Fin 3)).measure_preimage
      meas_T.nullMeasurableSet, volume_T, finrank_euclideanSpace_fin,
    show ((3:ℕ):ℝ≥0∞) = ENNReal.ofReal 3 by simp, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1; ring

end Arche.Lessons.Next.N10Shapes.SphereCap

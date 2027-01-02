import Arche.Lessons.Astra.AnaTilesCarleson1.Grid
import Arche.Lessons.SobolevSpaces.Marcinkiewicz

namespace Arche.Lessons.Astra.AnaTilesCarleson1.Maximal
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.AnaTilesCarleson1.Shared
open scoped SchwartzMap FourierTransform ComplexConjugate
set_option maxHeartbeats 600000
open Arche.Lessons.Astra.AnaTilesCarleson1
open Arche.Lessons.Astra.AnaTilesCarleson1.Grid
open Arche.Lessons.SobolevSpaces.Marcinkiewicz


variable {s u v t : Tile} {T U : Finset Tile} {x y : ℝ} {I J : D}
variable {E : Set ℝ} {ξ : ℝ → ℝ} {a : Tile → ℂ} {m σ : ℝ} {φ : Wave}

def H (g : Wave) (x : ℝ) : ℝ := (maximal volume g x).toReal
def K := (maxConst (Module.finrank ℝ ℝ) 2).toReal

theorem Knn : 0 ≤ K := ENNReal.toReal_nonneg
theorem Hnn (g : Wave) (x : ℝ) : 0 ≤ H g x := ENNReal.toReal_nonneg

theorem Hmeas (g : Wave) : Measurable (H g) := (maximal_measurable volume g).ennreal_toReal

theorem finite (g : Wave) (x : ℝ) : maximal volume g x ≠ ∞ :=
  ne_of_lt ((maximal_le volume g.integrable.aestronglyMeasurable x).trans_lt
    (g.memLp ∞ (by simp) volume).eLpNorm_lt_top)

theorem Hbound (g : Wave) (x : ℝ) : H g x ≤ (eLpNorm g ∞ volume).toReal :=
  ENNReal.toReal_mono (g.memLp ∞ (by simp) volume).eLpNorm_lt_top.ne
    (maximal_le volume g.integrable.aestronglyMeasurable x)

theorem Hon (g : Wave) {S : Set ℝ} (h : volume S ≠ ∞) : IntegrableOn (H g) S := by
  apply (integrableOn_const (C := (eLpNorm g ∞ volume).toReal) h).mono'
    (Hmeas g).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_of_nonneg (Hnn g x)];exact Hbound _ _

theorem average (g : Wave) (x : ℝ) {r : ℝ} (hr : 0 < r) :
    (∫ y in ball x r, ‖g y‖) ≤ 2*r*H g x := by
  have b : (∫⁻ y in ball x r, ‖g y‖ₑ) / volume (ball x r) ≤ maximal volume g x :=
    le_iSup₂ (f := fun r (_ : 0 < r) =>
      (∫⁻ y in ball x r, ‖g y‖ₑ) / volume (ball x r)) r hr
  have d := ENNReal.toReal_mono (finite g x) b
  rw [ENNReal.toReal_div,Real.volume_ball,ENNReal.toReal_ofReal (by positivity),
    div_le_iff₀ (by positivity)] at d
  rw [integral_norm_eq_lintegral_eNorm g.continuous.aestronglyMeasurable,mul_comm]
  exact d

theorem Hnorm (g : Wave) :
    eLpNorm (H g) 2 volume ≤ maxConst (Module.finrank ℝ ℝ) 2 * eLpNorm g 2 volume := by
  have a : eLpNorm (H g) 2 volume ≤ eLpNorm (maximal volume g) 2 volume := by
    refine eLpNorm_mono_eNorm (Hmeas g).aestronglyMeasurable fun x => ?_
    rw [Real.eNorm_eq_ofReal (Hnn _ _),H,
      ENNReal.ofReal_toReal (finite _ _)]
    simp
  have b := (maximal_bound volume (E := ℂ) (p := 2) (by norm_num)).2 g
    (g.memLp (ENNReal.ofReal 2) (by norm_num) volume)
  exact a.trans (by simpa using b)

theorem Hmem (g : Wave) : MemLp (H g) 2 volume := by
  have b := (maximal_bound (volume : Measure ℝ) (E := ℂ) (p := 2) (by norm_num)).1
  exact (memLp_iff_eLpNorm_of_ne_zero (by simp)).mpr
    ((Hnorm g).trans_lt (ENNReal.mul_lt_top b (g.memLp 2 (by simp) volume).eLpNorm_lt_top))

theorem ltwo {X : Type} [NormedAddCommGroup X] {f : ℝ → X} (h : MemLp f 2 volume) :
    (eLpNorm f 2 volume).toReal = Real.sqrt (∫ x, ‖f x‖^2) := by
  rw [h.eLpNorm_eq_integral_rpow_norm (by simp) (by simp),Real.sqrt_eq_rpow]
  norm_num [ENNReal.toReal_ofReal (Real.rpow_nonneg
    (show 0 ≤ ∫ x, ‖f x‖^2 from integral_nonneg (fun _ => sq_nonneg _)) _),one_div]

theorem strong (g : Wave) :
    Real.sqrt (∫ x, (H g x)^2) ≤ K * Real.sqrt (∫ x, ‖g x‖^2) := by
  have b := (maximal_bound (volume : Measure ℝ) (E := ℂ) (p := 2) (by norm_num)).1
  have d := ENNReal.toReal_mono (ENNReal.mul_lt_top b (g.memLp 2 (by simp) volume).eLpNorm_lt_top).ne (Hnorm g)
  rw [ENNReal.toReal_mul,ltwo (Hmem g),ltwo (g.memLp 2 (by simp) volume)] at d
  simpa only [Real.norm_eq_abs,sq_abs,K] using d
end
end Arche.Lessons.Astra.AnaTilesCarleson1.Maximal


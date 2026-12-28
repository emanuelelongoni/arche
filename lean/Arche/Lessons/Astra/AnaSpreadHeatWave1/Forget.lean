import Arche.Lessons.Astra.AnaSpreadHeatWave1.Mass
import Arche.Lessons.Astra.AnaSpreadHeatWave1.Slope
import Arche.Lessons.Astra.AnaSpreadHeatWave1.Peak

namespace Arche.Lessons.Astra.AnaSpreadHeatWave1.Forget
open Shared Real Filter Topology MeasureTheory Set

lemma error_bound {f : ℝ → ℝ} (hf : Continuous f) (hi : Integrable f)
    (hm : Integrable fun y => |y| * |f y|) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    |u t f x - (∫ y, f y) * K t x| ≤
      1/(t*√(8*π*exp 1)) * ∫ y, |y| * |f y| := by
  have hv := Mass.slice ht hf hi x
  have hw := hi.mul_const (K t x)
  rw [u, ← integral_mul_const, ← integral_sub hv hw, ← Real.norm_eq_abs,
    ← integral_const_mul (1/(t*√(8*π*exp 1)))]
  refine (norm_integral_le_integral_norm _).trans (integral_mono (hv.sub hw).norm
    (hm.const_mul _) ?_)
  intro y
  simp only [Real.norm_eq_abs]
  rw [mul_comm (f y),← sub_mul,abs_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (Slope.shift ht x y) (abs_nonneg _)

theorem certificate {f : ℝ → ℝ} (hf : Continuous f) (hi : Integrable f)
    (hm : Integrable fun y => |y| * |f y|) :
    let M := ∫ y, f y
    let A := ∫ y, |y| * |f y|
    (∀ t : ℝ, 0 < t →
      (Integrable (u t f) ∧ (∫ x, u t f x) = M) ∧
      (∀ x, |deriv (K t) x| ≤ 1/(t*√(8*π*exp 1))) ∧
      |deriv (K t) (√(2*t))| = 1/(t*√(8*π*exp 1)) ∧
      (∀ x, |u t f x - M * K t x| ≤ 1/(t*√(8*π*exp 1)) * A) ∧
      IsGreatest (range (fun x => |M * K t x|)) (|M| / √(4*π*t)) ∧
      (M ≠ 0 → ∀ x, |u t f x - M * K t x| / (|M| / √(4*π*t)) ≤
        1/(|M| * √(2*exp 1*t)) * A)) ∧
    (M ≠ 0 → Tendsto (fun t => 1/(|M| * √(2*exp 1*t)) * A) atTop (𝓝 0) ∧
      ∀ x, Tendsto (fun t => |u t f x - M * K t x| / (|M| / √(4*π*t))) atTop (𝓝 0)) := by
  intro M A
  have rel (t : ℝ) (ht : 0 < t) (x : ℝ) :
      |u t f x - M * K t x| / (|M| / √(4*π*t)) ≤ 1/(|M| * √(2*exp 1*t)) * A := by
    rw [← Peak.rate ht M A]
    exact div_le_div_of_nonneg_right (error_bound hf hi hm ht x) (by positivity)
  refine ⟨fun t ht => ⟨Mass.mass ht hf hi, Slope.slope ht, Slope.attained ht,
    error_bound hf hi hm ht, Peak.peak M ht, fun _ => rel t ht⟩, fun _ =>
    ⟨Peak.decay M A,fun x => ?_⟩⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (Peak.decay M A)
    (Eventually.of_forall fun t => by positivity) ?_
  exact (eventually_gt_atTop 0).mono fun t ht => rel t ht x

end Arche.Lessons.Astra.AnaSpreadHeatWave1.Forget

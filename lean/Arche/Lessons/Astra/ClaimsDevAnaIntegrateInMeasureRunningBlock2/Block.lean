import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory Filter Topology Set
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaIntegrateInMeasureRunningBlock2.Block

def f (n : ℕ) : ℝ → ℝ := (Icc (n:ℝ) (n+1)).indicator (fun _ => 1)

lemma area (n : ℕ) : (∫ x, |f n x|) = 1 := by
  have h : (fun x => |f n x|) = f n := by
    ext x
    simp only [f, indicator]
    split <;> simp
  rw [h,f,integral_indicator_const _ measurableSet_Icc]
  simp [Measure.real,Real.volume_Icc]

lemma strict_bad (n : ℕ) : volume {x | 1/2 < ‖f n x - (0 : ℝ)‖} = 1 := by
  have h : {x | 1/2 < ‖f n x - (0 : ℝ)‖} = Icc (n:ℝ) (n+1) := by
    ext x
    by_cases hx : x ∈ Icc (n:ℝ) (n+1) <;> simp only [mem_ofPred_eq,f,indicator,hx,↓reduceIte] <;> norm_num
  rw [h,Real.volume_Icc]
  simp

lemma bad (n : ℕ) : volume {x | 1/2 ≤ ‖f n x - (0 : ℝ)‖} = 1 := by
  have h : {x | 1/2 ≤ ‖f n x - (0 : ℝ)‖} = Icc (n:ℝ) (n+1) := by
    ext x
    by_cases hx : x ∈ Icc (n:ℝ) (n+1) <;> simp only [mem_ofPred_eq,f,indicator,hx,↓reduceIte] <;> norm_num
  rw [h,Real.volume_Icc]
  simp

theorem block_that_goes_away :
    (∀ x, Tendsto (fun n => f n x) atTop (𝓝 0)) ∧
    ¬ TendstoInMeasure volume f atTop (fun _ => 0) ∧
    (∀ n, (∫ x, |f n x|) = 1) ∧
    ¬ Tendsto (fun n => ∫ x, |f n x|) atTop (𝓝 0) := by
  refine ⟨fun x => ?_,fun h => ?_,area,fun h => ?_⟩
  · apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop x)] with n hn
    exact (indicator_of_notMem (show x ∉ Icc (n:ℝ) (n+1) from fun h => hn.not_ge h.1) _).symm
  · have lim := tendstoInMeasure_iff_norm.mp h (1/2) (by norm_num)
    simp_rw [bad] at lim
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds lim)
  · simp_rw [area] at h
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)

end Arche.Lessons.Astra.ClaimsDevAnaIntegrateInMeasureRunningBlock2.Block

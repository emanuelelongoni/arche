import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Real.Sqrt

open MeasureTheory Filter Topology Set
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaIntegrateInMeasureRunningBlock2.Root

abbrev μ : Measure ℝ := volume.restrict (Icc (0:ℝ) 1)
def f (n : ℕ) : ℝ → ℝ := (Ioo (0:ℝ) (1/n)).indicator (fun _ => √(n:ℝ))

lemma points (x : ℝ) : Tendsto (fun n => f n x) atTop (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  by_cases h : 0 < x
  · filter_upwards [tendsto_one_div_atTop_nhds_zero_nat.eventually (gt_mem_nhds h)] with n hn
    exact (indicator_of_notMem (show x ∉ Ioo (0:ℝ) (1/n) from fun e => hn.not_ge e.2.le) _).symm
  · exact Eventually.of_forall fun n =>
      (indicator_of_notMem (show x ∉ Ioo (0:ℝ) (1/n) from fun e => h e.1) _).symm

lemma size (n : ℕ) (hn : 0 < n) : μ.real (Ioo (0:ℝ) (1/n)) = 1/n := by
  have h : 1/(n:ℝ) ≤ 1 := by rw [div_le_iff₀ (by positivity),one_mul]; exact_mod_cast (show 1 ≤ n from hn)
  have sub : Ioo (0:ℝ) (1/n) ⊆ Icc 0 1 := fun x hx => ⟨hx.1.le,hx.2.le.trans h⟩
  rw [Measure.real,Measure.restrict_apply measurableSet_Ioo,inter_eq_self_of_subset_left sub,
    Real.volume_Ioo,sub_zero,ENNReal.toReal_ofReal (by positivity)]

lemma areas (n : ℕ) (hn : 0 < n) :
    (∫ x, |f n x| ∂μ) = 1/√(n:ℝ) ∧ (∫ x, |f n x|^2 ∂μ) = 1 := by
  have h : (fun x => |f n x|) = f n := by
    ext x
    simp only [f,indicator]
    split <;> simp [Real.sqrt_nonneg]
  have q : (fun x => |f n x|^2) = (Ioo (0:ℝ) (1/n)).indicator (fun _ => (n:ℝ)) := by
    ext x
    simp only [f,indicator]
    split <;> simp [Real.sq_sqrt]
  rw [h,q,f,integral_indicator_const _ measurableSet_Ioo,
    integral_indicator_const _ measurableSet_Ioo,size n hn,smul_eq_mul,smul_eq_mul]
  constructor
  · field_simp
    rw [Real.sq_sqrt (by positivity)]
  · field_simp

theorem root_of_n :
    (∀ x, Tendsto (fun n => f n x) atTop (𝓝 0)) ∧
    TendstoInMeasure μ f atTop (fun _ => 0) ∧
    Tendsto (fun n => ∫ x, |f n x| ∂μ) atTop (𝓝 0) ∧
    ¬ Tendsto (fun n => ∫ x, |f n x|^2 ∂μ) atTop (𝓝 0) := by
  refine ⟨points,?_,?_,fun lim => ?_⟩
  · exact tendstoInMeasure_of_tendsto_ae (fun n =>
      (measurable_const.indicator measurableSet_Ioo).aestronglyMeasurable) (ae_of_all μ points)
  · have l : Tendsto (fun n : ℕ => 1/√(n:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    exact l.congr' ((eventually_gt_atTop 0).mono fun n hn => (areas n hn).1.symm)
  · have l : Tendsto (fun n => ∫ x, |f n x|^2 ∂μ) atTop (𝓝 1) :=
      tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun n hn => (areas n hn).2.symm)
    exact one_ne_zero (tendsto_nhds_unique l lim)

end Arche.Lessons.Astra.ClaimsDevAnaIntegrateInMeasureRunningBlock2.Root

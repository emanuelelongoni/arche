import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Real ContDiff
noncomputable section
namespace Arche.Lessons.SobolevSpaces.HilbertTransformDef

/-- `f ∈ 𝒟(ℝ)`, with complex values. -/
structure IsTest (f : ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ f
  compact : HasCompactSupport f

lemma IsTest.integrable {f : ℝ → ℂ} (hf : IsTest f) : Integrable f :=
  hf.smooth.continuous.integrable_of_hasCompactSupport hf.compact

lemma IsTest.memLp {f : ℝ → ℂ} (hf : IsTest f) (p : ℝ≥0∞) : MemLp f p volume :=
  hf.smooth.continuous.memLp_of_hasCompactSupport hf.compact

/-- A test function is zero outside of a bounded interval. -/
lemma IsTest.radius {f : ℝ → ℂ} (hf : IsTest f) : ∃ T, 0 < T ∧ ∀ y, T ≤ |y| → f y = 0 := by
  obtain ⟨T, hT⟩ := hf.compact.isCompact.isBounded.subset_ball (0 : ℝ)
  refine ⟨max T 1, by positivity, fun y hy => image_eq_zero_of_notMem_tsupport fun h => ?_⟩
  have := hT h
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at this
  exact absurd this (not_lt.mpr ((le_max_left _ _).trans hy))

/-- The integral of `f(x-y)/y` over `|y| > ε`. -/
def cutIntegral (f : ℝ → ℂ) (x ε : ℝ) : ℂ := ∫ y in {y : ℝ | ε < |y|}, f (x - y) / y

/-- The Hilbert transform: `1/π` times the limit of the integrals over `|y| > ε`. -/
def hilbert (f : ℝ → ℂ) (x : ℝ) : ℂ := 1 / π * limUnder (𝓝[>] 0) (cutIntegral f x)

/-- At a point away from the support the integral converges absolutely. -/
lemma far {f : ℝ → ℂ} {x δ : ℝ} (hδ : 0 < δ) (h : ∀ y, |x - y| < δ → f y = 0) :
    Tendsto (cutIntegral f x) (𝓝[>] 0) (𝓝 (∫ y, f y / (x - y))) ∧
      hilbert f x = 1 / π * ∫ y, f y / (x - y) := by
  have e : cutIntegral f x =ᶠ[𝓝[>] 0] fun _ => ∫ y, f y / (x - y) := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
    rw [cutIntegral, setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_,
      ← integral_sub_left_eq_self (fun y => f y / ((x : ℂ) - y)) volume x]
    · exact integral_congr_ae (.of_forall fun y => by simp)
    · have : |y| ≤ ε := not_lt.mp hy
      rw [h _ (by rw [sub_sub_cancel]; linarith [hε.2]), zero_div]
  have t := (tendsto_const_nhds (x := ∫ y, f y / ((x : ℂ) - y))).congr' e.symm
  exact ⟨t, by rw [hilbert, t.limUnder_eq]⟩

end Arche.Lessons.SobolevSpaces.HilbertTransformDef

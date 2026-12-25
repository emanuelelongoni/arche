import Arche.Lessons.First.W5Operators.Continuous
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.ContinuousMap.Algebra

set_option autoImplicit false

/-!
# Reading off one value of a function

Certifies `ana.operators.eg-point-value`. The space `C([0,1])` is `C(Icc 0 1, ℝ)`. To integrate `f`
it is continued to the line by the constants `f(0)` and `f(1)`, which does not matter on `[0,1]`.
The rules for the integral are taken from Mathlib, as the prose takes them from `ana.integral.rules`.
-/

namespace Arche.Lessons.First.W5Operators.PointValue

open Set MeasureTheory intervalIntegral
open Arche.Lessons.First.W5Near.NormMetric (IsNorm)
open Arche.Lessons.First.W5Operators.Continuous

/-- The space of the continuous functions `f : [0,1] → ℝ`. -/
abbrev Space : Type := C(Icc (0 : ℝ) 1, ℝ)

/-- `f` as a function on the line, constant on both sides of `[0,1]`. -/
noncomputable def ext (f : Space) : ℝ → ℝ := IccExtend zero_le_one f

theorem ext_apply (f : Space) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : ext f x = f ⟨x, hx⟩ :=
  IccExtend_of_mem _ _ hx

theorem ext_continuous (f : Space) : Continuous (ext f) := f.continuous.Icc_extend'

theorem ext_integrable (f : Space) : IntervalIntegrable (ext f) volume 0 1 :=
  (ext_continuous f).intervalIntegrable 0 1

theorem abs_integrable (f : Space) : IntervalIntegrable (fun x => |ext f x|) volume 0 1 :=
  (ext_continuous f).abs.intervalIntegrable 0 1

/-- `e(f) = f(0)`. -/
def value : Space →ₗ[ℝ] ℝ where
  toFun f := f ⟨0, left_mem_Icc.2 zero_le_one⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `I(f) = ∫₀¹ f(x) dx`. -/
noncomputable def mean : Space →ₗ[ℝ] ℝ where
  toFun f := ∫ x in (0 : ℝ)..1, ext f x
  map_add' f g := integral_add (ext_integrable f) (ext_integrable g)
  map_smul' t f := intervalIntegral.integral_const_mul t (ext f)

/-- `‖f‖`, the largest `|f(x)|`. -/
noncomputable def maxNorm (f : Space) : ℝ := sSup (range fun x => |f x|)

/-- `‖f‖' = ∫₀¹ |f(x)| dx`. -/
noncomputable def meanNorm (f : Space) : ℝ := ∫ x in (0 : ℝ)..1, |ext f x|

theorem maxNorm_isGreatest (f : Space) : IsGreatest (range fun x => |f x|) (maxNorm f) :=
  (isCompact_range f.continuous.abs).isGreatest_sSup
    ⟨_, ⟨0, left_mem_Icc.2 zero_le_one⟩, rfl⟩

theorem le_maxNorm (f : Space) (x : Icc (0 : ℝ) 1) : |f x| ≤ maxNorm f :=
  (maxNorm_isGreatest f).2 ⟨x, rfl⟩

theorem maxNorm_isNorm : IsNorm ℝ maxNorm := by
  refine ⟨fun f => (abs_nonneg _).trans (le_maxNorm f ⟨0, left_mem_Icc.2 zero_le_one⟩),
    fun f h => ContinuousMap.ext fun x => abs_nonpos_iff.1 ((le_maxNorm f x).trans h.le),
    fun t f => ?_, fun f g => ?_⟩
  · obtain ⟨⟨x, ex⟩, -⟩ := maxNorm_isGreatest (t • f)
    obtain ⟨⟨y, ey⟩, -⟩ := maxNorm_isGreatest f
    refine le_antisymm ?_ ?_
    · rw [← ex]
      simp only [smul_apply, smul_eq_mul, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (le_maxNorm f x) (abs_nonneg t)
    · rw [← ey, Real.norm_eq_abs, ← abs_mul]
      exact le_maxNorm (t • f) y
  · obtain ⟨⟨x, ex⟩, -⟩ := maxNorm_isGreatest (f + g)
    rw [← ex]
    exact (abs_add_le _ _).trans (add_le_add (le_maxNorm f x) (le_maxNorm g x))

/-- The integral of `|f|` is a norm: if `f(x) ≠ 0` for some `x`, the integral is positive. -/
theorem meanNorm_isNorm : IsNorm ℝ meanNorm := by
  refine ⟨fun f => integral_nonneg zero_le_one fun _ _ => abs_nonneg _, fun f h => ?_,
    fun t f => ?_, fun f g => ?_⟩
  · by_contra hf
    obtain ⟨x, hx⟩ : ∃ x, f x ≠ 0 := by
      by_contra! H
      exact hf (ContinuousMap.ext H)
    refine (integral_pos zero_lt_one (ext_continuous f).abs.continuousOn
      (fun _ _ => abs_nonneg _) ⟨x, x.2, ?_⟩).ne' h
    rw [ext_apply f x.2]
    exact abs_pos.2 hx
  · rw [meanNorm, meanNorm, ← intervalIntegral.integral_const_mul]
    exact integral_congr fun x _ => abs_mul t (ext f x)
  · rw [meanNorm, meanNorm, meanNorm, ← integral_add (abs_integrable f) (abs_integrable g)]
    exact integral_mono_on zero_le_one (abs_integrable (f + g))
      ((abs_integrable f).add (abs_integrable g)) fun x _ => abs_add_le (ext f x) (ext g x)

/-- `|I(f)| ≤ ‖f‖'`. -/
theorem mean_le_meanNorm (f : Space) : |mean f| ≤ meanNorm f :=
  abs_integral_le_integral_abs zero_le_one

/-- `‖f‖' ≤ ‖f‖`: an integral over `[0,1]` is at most the largest value. -/
theorem meanNorm_le_maxNorm (f : Space) : meanNorm f ≤ maxNorm f := by
  have h : meanNorm f ≤ ∫ _x in (0 : ℝ)..1, maxNorm f :=
    integral_mono_on zero_le_one (abs_integrable f) intervalIntegrable_const fun x hx => by
      rw [ext_apply f hx]; exact le_maxNorm f _
  simpa using h

theorem ext_one (x : ℝ) : ext 1 x = 1 := rfl

/-- For the constant function `1` everything is `1`. -/
theorem at_one : value 1 = 1 ∧ mean 1 = 1 ∧ maxNorm 1 = 1 ∧ meanNorm 1 = 1 := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · change ∫ x in (0 : ℝ)..1, ext 1 x = 1
    simp [ext_one]
  · obtain ⟨⟨x, ex⟩, -⟩ := maxNorm_isGreatest 1
    rw [← ex]; simp
  · simp [meanNorm, ext_one]

/-- The maximum norm: `|e(f)| ≤ ‖f‖` and `|I(f)| ≤ ‖f‖`. -/
theorem serve_max : Serves maxNorm (fun y => |y|) value 1 ∧ Serves maxNorm (fun y => |y|) mean 1 :=
  ⟨⟨zero_le_one, fun f => by rw [one_mul]; exact le_maxNorm f _⟩,
    ⟨zero_le_one, fun f => by
      rw [one_mul]; exact (mean_le_meanNorm f).trans (meanNorm_le_maxNorm f)⟩⟩

/-- The integral as norm: `|I(f)| ≤ ‖f‖'`. -/
theorem serve_mean : Serves meanNorm (fun y => |y|) mean 1 :=
  ⟨zero_le_one, fun f => by rw [one_mul]; exact mean_le_meanNorm f⟩

/-- `fₙ(x) = (1 - x)ⁿ`. -/
def peak (n : ℕ) : Space := ⟨fun x => (1 - (x : ℝ)) ^ n, by fun_prop⟩

theorem value_peak (n : ℕ) : value (peak n) = 1 := by
  change (1 - (0 : ℝ)) ^ n = 1
  simp

theorem meanNorm_peak (n : ℕ) : meanNorm (peak n) = 1 / ((n : ℝ) + 1) := by
  have : meanNorm (peak n) = ∫ x in (0 : ℝ)..1, (1 - x) ^ n := by
    refine integral_congr fun x hx => ?_
    rw [uIcc_of_le zero_le_one] at hx
    rw [ext_apply _ hx]
    exact abs_of_nonneg (pow_nonneg (sub_nonneg.2 hx.2) n)
  rw [this, integral_comp_sub_left (fun x : ℝ => x ^ n) 1]
  simp

/-- `e` is not bounded for the integral norm: no `C` satisfies `1 ≤ C/(n+1)` for all `n`. -/
theorem value_not_bounded : ¬ Bounded meanNorm (fun y => |y|) value := by
  rintro ⟨C, -, hC⟩
  obtain ⟨n, hn⟩ := exists_nat_gt C
  have := hC (peak n)
  simp only [value_peak, meanNorm_peak, abs_one, mul_one_div] at this
  rw [le_div_iff₀ (by positivity)] at this
  linarith

/-- Certifies `ana.operators.eg-point-value`. For the maximum norm `e` and `I` are bounded with the
norm `1`. For the integral norm `I` is bounded with the norm `1`, and `e` is neither bounded nor
continuous. -/
theorem pointValue :
    (IsNorm ℝ maxNorm ∧ (∀ f : Space, IsGreatest (range fun x => |f x|) (maxNorm f)) ∧
      (Bounded maxNorm (fun y => |y|) value ∧ opNorm maxNorm (fun y => |y|) value = 1) ∧
      (Bounded maxNorm (fun y => |y|) mean ∧ opNorm maxNorm (fun y => |y|) mean = 1)) ∧
    (IsNorm ℝ meanNorm ∧
      (Bounded meanNorm (fun y => |y|) mean ∧ opNorm meanNorm (fun y => |y|) mean = 1) ∧
      (∀ n : ℕ, value (peak n) = 1 ∧ meanNorm (peak n) = 1 / ((n : ℝ) + 1)) ∧
      ¬ Bounded meanNorm (fun y => |y|) value) ∧
    ContinuousFor maxNorm_isNorm value ∧ ¬ ContinuousFor meanNorm_isNorm value := by
  obtain ⟨v1, i1, n1, n1'⟩ := at_one
  refine ⟨⟨maxNorm_isNorm, maxNorm_isGreatest, ⟨⟨1, serve_max.1⟩, ?_⟩, ⟨1, serve_max.2⟩, ?_⟩,
    ⟨meanNorm_isNorm, ⟨⟨1, serve_mean⟩, ?_⟩, fun n => ⟨value_peak n, meanNorm_peak n⟩,
      value_not_bounded⟩, ?_, ?_⟩
  · exact opNorm_eq maxNorm_isNorm serve_max.1 n1.le (by simp [v1])
  · exact opNorm_eq maxNorm_isNorm serve_max.2 n1.le (by simp [i1])
  · exact opNorm_eq meanNorm_isNorm serve_mean n1'.le (by simp [i1])
  · exact (continuousFor_iff_bounded maxNorm_isNorm value).2 ⟨1, serve_max.1⟩
  · exact fun h => value_not_bounded ((continuousFor_iff_bounded meanNorm_isNorm value).1 h)

end Arche.Lessons.First.W5Operators.PointValue

import Arche.Lessons.Astra.AnaOdeOSmallGapsAnalysis1.Rotating
import Arche.Lessons.Astra.AnaOdeOSmallGapsAnalysis1.Multipliers
import Arche.Lessons.Astra.AnaOdeOSmallGapsAnalysis1.Average

namespace Arche.Lessons.Astra.AnaOdeOSmallGapsAnalysis1.Instability
noncomputable section

open Set Function Filter Metric Real
open scoped Topology
open Arche.Lessons.Astra.AnaOdeOSmallGapsAnalysis1 Arche.Lessons.Astra.AnaOdeOSmallGapsAnalysis1.Shared
open Arche.Lessons.Astra.AnaContractionOSmallGapsAnalysis1
open Complex (I)

open Global TwoByTwo Average Rotating Multipliers

/-- Step 4. The first-order matrix S tends to the computed integral. -/
theorem first_order : Tendsto S (𝓝 0) (𝓝 M) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have z : Tendsto (fun ε : ℝ => |ε| * π*exp π*π) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun ε : ℝ => |ε| * π*exp π*π) by fun_prop).tendsto 0
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ z
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) zero_lt_one] with ε h
  rw [← average]
  exact estimate (by simpa [mem_ball,Real.dist_eq] using
    (show dist ε 0 ≤ 1 from le_of_lt h))

lemma det_limit : Tendsto (fun ε => det (S ε)) (𝓝 0) (𝓝 (-π^2/16)) := by
  rw [← M_det]
  exact (det_cont.tendsto M).comp first_order

/-- Step 5. The equality holds even at parameter zero. -/
theorem trace_formula (ε : ℝ) :
    trace (X (pump ε) π) = -2 + ε^2 * det (S ε) := by
  have d := wronskian (matrix (pump_cont ε)) π
  rw [at_pi,det_neg,increment] at d
  rw [at_pi,trace_neg,trace_increment]
  linarith

theorem small : ∃ δ > 0, ∀ ε : ℝ, 0 < |ε| → |ε| < δ →
    |ε| ≤ 1 ∧ trace (X (pump ε) π) < -2 := by
  have neg : -π^2/16 < 0 := by exact div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by norm_num)
  obtain ⟨r,p,h⟩ := Metric.mem_nhds_iff.mp
    (show {ε : ℝ | det (S ε) < 0} ∈ 𝓝 0 from det_limit.eventually (gt_mem_nhds neg))
  refine ⟨min r 1,lt_min p zero_lt_one,fun ε a b => ⟨(lt_min_iff.mp b).2.le,?_⟩⟩
  have e : det (S ε) < 0 := h (by
    simp only [mem_ball,Real.dist_eq,sub_zero]
    exact (lt_min_iff.mp b).1)
  rw [trace_formula]
  exact add_lt_of_neg_right _ (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (abs_pos.mp a)) e)

/-- Both multipliers of the actual half-period matrix are negative.
The one that makes the amplitude grow has the larger modulus. -/
theorem signs {ε : ℝ} (a : trace (X (pump ε) π) < -2) :
    let U := X (pump ε) π
    let r := growing (trace U)
    let s := shrinking (trace U)
    r < -1 ∧ -1 < s ∧ s < 0 ∧
    (∃ v : ℂ, v ≠ 0 ∧ U v = r • v) ∧ (∃ w : ℂ, w ≠ 0 ∧ U w = s • w) :=
  both_negative (wronskian (matrix (pump_cont ε)) _) a

/-- The coefficient of the |ε| term in the expanding multiplier.
Taking a square root here requires the absolute value, for both signs. -/
def rate (ε : ℝ) :=
  √(-det (S ε) + ε^2*(det (S ε)/2)^2) - |ε| * det (S ε)/2

theorem rate_limit : Tendsto rate (𝓝 0) (𝓝 (π/4)) := by
  let d := -π^2/16
  have h : Tendsto (fun ε : ℝ => ε) (𝓝 0) (𝓝 0) := tendsto_id
  have k : Tendsto (fun ε => det (S ε)) (𝓝 0) (𝓝 d) := det_limit
  have t := (k.neg.add ((h.pow 2).mul ((k.div_const 2).pow 2))).sqrt.sub
    ((h.abs.mul k).div_const 2)
  have e : √(-d) = π/4 := by
    rw [show -d = (π/4)^2 by unfold d;ring,Real.sqrt_sq (by positivity)]
  unfold rate
  simpa only [zero_pow (by decide : 2 ≠ 0),zero_mul,add_zero,e,abs_zero,zero_div,sub_zero]
    using t

theorem asymptotic (ε : ℝ) :
    growing (trace (X (pump ε) π)) = -(1+|ε| * rate ε) := by
  rw [growing,trace_formula,rate]
  have e (d : ℝ) :
      ((-2+ε^2*d)/2)^2-1 = ε^2 * (-d+ε^2*(d/2)^2) := by ring
  rw [e,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]
  linear_combination (-(det (S ε)/2)) * (sq_abs ε)

/-- In particular no positive eigenvalue is possible for the original
half-period matrix in the unstable range. -/
theorem negative {ε r : ℝ} (a : trace (X (pump ε) π) < -2)
    {v : ℂ} (hv : v ≠ 0) (e : X (pump ε) π v = r • v) : r < 0 := by
  let U := X (pump ε) π
  have d : det U = 1 := wronskian (matrix (pump_cont ε)) π
  change U v = r • v at e
  have f := characteristic U v
  rw [e,map_smul,e,d,smul_smul,smul_smul,← sub_smul] at f
  have g : r*r = trace U*r-1 := smul_left_injective ℝ hv f
  by_contra! h
  have k := mul_nonpos_of_nonpos_of_nonneg (show trace U ≤ 0 from a.le.trans (by norm_num)) h
  nlinarith

end
end Arche.Lessons.Astra.AnaOdeOSmallGapsAnalysis1.Instability

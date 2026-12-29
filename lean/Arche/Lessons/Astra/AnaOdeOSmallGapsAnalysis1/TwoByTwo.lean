import Arche.Lessons.Astra.AnaOdeOSmallGapsAnalysis1.Shared

namespace Arche.Lessons.Astra.AnaOdeOSmallGapsAnalysis1.TwoByTwo
noncomputable section

open Set Function Filter Metric Real
open scoped Topology
open Arche.Lessons.Astra.AnaOdeOSmallGapsAnalysis1 Arche.Lessons.Astra.AnaOdeOSmallGapsAnalysis1.Shared
open Arche.Lessons.Astra.AnaContractionOSmallGapsAnalysis1
open Complex (I)

/-- The two columns give the Wronskian. -/
theorem wronskian {q : ℝ → ℝ} {M : ℝ → Mat} (h : MatrixSolution (law q) M) (t : ℝ) :
    det (M t) = 1 := by
  have d (s : ℝ) : HasDerivAt (fun r => det (M r)) 0 s := by
    have u := h.apply 1 s
    have v := h.apply I s
    refine (((re_d u).mul (im_d v)).sub ((im_d u).mul (re_d v))).congr_deriv ?_
    simp only [law,A_re,A_im]
    ring
  have e := is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt)
    (fun s => (d s).deriv) t 0
  simpa [h.1,det] using e

lemma characteristic (M : Mat) (v : ℂ) :
    M (M v) = trace M • M v - det M • v := by
  apply Complex.ext
  · rw [apply_re M (M v)]
    simp only [Complex.sub_re,Complex.smul_re,smul_eq_mul,trace,det]
    rw [apply_re M v,apply_im M v]
    ring
  · rw [apply_im M (M v)]
    simp only [Complex.sub_im,Complex.smul_im,smul_eq_mul,trace,det]
    rw [apply_re M v,apply_im M v]
    ring

def unit (M : Mat) (h : det M = 1) : Matˣ where
  val := M
  inv := trace M • (1 : Mat) - M
  val_inv := by
    apply ContinuousLinearMap.ext
    intro v
    change M (trace M • v - M v) = v
    rw [map_sub,map_smul,characteristic M v,h,one_smul,sub_sub_cancel]
  inv_val := by
    apply ContinuousLinearMap.ext
    intro v
    simp [characteristic M v,h]

/-- Determinant expansion, including the double scalar term. -/
lemma increment (r : ℝ) (M : Mat) :
    det (1+r • M) = 1+r*trace M+r^2*det M := by
  simp [det,trace]
  ring

lemma trace_increment (r : ℝ) (M : Mat) :
    trace (1+r • M) = 2+r*trace M := by
  simp [trace]
  ring
lemma trace_neg (M : Mat) : trace (-M) = -trace M := by simp [trace]; ring
lemma det_neg (M : Mat) : det (-M) = det M := by simp [det]

end
end Arche.Lessons.Astra.AnaOdeOSmallGapsAnalysis1.TwoByTwo

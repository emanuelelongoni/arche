import Arche.Lessons.Astra.AnaOdeOSmallGapsAnalysis1.Rotation
import Arche.Lessons.Astra.AnaOdeOSmallGapsAnalysis1.TwoByTwo

namespace Arche.Lessons.Astra.AnaOdeOSmallGapsAnalysis1.Rotating
noncomputable section

open Set Function Filter Metric Real
open scoped Topology
open Arche.Lessons.Astra.AnaOdeOSmallGapsAnalysis1 Arche.Lessons.Astra.AnaOdeOSmallGapsAnalysis1.Shared
open Arche.Lessons.Astra.AnaContractionOSmallGapsAnalysis1
open Complex (I)

open Global Rotation TwoByTwo

def Y (ε t : ℝ) : Mat := R (-t)*X (pump ε) t
def perturb (ε t : ℝ) : Mat := ε • K t

lemma sum_law (ε t : ℝ) : law (pump ε) t = A 1 + (ε*cos (2*t)) • B := by
  apply sub_eq_iff_eq_add'.mp
  rw [law,A_difference,pump,add_sub_cancel_left]

lemma split_R (ε t : ℝ) : X (pump ε) t = R t * Y ε t := by
  rw [Y,← mul_assoc,inverse',one_mul]

lemma product (ε t : ℝ) :
    (-(R (-t)*A 1)) * X (pump ε) t + R (-t)*(law (pump ε) t * X (pump ε) t)
      = perturb ε t * Y ε t := by
  rw [sum_law,add_mul,mul_add,neg_mul (R (-t)*A 1) (X (pump ε) t),mul_assoc,neg_add_cancel_left]
  rw [left_scale,right_scale,perturb,K,N,left_scale,left_scale,mul_smul]
  congr 2
  rw [mul_assoc,mul_assoc,← split_R]

theorem transformed (ε : ℝ) : MatrixSolution (perturb ε) (Y ε) := by
  constructor
  · rw [Y,neg_zero,R_zero,one_mul,(matrix (pump_cont ε)).1]
  intro t
  have h := (R_deriv_inv t).clm_comp ((matrix (pump_cont ε)).2 t)
  exact h.congr_deriv (product ε t)

@[fun_prop] lemma perturb_cont (ε : ℝ) : Continuous (perturb ε) := by unfold perturb;fun_prop

lemma perturb_norm (ε t : ℝ) : ‖perturb ε t‖ ≤ |ε| := by
  rw [perturb,norm_smul,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (K_le _)

lemma still : MatrixSolution (fun _ => 0) (fun _ => 1) := by
  refine ⟨rfl,fun t => ?_⟩
  simpa using hasDerivAt_const t (1:Mat)

/-- Changed-law (b) with the zero matrix as comparison. -/
theorem error {ε t : ℝ} (m : |ε| ≤ 1) (ht : t ∈ Icc 0 π) :
    ‖Y ε t - 1‖ ≤ |ε| * π*exp π := by
  have d := Operator.bound (A := fun _ => (0:Mat)) (B := perturb ε)
    (L := 0) (ε := |ε|) ht.1 continuousOn_const (perturb_cont _).continuousOn
    (fun _ _ => by simp) (fun s _ => by simpa using perturb_norm ε s)
    (still.fundamental t) ((transformed ε).fundamental t)
  rw [norm_sub_rev]
  simp only [sub_zero,mul_zero,zero_add] at d
  refine d.trans (mul_le_mul (mul_le_mul_of_nonneg_left ht.2 (abs_nonneg _))
    (Real.exp_le_exp.mpr ?_) (exp_pos _).le (by positivity))
  exact (mul_le_of_le_one_left ht.1 m).trans ht.2

open intervalIntegral

/-- S is defined also at zero, without division by the parameter. -/
def S (ε : ℝ) : Mat := ∫ t in (0:ℝ)..π, K t * Y ε t

theorem at_pi (ε : ℝ) : X (pump ε) π = -(1 + ε • S ε) := by
  have hc : Continuous (fun t => perturb ε t * Y ε t) :=
    (perturb_cont _).mul (transformed ε).cont
  have h := integral_eq_sub_of_hasDerivAt (a := 0) (b := π)
    (fun t _ => (transformed ε).2 t) (hc.intervalIntegrable _ _)
  simp only [perturb,left_scale,integral_smul,(transformed ε).1] at h
  have m : Y ε π = 1 + ε • S ε := sub_eq_iff_eq_add'.mp h.symm
  rw [split_R,R_pi,m]
  exact neg_one_mul (1 + ε • S ε)

theorem remainder (ε : ℝ) :
    S ε - (∫ t in (0:ℝ)..π, K t) = ∫ t in (0:ℝ)..π, K t * (Y ε t - 1) := by
  have hc : Continuous (fun t => K t * Y ε t) := K_cont.mul (transformed ε).cont
  rw [S,← integral_sub (hc.intervalIntegrable _ _)
    (K_cont.intervalIntegrable _ _)]
  simp only [mul_sub,mul_one]

theorem estimate {ε : ℝ} (m : |ε| ≤ 1) :
    ‖S ε - (∫ t in (0:ℝ)..π, K t)‖ ≤ |ε| * π*exp π*π := by
  rw [remainder]
  have b (t : ℝ) (ht : t ∈ uIoc 0 π) : ‖K t * (Y ε t-1)‖ ≤ |ε| * π*exp π := by
    rw [uIoc_of_le Real.pi_pos.le] at ht
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (K_le _)).trans
      (error m ⟨ht.1.le,ht.2⟩))
  simpa [abs_of_pos Real.pi_pos] using norm_integral_le_of_norm_le_const b

end
end Arche.Lessons.Astra.AnaOdeOSmallGapsAnalysis1.Rotating

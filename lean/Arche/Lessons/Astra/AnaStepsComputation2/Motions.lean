import Mathlib


namespace Arche.Lessons.Astra.AnaStepsComputation2.Motions

open Filter Topology Set NormedSpace MeasureTheory
noncomputable section
variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E] [NormOneClass E]

def M (A : E) (t : ℝ) := exp (t • A)
@[simp] lemma atZero (A : E) : M A 0 = 1 := by simp [M]
lemma right (A : E) (t : ℝ) : HasDerivAt (M A) (M A t * A) t :=
  hasDerivAt_exp_smul_const A t
lemma left (A : E) (t : ℝ) : HasDerivAt (M A) (A * M A t) t :=
  hasDerivAt_exp_smul_const' A t
lemma back (A : E) (h t : ℝ) :
    HasDerivAt (fun s => M A (h-s)) (-(M A (h-t)*A)) t := by
  simpa [Function.comp_def] using
    (right A (h-t)).scomp t ((hasDerivAt_id' t).const_sub h)
lemma cont (A : E) : Continuous (M A) :=
  continuous_iff_continuousAt.mpr fun t => (right A t).continuousAt

lemma bound (A : E) {s : ℝ} (hs : 0 ≤ s) : ‖M A s‖ ≤ Real.exp (s*‖A‖) := by
  have H (X : E) : ‖exp X‖ ≤ Real.exp ‖X‖ := by
    rw [Real.exp_eq_exp_ℝ]
    apply (expSeries_hasSum_exp (𝕂 := ℝ) X).norm_le_of_bounded
      (expSeries_hasSum_exp (𝕂 := ℝ) ‖X‖)
    intro i
    rw [expSeries_apply_eq, expSeries_apply_eq,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (by positivity),smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (norm_pow_le X i) (by positivity)
  simpa [norm_smul,Real.norm_eq_abs,abs_of_nonneg hs] using H (s • A)

def bracket (A B : E) := A*B-B*A

lemma comm (A B : E) {s : ℝ} (hs : 0 ≤ s) :
    ‖bracket (M A s) B‖ ≤ s * ‖bracket A B‖ * Real.exp (s*‖A‖) := by
  let f := fun r => M A r * B * M A (s-r)
  let g := fun r => M A r * bracket A B * M A (s-r)
  have der (r : ℝ) : HasDerivAt f (g r) r := by
    have d := ((right A r).mul_const B).mul (back A s r)
    convert d using 1
    dsimp [g,bracket]
    noncomm_ring
  have cg : Continuous g := ((cont A |>.mul continuous_const).mul
    ((cont A).comp (continuous_const.sub continuous_id)))
  have eq : bracket (M A s) B = ∫ r in (0:ℝ)..s, g r := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => der r)
      (cg.intervalIntegrable _ _)]
    simp [f,bracket]
  rw [eq]
  let C := ‖bracket A B‖ * Real.exp (s*‖A‖)
  have h (r : ℝ) (hr : r ∈ Ioc 0 s) : ‖g r‖ ≤ C := by
    calc
      _ ≤ (Real.exp (r*‖A‖) * ‖bracket A B‖) * Real.exp ((s-r)*‖A‖) := by
        dsimp [g]
        exact (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right (bound A hr.1.le) (norm_nonneg _)))
          (bound A (sub_nonneg.mpr hr.2)) (norm_nonneg _) (by positivity))
      _ = C := by
        rw [mul_comm (Real.exp _),mul_assoc,← Real.exp_add]
        unfold C
        ring_nf
  refine (intervalIntegral.norm_integral_le_of_norm_le (g := fun _ => C) hs
    (Eventually.of_forall h) intervalIntegrable_const).trans ?_
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  exact le_of_eq (by unfold C;ring)

lemma localBound (A B : E) {h : ℝ} (hh : 0 ≤ h) :
    ‖M (A+B) h - M A h*M B h‖ ≤ h^2/2 * ‖bracket A B‖ * Real.exp (h*(‖A‖+‖B‖)) := by
  let f := fun s => M (A+B) (h-s) * (M A s * M B s)
  let g := fun s => M (A+B) (h-s) * bracket (M A s) B * M B s
  have der (s : ℝ) : HasDerivAt f (g s) s := by
    have d := (back (A+B) h s).mul ((left A s).mul (left B s))
    convert d using 1
    dsimp [g,bracket,Pi.mul_apply]
    noncomm_ring
  have cg : Continuous g := by
    unfold g bracket
    have ca := cont A
    have cb := cont B
    have cc := cont (A+B)
    fun_prop
  rw [norm_sub_rev,show M A h*M B h - M (A+B) h = ∫ s in (0:ℝ)..h, g s by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => der s) (cg.intervalIntegrable _ _)]
    simp [f]]
  let C := ‖bracket A B‖ * Real.exp (h*(‖A‖+‖B‖))
  have p (s : ℝ) (hs : s ∈ Ioc 0 h) : ‖g s‖ ≤ s*C := by
    have hs0 := hs.1.le
    have rem := sub_nonneg.mpr hs.2
    have b := (bound (A+B) rem).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (norm_add_le A B) rem))
    calc
      _ ≤ Real.exp ((h-s)*(‖A‖+‖B‖)) * (s * ‖bracket A B‖ * Real.exp (s*‖A‖)) *
          Real.exp (s*‖B‖) := by
        dsimp [g]
        exact (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
          (mul_le_mul b (comm A B hs0) (norm_nonneg _) (by positivity)))
          (bound B hs0) (norm_nonneg _) (by positivity))
      _ = s*C := by
        unfold C
        rw [show h*(‖A‖+‖B‖) = (h-s)*(‖A‖+‖B‖)+s*‖A‖+s*‖B‖ by ring,
          Real.exp_add,Real.exp_add]
        ring
  refine (intervalIntegral.norm_integral_le_of_norm_le (g := fun s => s*C) hh
    (Eventually.of_forall p) ((continuous_id.mul continuous_const).intervalIntegrable _ _)).trans ?_
  rw [intervalIntegral.integral_mul_const,integral_id]
  exact le_of_eq (by unfold C;ring)

end

end Arche.Lessons.Astra.AnaStepsComputation2.Motions

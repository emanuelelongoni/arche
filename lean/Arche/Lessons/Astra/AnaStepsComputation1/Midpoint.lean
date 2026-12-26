import Mathlib
import Arche.Lessons.Astra.AnaStepsComputation1.OneStep
namespace Arche.Lessons.Astra.AnaStepsComputation1.Midpoint
open Set Real
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {a b M : ℝ} {y v w j : ℝ → V}

def D (y v : ℝ → V) (a b : ℝ) :=
  ∀ s ∈ Icc a b, HasDerivWithinAt y (v s) (Icc a b) s

/-- Compare the variation with a scalar antiderivative. -/
lemma variation (hab : a ≤ b) (hy : D y v a b) (B B' : ℝ → ℝ)
    (hB : ∀ s, HasDerivAt B (B' s) s) (bound : ∀ s ∈ Icc a b, ‖v s‖ ≤ B' s) :
    ‖y b - y a‖ ≤ B b - B a := by
  apply image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := fun s => y s - y a) (f' := v) (B := fun s => B s - B a) (B' := B')
    (a := a) (b := b) _ _ _ _ _ (right_mem_Icc.mpr hab)
  · exact fun s hs => ((hy s hs).sub_const _).continuousWithinAt
  · exact fun s hs => ((hy s (Ico_subset_Icc_self hs)).sub_const _).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hs)
  · simp
  · exact fun s => (hB s).sub_const _
  · exact fun s hs => bound s (Ico_subset_Icc_self hs)

lemma second (hab : a ≤ b) (hy : D y v a b) (hv : D v w a b)
    (hw : ∀ s ∈ Icc a b, ‖w s‖ ≤ M) :
    ‖y b - (y a + (b-a) • v a)‖ ≤ (b-a)^2/2*M := by
  have dh : D (fun s => y s + (b-s) • v s) (fun s => (b-s) • w s) a b := by
    intro s hs
    convert (hy s hs).add (((hasDerivAt_id' s).const_sub b).hasDerivWithinAt.smul (hv s hs)) using 1
    module
  have h := variation hab dh (fun s => -(b-s)^2/2*M) (fun s => (b-s)*M)
    (fun s => by
      convert (((((hasDerivAt_id' s).const_sub b).pow 2).neg).div_const 2).mul_const M using 1
      ring)
    (fun s hs => by
      rw [norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr hs.2)]
      exact mul_le_mul_of_nonneg_left (hw s hs) (sub_nonneg.mpr hs.2))
  simpa [neg_div] using h

lemma third (hab : a ≤ b) (hy : D y v a b) (hv : D v w a b) (hw : D w j a b)
    (hj : ∀ s ∈ Icc a b, ‖j s‖ ≤ M) :
    ‖y b - (y a + (b-a) • v a + ((b-a)^2/2) • w a)‖ ≤ (b-a)^3/6*M := by
  have dh : D (fun s => y s + (b-s) • v s + ((b-s)^2/2) • w s)
      (fun s => ((b-s)^2/2) • j s) a b := by
    intro s hs
    have d := (hasDerivAt_id' s).const_sub b
    convert ((hy s hs).add (d.hasDerivWithinAt.smul (hv s hs))).add
      (((d.pow 2).div_const 2).hasDerivWithinAt.smul (hw s hs)) using 1
    module
  have h := variation hab dh (fun s => -(b-s)^3/6*M) (fun s => (b-s)^2/2*M)
    (fun s => by
      convert (((((hasDerivAt_id' s).const_sub b).pow 3).neg).div_const 6).mul_const M using 1
      ring)
    (fun s hs => by
      rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (b-s)^2/2)]
      exact mul_le_mul_of_nonneg_left (hj s hs) (by positivity))
  simpa [neg_div] using h

end
end Arche.Lessons.Astra.AnaStepsComputation1.Midpoint

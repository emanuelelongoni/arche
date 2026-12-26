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
    simp only [Pi.pow_apply]
    module
  have h := variation hab dh (fun s => -(b-s)^3/6*M) (fun s => (b-s)^2/2*M)
    (fun s => by
      convert (((((hasDerivAt_id' s).const_sub b).pow 3).neg).div_const 6).mul_const M using 1
      ring)
    (fun s hs => by
      rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (b-s)^2/2)]
      exact mul_le_mul_of_nonneg_left (hj s hs) (by positivity))
  simpa [neg_div] using h

variable {f : V → V} {M₀ M₂ L h T : ℝ}

lemma trueStep (hf : ContDiff ℝ 2 f) (h0 : ∀ x, ‖f x‖ ≤ M₀)
    (h1 : ∀ x, ‖fderiv ℝ f x‖ ≤ L)
    (h2 : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M₂)
    (hab : a ≤ b) (hy : D y (f ∘ y) a b) :
    ‖y b - (y a + (b-a) • f (y a) + ((b-a)^2/2) • fderiv ℝ f (y a) (f (y a)))‖ ≤
      (b-a)^3/6*(M₂*M₀^2 + L^2*M₀) := by
  let A := fderiv ℝ f
  let B := fderiv ℝ A
  let v := f ∘ y
  let w := fun s => A (y s) (v s)
  let j := fun s => B (y s) (v s) (v s) + A (y s) (w s)
  have hv : D v w a b := fun s hs =>
    (hf.differentiable (by norm_num) (y s)).hasFDerivAt.comp_hasDerivWithinAt s (hy s hs)
  have ha : Differentiable ℝ A :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable le_rfl
  have hw : D w j a b := fun s hs =>
    ((ha (y s)).hasFDerivAt.comp_hasDerivWithinAt s (hy s hs)).clm_apply (hv s hs)
  refine third hab hy hv hw ?_
  have hl := (norm_nonneg _).trans (h1 0)
  have hm := (norm_nonneg _).trans (h2 0)
  intro s _
  apply (norm_add_le _ _).trans
  rw [sq,sq,← mul_assoc, mul_assoc L]
  apply add_le_add
  · apply ((B (y s) (v s)).le_opNorm _).trans
    exact mul_le_mul (((B (y s)).le_opNorm _).trans
      (mul_le_mul (h2 _) (h0 _) (norm_nonneg _) hm)) (h0 _) (norm_nonneg _)
      (mul_nonneg hm ((norm_nonneg _).trans (h0 _)))
  · apply ((A (y s)).le_opNorm _).trans
    exact mul_le_mul (h1 _) (((A (y s)).le_opNorm _).trans
      (mul_le_mul (h1 _) (h0 _) (norm_nonneg _) hl)) (norm_nonneg _) hl

lemma stage (hf : ContDiff ℝ 2 f) (h0 : ∀ x, ‖f x‖ ≤ M₀)
    (h2 : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M₂)
    (hh : 0 ≤ h) (x : V) :
    ‖f (x + h • f x) - (f x + h • fderiv ℝ f x (f x))‖ ≤ h^2/2*(M₂*M₀^2) := by
  let u := fun s : ℝ => x + s • f x
  let A := fderiv ℝ f
  let B := fderiv ℝ A
  let v := fun s => A (u s) (f x)
  let w := fun s => B (u s) (f x) (f x)
  have hu : ∀ s, HasDerivAt u (f x) s := fun s => by
    simpa [u] using ((hasDerivAt_id' s).smul_const (f x)).const_add x
  have dy : D (f ∘ u) v 0 h := fun s _ =>
    ((hf.differentiable (by norm_num) (u s)).hasFDerivAt.comp_hasDerivAt s (hu s)).hasDerivWithinAt
  have ha : Differentiable ℝ A :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable le_rfl
  have dv : D v w 0 h := by
    intro s _
    have d := ((ha (u s)).hasFDerivAt.comp_hasDerivAt s (hu s)).clm_apply (hasDerivAt_const s (f x))
    simpa [v,w,B,A,Function.comp_def] using d.hasDerivWithinAt (s := Icc 0 h)
  have hw : ∀ s ∈ Icc 0 h, ‖w s‖ ≤ M₂*M₀^2 := by
    intro s _
    have hm := (norm_nonneg _).trans (h2 x)
    rw [sq,← mul_assoc]
    apply ((B (u s) (f x)).le_opNorm _).trans
    exact mul_le_mul (((B (u s)).le_opNorm _).trans
      (mul_le_mul (h2 _) (h0 _) (norm_nonneg _) hm)) (h0 _) (norm_nonneg _)
      (mul_nonneg hm ((norm_nonneg _).trans (h0 x)))
  simpa [v,u,A] using second hh dy dv hw

end
end Arche.Lessons.Astra.AnaStepsComputation1.Midpoint

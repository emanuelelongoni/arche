import Mathlib

namespace Arche.Lessons.Curves.Nested
open Set Complex
open scoped RealInnerProductSpace
noncomputable section

def T (θ : ℝ → ℝ) (x : ℝ) := exp (θ x * I)
def N (θ : ℝ → ℝ) (x : ℝ) := I * T θ x
def center (γ : ℝ → ℂ) (θ k : ℝ → ℝ) := γ + k⁻¹ • N θ

lemma unitN (θ : ℝ → ℝ) (x : ℝ) : ‖N θ x‖ = 1 := by
  simp [N,T,norm_exp]

lemma normal {S : Set ℝ} {θ : ℝ → ℝ} {x k : ℝ} (h : HasDerivWithinAt θ k S x) :
    HasDerivWithinAt (N θ) ((-k) • T θ x) S x := by
  convert ((h.ofReal_comp.mul_const I).cexp.const_mul I) using 1 <;> try rfl
  simp only [real_smul, ofReal_neg, T]
  linear_combination - (↑k * exp (θ x * I)) * I_sq

lemma direction (d : ℂ) : ∃ e : ℂ, ‖e‖ = 1 ∧ ⟪d,e⟫ = ‖d‖ := by
  by_cases h : d = 0
  · exact ⟨1,norm_one,by simp [h]⟩
  refine ⟨‖d‖⁻¹ • d, ?_, ?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp

/-- geo.curves.nested.proof. Work on the selected subarc in tangent angle coordinates. -/
theorem nested (γ : ℝ → ℂ) (θ k dk : ℝ → ℝ) {s t : ℝ} (hst : s < t)
    (hg : ∀ x ∈ Icc s t, HasDerivWithinAt γ (T θ x) (Icc s t) x)
    (ht : ∀ x ∈ Icc s t, HasDerivWithinAt θ (k x) (Icc s t) x)
    (hk : ∀ x ∈ Icc s t, HasDerivWithinAt k (dk x) (Icc s t) x)
    (hc : ContinuousOn dk (Icc s t))
    (hp : ∀ x ∈ Icc s t, 0 < k x) (hd : ∀ x ∈ Icc s t, 0 < dk x) :
    ‖center γ θ k t - center γ θ k s‖ < (k s)⁻¹ - (k t)⁻¹ ∧
    ∀ z, ‖z - center γ θ k t‖ ≤ (k t)⁻¹ → ‖z - center γ θ k s‖ < (k s)⁻¹ := by
  let c := center γ θ k
  let w := fun x => dk x / k x ^ 2
  have hw (x) (hx : x ∈ Icc s t) : 0 < w x := div_pos (hd x hx) (pow_pos (hp x hx) _)
  have cw : ContinuousOn w (Icc s t) :=
    hc.div ((show ContinuousOn k (Icc s t) from fun x hx =>
      (hk x hx).continuousWithinAt).pow 2)
      (fun x hx => pow_ne_zero _ (hp x hx).ne')
  have dr (x) (hx : x ∈ Icc s t) : HasDerivWithinAt k⁻¹ (-w x) (Icc s t) x := by
    simpa only [w, neg_div] using (hk x hx).inv (hp x hx).ne'
  have dc (x) (hx : x ∈ Icc s t) : HasDerivWithinAt c (w x • -N θ x) (Icc s t) x := by
    convert (hg x hx).add ((dr x hx).smul (normal (ht x hx))) using 1 <;> try rfl
    simp [(hp x hx).ne', neg_smul]
  obtain ⟨e,he,hed⟩ := direction (c t - c s)
  let f := fun x => w x * ⟪-N θ x,e⟫
  have cn : ContinuousOn (N θ) (Icc s t) := fun x hx =>
    (normal (ht x hx)).continuousWithinAt
  have cf : ContinuousOn f (Icc s t) := cw.mul (cn.neg.inner continuousOn_const)
  have df (x) (hx : x ∈ Icc s t) :
      HasDerivWithinAt (fun u => ⟪c u,e⟫) (f x) (Icc s t) x := by
    simpa only [inner_zero_right,zero_add,real_inner_smul_left,f] using
      (dc x hx).inner ℝ (hasDerivWithinAt_const x _ e)
  have hf : (∫ x in s..t, f x) = ‖c t - c s‖ := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst.le
      (fun x hx => (df x hx).continuousWithinAt)
      (fun x hx => (df x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2))
      (cf.intervalIntegrable_of_Icc hst.le), ← inner_sub_left, hed]
  have hi : (∫ x in s..t, w x) = (k s)⁻¹ - (k t)⁻¹ := by
    have d := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f' := fun x => -w x) hst.le (fun x hx => (dr x hx).continuousWithinAt)
      (fun x hx => (dr x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2))
      (cw.neg.intervalIntegrable_of_Icc hst.le)
    rw [intervalIntegral.integral_neg, Pi.inv_apply, Pi.inv_apply] at d
    linarith
  have bound (x : ℝ) : ⟪-N θ x,e⟫ ≤ 1 := by
    simpa [he,unitN] using real_inner_le_norm (-N θ x) e
  have strict : ∃ x ∈ Icc s t, f x < w x := by
    by_contra! h
    have same (x) (hx : x ∈ Icc s t) : -N θ x = e := by
      apply (inner_eq_one_iff_of_norm_eq_one (𝕜 := ℝ) (x := -N θ x) (by rw [norm_neg,unitN]) he).mp
      exact le_antisymm (bound x) (le_of_mul_le_mul_left
        (by rw [mul_one]; exact h x hx) (hw x hx))
    obtain ⟨x,h1,h2⟩ := exists_between hst
    have hx : x ∈ Icc s t := ⟨h1.le,h2.le⟩
    have dz : HasDerivAt (N θ) 0 x := by
      apply (hasDerivAt_const x (-e)).congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds h1 h2] with u hu
      exact neg_eq_iff_eq_neg.mp (same u (Ioo_subset_Icc_self hu))
    exact (smul_ne_zero (neg_ne_zero.mpr (hp x hx).ne') (exp_ne_zero _))
      (((normal (ht x hx)).hasDerivAt (Icc_mem_nhds h1 h2)).unique dz)
  have dist : ‖c t - c s‖ < (k s)⁻¹ - (k t)⁻¹ := by
    rw [← hf, ← hi]
    exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      hst cf cw (fun x hx => mul_le_of_le_one_right (hw x (Ioc_subset_Icc_self hx)).le
        (bound x)) strict
  refine ⟨dist, fun z hz => ?_⟩
  change ‖z - c t‖ ≤ _ at hz
  exact lt_of_le_of_lt (norm_sub_le_norm_sub_add_norm_sub z (c t) (c s)) (by linarith)
end

end Arche.Lessons.Curves.Nested

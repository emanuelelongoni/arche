import Mathlib

open Set Filter Topology
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaContractLagrangePriceOfAFence2.Pull

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

def lag (f : E → ℝ) (v : ι → E →L[ℝ] ℝ) (c w : ι → ℝ) (x : E) :=
  f x + ∑ i, w i * (v i x + c i)

private lemma level {F : E → ℝ} {p : E} (cv : ConvexOn ℝ univ F)
    (d : HasFDerivAt F (0 : E →L[ℝ] ℝ) p) (x : E) : F p ≤ F x := by
  apply sub_nonneg.mp
  have lim := (d.hasLineDerivAt (x-p)).tendsto_slope_zero_right
  simp only [show (0 : E →L[ℝ] ℝ) (x-p) = 0 by rfl,smul_eq_mul] at lim
  apply le_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with t ht hu
  change 0 < t at ht
  have h := cv.2 (mem_univ p) (mem_univ x) (sub_nonneg.mpr (le_of_lt hu))
    ht.le (sub_add_cancel 1 t)
  rw [show (1-t) • p + t • x = p + t • (x-p) by module] at h
  simp only [smul_eq_mul] at h
  rw [inv_mul_le_iff₀ ht]
  linarith

theorem certificate :
    (∀ (f : E → ℝ) (v : ι → E →L[ℝ] ℝ) (c w : ι → ℝ) (p : E),
      ConvexOn ℝ univ f → DifferentiableAt ℝ f p →
      fderiv ℝ f p + ∑ i, w i • v i = 0 →
      (∀ i, w i * (v i p + c i) = 0) →
      ConvexOn ℝ univ (lag f v c w) ∧
      HasFDerivAt (lag f v c w) (0 : E →L[ℝ] ℝ) p ∧
      (∀ x, lag f v c w p ≤ lag f v c w x) ∧ lag f v c w p = f p) ∧
    (∀ w g : ℝ, w < 0 → g ≤ 0 → 0 ≤ w*g) ∧
    (let f : ℝ → ℝ := id
     let g : ℝ → ℝ := id
     let w : ℝ := -1
     ConvexOn ℝ univ f ∧ Differentiable ℝ f ∧
     g 0 ≤ 0 ∧ deriv f 0 + w * deriv g 0 = 0 ∧ w * g 0 = 0 ∧
     g (-1) ≤ 0 ∧ 0 < w * g (-1) ∧ f (-1) < f (-1) + w*g (-1) ∧ f (-1) < f 0) := by
  refine ⟨?_,fun _ _ h k => mul_nonneg_of_nonpos_of_nonpos h.le k,?_⟩
  · intro f v c w p cf df stat slack
    have cv : ConvexOn ℝ univ (lag f v c w) := by
      refine ⟨convex_univ,?_⟩
      intro x hx y hy a b ha hb hab
      have eq (i : ι) : w i * (v i (a • x + b • y) + c i) =
          a * (w i * (v i x + c i)) + b * (w i * (v i y + c i)) := by
        simp only [map_add, map_smul, smul_eq_mul]
        linear_combination -(w i * c i)*hab
      have h := cf.2 hx hy ha hb hab
      simp only [lag,eq,Finset.sum_add_distrib,← Finset.mul_sum,smul_eq_mul] at h ⊢
      linarith
    have d : HasFDerivAt (lag f v c w) (0 : E →L[ℝ] ℝ) p := by
      rw [← stat]
      exact df.hasFDerivAt.add (HasFDerivAt.fun_sum fun i _ =>
        ((v i).hasFDerivAt.add_const (c i)).const_smul (w i))
    exact ⟨cv,d,level cv d,by simp [lag,slack]⟩
  · exact ⟨convexOn_id convex_univ, differentiable_id, by norm_num⟩

end Arche.Lessons.Astra.ClaimsDevAnaContractLagrangePriceOfAFence2.Pull

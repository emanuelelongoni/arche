import Arche.Lessons.Astra.ClaimsDevAnaContractLagrangePriceOfAFence1.Tangent

open Set
namespace Arche.Lessons.Astra.ClaimsDevAnaContractLagrangePriceOfAFence1.Convex

theorem certificate {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    {f : E → ℝ} {g : ι → E → ℝ} {p : E} (w : ι → ℝ)
    (cf : ConvexOn ℝ univ f) (cg : ∀ i, ConvexOn ℝ univ (g i))
    (df : DifferentiableAt ℝ f p) (dg : ∀ i, DifferentiableAt ℝ (g i) p)
    (feasible : ∀ i, g i p ≤ 0) (nw : ∀ i, 0 ≤ w i)
    (slack : ∀ i, w i * g i p = 0)
    (stationary : fderiv ℝ f p + ∑ i, w i • fderiv ℝ (g i) p = 0) :
    IsLeast (f '' {x | ∀ i, g i x ≤ 0}) (f p) ∧
    ∀ (k : ι) (t : ℝ), 0 ≤ t → ∀ x, g k x ≤ t →
      (∀ i, i ≠ k → g i x ≤ 0) → f p - w k * t ≤ f x := by
  classical
  let L := f + ∑ i, w i • g i
  have cv : ConvexOn ℝ univ L := by
    refine ⟨convex_univ, ?_⟩
    intro x hx y hy a b ha hb ab
    have s := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      ((cg i).smul (nw i)).2 hx hy ha hb ab
    have e := add_le_add (cf.2 hx hy ha hb ab) s
    simp only [L, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum] at e ⊢
    linarith
  have d : HasFDerivAt L (0 : E →L[ℝ] ℝ) p := by
    have h := df.hasFDerivAt.add (HasFDerivAt.sum (u := Finset.univ)
      (fun i _ => (dg i).hasFDerivAt.const_smul (w i)))
    rw [stationary] at h
    exact h
  have lower (x : E) : f p ≤ f x + ∑ i, w i * g i x := by
    simpa [L, Finset.sum_apply, slack] using Tangent.certificate cv d x
  refine ⟨?_, ?_⟩
  · refine ⟨⟨p, feasible, rfl⟩, ?_⟩
    rintro _ ⟨x,hx,rfl⟩
    change ∀ i, g i x ≤ 0 at hx
    exact (lower x).trans (add_le_of_nonpos_right (Finset.sum_nonpos fun i _ =>
      mul_nonpos_of_nonneg_of_nonpos (nw i) (hx i)))
  intro k t _ x hk hx
  have le : ∑ i, w i * g i x ≤ w k * t := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    exact (add_le_of_nonpos_right (Finset.sum_nonpos fun i hi =>
      mul_nonpos_of_nonneg_of_nonpos (nw i) (hx i (Finset.mem_erase.mp hi).1))).trans
      (mul_le_mul_of_nonneg_left hk (nw k))
  linarith [lower x]

end Arche.Lessons.Astra.ClaimsDevAnaContractLagrangePriceOfAFence1.Convex

import Mathlib

open Filter Topology

namespace Arche.Lessons.Astra.ClaimsDevAnaContractImplicitFunctionLinesThatCross1.Shared

lemma root {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : E × ℝ → ℝ) (a : E) (r p : ℝ) (smooth : ContDiffAt ℝ 1 F (a, r))
    (h : F (a, r) = 0) (d : HasDerivAt (fun t => F (a, t)) p r) (hp : p ≠ 0) :
    ∃ g : E → ℝ, g a = r ∧ ∀ᶠ x in 𝓝 a, DifferentiableAt ℝ g x ∧ F (x, g x) = 0 := by
  have eq : (fderiv ℝ F (a,r) ∘L .inr ℝ E ℝ) =
      ContinuousLinearMap.toSpanSingleton ℝ p := by
    have d₁ := (smooth.differentiableAt (by simp)).hasFDerivAt
    have d₂ : HasFDerivAt (fun t : ℝ => (a, t)) (.inr ℝ E ℝ) r := hasFDerivAt_prodMk_right a r
    exact (d₁.comp r d₂).unique d.hasFDerivAt
  have inv : (fderiv ℝ F (a,r) ∘L .inr ℝ E ℝ).IsInvertible := by
    rw [eq]
    refine ⟨ContinuousLinearEquiv.smulLeft (Units.mk0 _ hp), ?_⟩
    ext; simp
  refine ⟨smooth.implicitFunction (by simp) inv, smooth.implicitFunction_apply_self (by simp) inv, ?_⟩
  filter_upwards [smooth.eventually_apply_implicitFunction (by simp) inv,
    (smooth.contDiffAt_implicitFunction (by simp) inv).eventually (by simp)] with x he hc
  exact ⟨hc.differentiableAt (by simp), he.trans h⟩

end Arche.Lessons.Astra.ClaimsDevAnaContractImplicitFunctionLinesThatCross1.Shared

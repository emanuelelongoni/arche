import Mathlib
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevAnaContractLagrangePriceOfAFence1.Price
open Set Real

lemma price {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : E → ℝ) (a : ℝ → E) (c l : ℝ)
    (df : DifferentiableAt ℝ f (a c)) (dg : DifferentiableAt ℝ g (a c))
    (da : DifferentiableAt ℝ a c) (h : ∀ᶠ t in 𝓝 c, g (a t) = t)
    (e : fderiv ℝ f (a c) = l • fderiv ℝ g (a c)) :
    HasDerivAt (f ∘ a) l c := by
  have eq : (g ∘ a) =ᶠ[𝓝 c] id := h
  have k := (dg.hasFDerivAt.comp_hasDerivAt c da.hasDerivAt).unique
    ((hasDerivAt_id c).congr_of_eventuallyEq eq)
  have d := df.hasFDerivAt.comp_hasDerivAt c da.hasDerivAt
  rw [e] at d
  change HasDerivAt (f ∘ a) (l * (fderiv ℝ g (a c)) (deriv a c)) c at d
  rwa [k,mul_one] at d

theorem certificate : (type_of% @price) ∧
    (∀ c : ℝ, 0 < c → IsGreatest {v | ∃ x y : ℝ, x^2 + y^2 = c ∧ x + 2*y = v} (√(5*c))) ∧
    HasDerivAt (fun c : ℝ => √(5*c)) (1/2) 5 := by
  refine ⟨@price,?_,?_⟩
  · intro c hc
    have e := sq_sqrt (show 0 ≤ 5*c by positivity)
    refine ⟨⟨√(5*c)/5, 2*(√(5*c)/5),by nlinarith,by ring⟩,?_⟩
    rintro _ ⟨x,y,h,rfl⟩
    exact le_sqrt_of_sq_le (by nlinarith [sq_nonneg (2*x-y)])
  · convert (((hasDerivAt_id' (5:ℝ)).const_mul 5).sqrt (by norm_num)) using 1
    norm_num [show √(25:ℝ) = 5 by norm_num]
end Arche.Lessons.Astra.ClaimsDevAnaContractLagrangePriceOfAFence1.Price

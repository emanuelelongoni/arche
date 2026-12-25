import Arche.Lessons.First.W5Exchange.Derivative
import Arche.Lessons.First.W5Exchange.Majorant
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Differentiating a series term by term

Certificate for `ana.exchange.termwise-derivative.proof`. `I` is a bounded interval with more than
one point, open or not, and derivatives are taken within `I`. The terms are numbered from `0`, so
the partial sum after `n` terms is `f₀ + ⋯ + fₙ₋₁`. The majorant criterion and the theorem on the
derivative of a limit are the certified ones of this folder. Mathlib's theorems on the derivative
of a series are not used.
-/

set_option autoImplicit false

open Set Filter Topology Finset
open Arche.Lessons.First.W5Near.Series

namespace Arche.Lessons.First.W5Exchange.TermwiseDerivative

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {I : Set ℝ} {f f' : ℕ → ℝ → V}

/-- The idea. A finite sum may be differentiated term by term. -/
theorem partial_sum_derivative (hd : ∀ k, ∀ x ∈ I, HasDerivWithinAt (f k) (f' k x) I x)
    (n : ℕ) : ∀ x ∈ I,
      HasDerivWithinAt (fun y => ∑ k ∈ range n, f k y) (∑ k ∈ range n, f' k x) I x :=
  fun x hx => HasDerivWithinAt.fun_sum fun k _ => hd k x hx

omit [NormedSpace ℝ V] in
/-- Step 1. The derivatives of the partial sums converge uniformly on `I` to `∑ fₖ'`, by the
majorant criterion for the functions `fₖ'` on `I`. -/
theorem derivatives_uniformly [CompleteSpace V] {M : ℕ → ℝ} {T : ℝ}
    (hb : ∀ k, ∀ x ∈ I, ‖f' k x‖ ≤ M k) (hM : ConvergesTo M T) :
    ∃ g : ℝ → V, (∀ x ∈ I, ConvergesTo (fun k => f' k x) (g x)) ∧
      TendstoUniformlyOn (fun n x => ∑ k ∈ range n, f' k x) g atTop I := by
  classical
  obtain ⟨G, hG, hunif, -⟩ := Majorant.majorant (S := I) (f := fun k x => f' k x)
    (fun k x => hb k x x.2) hM
  -- `G` is defined on `I`; outside `I` the value `0` is chosen.
  have e : (fun x => if h : x ∈ I then G ⟨x, h⟩ else 0) ∘ ((↑) : I → ℝ) = G := by
    ext x
    simp
  refine ⟨fun x => if h : x ∈ I then G ⟨x, h⟩ else 0, fun x hx => ?_, ?_⟩
  · simpa [hx] using (hG ⟨x, hx⟩).2
  · rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe, e]
    exact hunif

/-- **`ana.exchange.termwise-derivative.proof`.** Let `I` be a bounded interval with more than one
point and `V` a real Banach space. Let the `fₖ : I → V` be differentiable with `‖fₖ'(x)‖ ≤ Mₖ` on
`I`, let `∑ Mₖ` converge, and let `∑ fₖ(x₀)` converge for one point `x₀` of `I`. Then `∑ fₖ`
converges uniformly on `I` to a function `F`, and at each `x` in `I` the series `∑ fₖ'(x)`
converges and its sum is the derivative of `F`. -/
theorem termwise_derivative [CompleteSpace V] (hI : I.OrdConnected) (hn : I.Nontrivial)
    (hbd : Bornology.IsBounded I) (hd : ∀ k, ∀ x ∈ I, HasDerivWithinAt (f k) (f' k x) I x)
    {M : ℕ → ℝ} (hM : ∃ T, ConvergesTo M T) (hb : ∀ k, ∀ x ∈ I, ‖f' k x‖ ≤ M k)
    (h₀ : ∃ x₀ ∈ I, ∃ v, ConvergesTo (fun k => f k x₀) v) :
    ∃ F : ℝ → V,
      TendstoUniformlyOn (fun n x => ∑ k ∈ range n, f k x) F atTop I ∧
      (∀ x ∈ I, ConvergesTo (fun k => f k x) (F x)) ∧
      ∀ x ∈ I, ∃ v, ConvergesTo (fun k => f' k x) v ∧ HasDerivWithinAt F v I x := by
  obtain ⟨T, hT⟩ := hM
  -- Step 1.
  obtain ⟨g, hg, hunif⟩ := derivatives_uniformly hb hT
  -- Step 2. The theorem on the derivative of a limit, for the partial sums.
  obtain ⟨F, hF, hder⟩ := Derivative.exchange_derivative hI hn hbd
    (partial_sum_derivative hd) hunif h₀
  exact ⟨F, hF, fun x hx => hF.tendsto_at hx, fun x hx => ⟨g x, hg x hx, hder x hx⟩⟩

end Arche.Lessons.First.W5Exchange.TermwiseDerivative

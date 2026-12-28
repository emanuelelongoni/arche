import Arche.Lessons.ComplexAnalysis.FundamentalAlgebra
namespace Arche.Lessons.Astra.ClaimsDevAnaComplexOpenMappingPinsOnATable2.Lowest
open Arche.Lessons.ComplexAnalysis Polynomial Complex

theorem lowest :
    (∀ f : ℂ → ℂ, Differentiable ℂ f → (∃ z, f z ≠ f 0) →
      ∀ a, (∀ z, ‖f a‖ ≤ ‖f z‖) → f a = 0) ∧
    (∀ p : ℂ[X], 0 < p.natDegree → ∃ a, ∀ z, ‖p.eval a‖ ≤ ‖p.eval z‖) ∧
    Differentiable ℂ exp ∧ (∃ z : ℂ, exp z ≠ exp 0) ∧
    (∀ z : ℂ, exp z ≠ 0) ∧ (∀ z : ℂ, ∃ w : ℂ, ‖exp w‖ < ‖exp z‖) := by
  refine ⟨?_, fun _ h => FundamentalAlgebra.minimum h, differentiable_exp,
    ⟨1, ?_⟩, exp_ne_zero, ?_⟩
  · rintro f hf ⟨w, hw⟩ a h
    by_contra ha
    have pos := norm_pos_iff.mpr ha
    have hn : ∀ z, f z ≠ 0 := fun z => norm_pos_iff.mp (pos.trans_le (h z))
    apply hw
    apply inv_injective
    apply Liouville.coefficients (hf.inv hn) (M := ‖f a‖⁻¹)
    intro z
    rw [Pi.inv_apply,norm_inv]
    simpa only [one_div] using one_div_le_one_div_of_le pos (h z)
  · intro e
    have := congrArg norm e
    simp [norm_exp] at this
  · intro z
    refine ⟨z-1, ?_⟩
    simp [norm_exp]
end Arche.Lessons.Astra.ClaimsDevAnaComplexOpenMappingPinsOnATable2.Lowest


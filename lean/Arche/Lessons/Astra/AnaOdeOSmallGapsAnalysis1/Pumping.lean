import Arche.Lessons.Astra.AnaOdeOSmallGapsAnalysis1.Stable
import Arche.Lessons.Astra.AnaOdeOSmallGapsAnalysis1.Instability
import Arche.Lessons.Astra.AnaOdeOSmallGapsAnalysis1.Height

namespace Arche.Lessons.Astra.AnaOdeOSmallGapsAnalysis1.Pumping
noncomputable section

open Set Function Filter Metric Real
open scoped Topology
open Arche.Lessons.Astra.AnaOdeOSmallGapsAnalysis1 Arche.Lessons.Astra.AnaOdeOSmallGapsAnalysis1.Shared
open Arche.Lessons.Astra.AnaContractionOSmallGapsAnalysis1
open Complex (I)

open Global

/-- Step 6 for every sufficiently small nonzero parameter, of either sign. -/
theorem second_part : ∃ ε₀ > 0, ∀ ε : ℝ, 0 < |ε| → |ε| < ε₀ →
    ∃ x, Solution (pump ε) x ∧ ∀ C : ℝ, ∃ t : ℝ, 0 ≤ t ∧ C < |x t| := by
  obtain ⟨δ,p,h⟩ := Instability.small
  refine ⟨δ,p,fun ε a b => ?_⟩
  obtain ⟨one,neg⟩ := h ε a b
  obtain ⟨m,_,_,⟨v,hv,e⟩,_⟩ := Instability.signs neg
  exact Height.higher one m hv e


/-- For any sufficiently small continuous change of the law on [0,π],
every real eigenvalue of X(π) remains negative. -/
theorem real_negative_near :
    ∃ δ > 0, ∀ q : ℝ → ℝ, Continuous q → (∀ t, |q t-1| ≤ δ) →
      ∀ r : ℝ, ∀ v : ℂ, v ≠ 0 → X q π v = r • v → r < 0 := by
  have hc : Continuous (law (fun _ => 1)) := law_cont continuous_const
  obtain ⟨δ,pδ,good⟩ := Operator.continuity Real.pi_pos.le hc.continuousOn zero_lt_one
  refine ⟨δ,pδ,fun q h near r v nz e => ?_⟩
  have m : ‖R π - X q π‖ < 1 := by
    apply good _ (law_cont h).continuousOn _ _ _ (Rotation.unperturbed.fundamental π)
      ((matrix h).fundamental π)
    intro t _
    exact Rotation.law_near.trans (by rw [abs_sub_comm];exact near t)
  have a := ((R π - X q π).le_opNorm v).trans_lt
    (mul_lt_mul_of_pos_right m (norm_pos_iff.mpr nz))
  change ‖R π v - X q π v‖ < 1*‖v‖ at a
  rw [Rotation.R_pi,e,show (-(1:Mat)) v = -v from rfl,← neg_one_smul ℝ v,
    ← sub_smul,norm_smul,Real.norm_eq_abs] at a
  have b := lt_of_mul_lt_mul_right a (norm_nonneg v)
  linarith [(abs_lt.mp b).1]

/-- Stability away from multiples of π and parametric instability at π.
The period and the differential equation are on all of ℝ. -/
theorem certificate :
    (∀ T : ℝ, 0 < T → (¬∃ k : ℤ, (k:ℝ)*π = T) →
      ∃ δ > 0, ∀ q : ℝ → ℝ, Continuous q → Periodic q T → (∀ t, |q t-1| ≤ δ) →
        ∀ x, Solution q x → Bounded x ∧ Bounded (deriv x)) ∧
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < |ε| → |ε| < ε₀ →
      ∃ x, Solution (fun t => 1+ε*cos (2*t)) x ∧ ∀ C : ℝ, ∃ t : ℝ, 0 ≤ t ∧ C < |x t| :=
  ⟨Stable.first_part,second_part⟩

end
end Arche.Lessons.Astra.AnaOdeOSmallGapsAnalysis1.Pumping

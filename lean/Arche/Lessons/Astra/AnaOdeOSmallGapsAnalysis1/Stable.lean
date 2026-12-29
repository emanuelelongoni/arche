import Arche.Lessons.Astra.AnaOdeOSmallGapsAnalysis1.Periods
import Arche.Lessons.Astra.AnaOdeOSmallGapsAnalysis1.Rotation

namespace Arche.Lessons.Astra.AnaOdeOSmallGapsAnalysis1.Stable
noncomputable section

open Set Function Filter Metric Real
open scoped Topology
open Arche.Lessons.Astra.AnaOdeOSmallGapsAnalysis1 Arche.Lessons.Astra.AnaOdeOSmallGapsAnalysis1.Shared
open Arche.Lessons.Astra.AnaContractionOSmallGapsAnalysis1
open Complex (I)

open Global Rotation Periods

/-- Step 3. Since T is fixed, take a ball around the rotation on which
the trace criterion still holds, then pull it back using changed-law. -/
theorem first_part (T : ℝ) (pos : 0 < T) (avoid : ¬∃ k : ℤ, (k:ℝ)*π = T) :
    ∃ δ > 0, ∀ q : ℝ → ℝ, Continuous q → Periodic q T → (∀ t, |q t-1| ≤ δ) →
      ∀ x, Solution q x → Bounded x ∧ Bounded (deriv x) := by
  have s : sin T ≠ 0 := mt Real.sin_eq_zero_iff.mp avoid
  have strict : |trace (R T)| < 2 := by
    rw [trace_rotation,abs_lt]
    constructor <;> nlinarith [Real.cos_sq_add_sin_sq T,sq_pos_of_ne_zero s,
      sq_nonneg (cos T - 1),sq_nonneg (cos T + 1)]
  have o : IsOpen {M : Mat | |trace M| < 2} := isOpen_lt trace_cont.abs continuous_const
  obtain ⟨η,ηp,small⟩ := Metric.mem_nhds_iff.mp (o.mem_nhds (x := R T) strict)
  have hc : Continuous (law (fun _ => 1)) := law_cont continuous_const
  obtain ⟨δ,pδ,good⟩ := Operator.continuity pos.le hc.continuousOn ηp
  refine ⟨δ,pδ,fun q h p near x hx => stable h p pos (small ?_) hx⟩
  rw [mem_ball,dist_comm,dist_eq_norm]
  apply good _ (law_cont h).continuousOn _ _ _ (unperturbed.fundamental T) ((matrix h).fundamental T)
  intro t _
  exact law_near.trans (by rw [abs_sub_comm];exact near t)

end
end Arche.Lessons.Astra.AnaOdeOSmallGapsAnalysis1.Stable

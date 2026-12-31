import Arche.Lessons.Astra.ClaimsDevProbStatisticsTwoMeansFlatHills2.Capacity
import Arche.Lessons.Astra.ClaimsDevProbStatisticsTwoMeansFlatHills2.Example

/-! The first failure is line three. Keep the two subsequent implications conditional. -/

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevProbStatisticsTwoMeansFlatHills2.Break

open MeasureTheory hiding pdf
open ProbabilityTheory Set Metric Filter
open scoped Topology ENNReal RealInnerProductSpace

set_option maxHeartbeats 600000

open Arche.Lessons.Astra.ClaimsDevProbStatisticsTwoMeansFlatHills2.Shared
variable {d : ℕ}

open Middle Arche.Lessons.Astra.ClaimsDevProbStatisticsTwoMeansFlatHills2.Zero

def shift (w : V d → V d) (x : V d) := x + w x
def midpoint (w : V d → V d) (x : V d) := x + (1/2 : ℝ) • w x
def displacement (w : V d → V d) (t : V d) := ∫ x, ‖w x‖ ^ 2 ∂observe t

lemma midpoint_eq (w : V d → V d) : midpoint w = halfway (shift w) := by
  ext x
  simp [midpoint, halfway, shift]

lemma separation_eq (w : V d → V d) : displacement w = separation (shift w) := by
  funext t
  simp [displacement, separation, shift]

theorem which_line_breaks :
    (∀ (n : ℕ) (w : V n → V n), Safe (shift w) →
      (∀ t, displacement w t / 4 ≤ gain (midpoint w) t) ∧
      (∀ u : V n → ℝ, ContDiff ℝ 1 u → HasCompactSupport u →
        Integrable (fun t => gain (midpoint w) t * u t ^ 2) ∧
        (∫ t, gain (midpoint w) t * u t ^ 2) ≤ 4 * energy u) ∧
      (Cheap n → (∫ t in disc n, gain (midpoint w) t) ≤ 0) ∧
      ((∫ t in disc n, gain (midpoint w) t) ≤ 0 →
        ∃ t ∈ disc n, gain (midpoint w) t = 0 ∧ displacement w t = 0) ∧
      (∀ t, displacement w t = 0 → ∀ᵐ x, w x = 0)) ∧
    (∀ u : V 3 → ℝ, ContDiff ℝ 1 u → HasCompactSupport u → (∀ t ∈ disc 3, u t = 1) →
      4 * Real.pi ≤ energy u) ∧ ¬Cheap 3 ∧
    (∃ w : V 3 → V 3, shift w = Example.james ∧ Safe (shift w) ∧
      (∀ t, cost (shift w) t < 3) ∧ ¬(∀ᵐ x, w x = 0)) := by
  refine ⟨?_, fun _ => Capacity.lower, Capacity.obstruction, ?_⟩
  · intro n w hs
    rw [midpoint_eq, separation_eq]
    obtain ⟨hm, he⟩ := middle hs
    refine ⟨he, Average.gain_bound hm, ball_bound hm, zero_at hs, ?_⟩
    intro t ht
    filter_upwards [agree hs ht] with x hx
    simpa [shift] using hx
  · refine ⟨fun x => Example.james x - x, ?_⟩
    rw [show shift (fun x => Example.james x - x) = Example.james by
      funext x
      exact add_sub_cancel ..]
    obtain ⟨hs, he, ha⟩ := Example.counterexample
    refine ⟨rfl, hs, he, fun h => ha ?_⟩
    filter_upwards [h] with x hx
    exact sub_eq_zero.mp hx

end Arche.Lessons.Astra.ClaimsDevProbStatisticsTwoMeansFlatHills2.Break

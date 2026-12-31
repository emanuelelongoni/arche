import Arche.Lessons.Astra.ClaimsDevProbStatisticsTwoMeansFlatHills2.Middle

/-! The three-dimensional James–Stein counterexample in the same model. -/

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevProbStatisticsTwoMeansFlatHills2.Example

open MeasureTheory hiding pdf
open ProbabilityTheory Set Metric Filter
open scoped Topology ENNReal RealInnerProductSpace

set_option maxHeartbeats 600000

open Arche.Lessons.Astra.ClaimsDevProbStatisticsTwoMeansFlatHills2.Shared
variable {d : ℕ}

open Arche.Lessons.Statistics.SteinParadox

def james (x : V 3) : V 3 := (1 - 1 / nsq x.ofLp) • x

lemma james_measurable : Measurable james := by
  have hm : Measurable (fun x : V 3 => (1 : ℝ) - 1 / nsq x.ofLp) :=
    measurable_const.sub (measurable_const.div (nsq_measurable.comp (WithLp.measurable_ofLp _ _)))
  exact hm.smul measurable_id

lemma james_risk (t : V 3) : Integrable (fun x => ‖james x - t‖ ^ 2) (observe t) ∧
    cost james t < 3 := by
  have eq (x : Fin 3 → ℝ) : (james (WithLp.toLp 2 x)).ofLp = delta 1 x := by
    by_cases hx : x = 0
    · simp [hx, james, delta]
    · ext i
      simp [delta, james, hx]
      norm_num
  obtain ⟨_, _, _, hi, hv, hl, _, _⟩ :=
    steinParadox (d := 3) (by decide) (σ := 1) (by norm_num) t.ofLp
  rw [cost, observe, embedding.integrable_map_iff, embedding.integral_map]
  simp only [Function.comp_def, EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply, eq]
  exact ⟨hi, hv.trans_lt (by simpa using hl)⟩

theorem counterexample : Safe james ∧ (∀ t, cost james t < 3) ∧ ¬(james =ᵐ[volume] id) := by
  refine ⟨⟨james_measurable, fun t => (james_risk t).1,
    fun t => by simpa using (james_risk t).2.le⟩, fun t => (james_risk t).2, ?_⟩
  intro ha
  have he := Middle.cost_eq ha 0
  norm_num at he
  exact (james_risk 0).2.ne he

end Arche.Lessons.Astra.ClaimsDevProbStatisticsTwoMeansFlatHills2.Example

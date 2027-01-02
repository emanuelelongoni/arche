import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Arche.Lessons.Astra.ClaimsDevAnaMeasureDominatedMovingBlock1.Blocks

namespace Arche.Lessons.Astra.ClaimsDevAnaMeasureDominatedMovingBlock1.Roofs
open MeasureTheory Filter Set
open scoped ENNReal Topology

/-- A finite integral of the least roof would force these unit areas to tend to zero.
Shift the index so that only the positive steps enter the supremum. -/
theorem infinite_roof (F : ℕ → ℝ → ℝ)
    (pos : ∀ n ≥ 1, ∀ x, 0 ≤ F n x)
    (area : ∀ n ≥ 1, (∫ x, F n x) = 1)
    (lim : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 0)) :
    (∫⁻ x, ⨆ n : ℕ, ENNReal.ofReal (F (n+1) x)) = ∞ := by
  by_contra fin
  have int (n : ℕ) : Integrable (F (n+1)) volume := by
    by_contra h
    exact zero_ne_one ((integral_undef h).symm.trans (area _ n.succ_pos))
  let G (n : ℕ) (x : ℝ) := ENNReal.ofReal (F (n+1) x)
  have e (n : ℕ) : (∫⁻ x, G n x) = 1 := by
    unfold G
    rw [← ofReal_integral_eq_lintegral_ofReal (int n) (Eventually.of_forall (pos _ n.succ_pos)),
        area _ n.succ_pos, ENNReal.ofReal_one]
  have h := tendsto_lintegral_of_dominated_convergence' (μ := volume) (F := G)
    (f := fun _ => 0) (fun x => ⨆ n, G n x)
    (fun n => (int n).aemeasurable.ennreal_ofReal)
    (fun n => Eventually.of_forall fun x => le_iSup (fun k => G k x) n)
    fin (Eventually.of_forall fun x => by
      simpa only [ENNReal.ofReal_zero] using
        ENNReal.tendsto_ofReal ((tendsto_add_atTop_iff_nat 1).mpr (lim x)))
  simp only [e, lintegral_zero] at h
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)

open Blocks

theorem m2 :
    (∫⁻ x, ⨆ n : ℕ, ENNReal.ofReal (up (n+1) x)) = ∞ ∧
    (∫⁻ x, ⨆ n : ℕ, ENNReal.ofReal (away (n+1) x)) = ∞ ∧
    (∫⁻ x, ⨆ n : ℕ, ENNReal.ofReal (broad (n+1) x)) = ∞ := by
  refine ⟨infinite_roof up ?_ (fun n hn => (m1.1 n hn).1) (fun x => (m1.2 x).1),
    infinite_roof away ?_ (fun n hn => (m1.1 n hn).2.1) (fun x => (m1.2 x).2.1),
    infinite_roof broad ?_ (fun n hn => (m1.1 n hn).2.2) (fun x => (m1.2 x).2.2)⟩
  all_goals
    intro n _ x
    apply Set.indicator_nonneg
    intro y _
    positivity

end Arche.Lessons.Astra.ClaimsDevAnaMeasureDominatedMovingBlock1.Roofs

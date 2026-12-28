import Mathlib

open MeasureTheory Set Filter Topology

namespace Arche.Lessons.Astra.AnaSpreadHeatWave3.Balance

/-- The time domain need only contain a neighbourhood of the instant under study.
Neither continuity of the highest partials nor bounds on spatial derivatives are needed. -/
def Claim : Prop :=
  ∀ {ε : ℝ} {u ux uxx ut : ℝ → ℝ → ℝ} {I : Set ℝ} {t : ℝ}, I ∈ 𝓝 t →
    (∀ x, ∀ s ∈ I, HasDerivAt (fun y => u y s) (ux x s) x) →
    (∀ x, ∀ s ∈ I, HasDerivAt (fun y => ux y s) (uxx x s) x) →
    (∀ x, ∀ s ∈ I, HasDerivAt (u x) (ut x s) s) →
    (∀ x, ∀ s ∈ I, ut x s + u x s * ux x s = ε * uxx x s) →
    (∃ C : ℝ, ∀ x, ∀ s ∈ I, |u x s| ≤ C ∧ |ut x s| ≤ C) →
    ∀ a b : ℝ, HasDerivAt (fun s => ∫ x in a..b, u x s ^ 2 / 2)
      ((ε * u b t * ux b t - u b t ^ 3 / 3) - (ε * u a t * ux a t - u a t ^ 3 / 3) -
        ε * ∫ x in a..b, ux x t ^ 2) t

theorem balance : Claim := by
  intro ε u ux uxx ut I t hi dx dxx dt pde bd a b
  obtain ⟨C,hC⟩ := bd
  have ht := mem_of_mem_nhds hi
  have cu (s) (hs : s ∈ I) : Continuous (fun x => u x s) := continuous_iff_continuousAt.mpr
    (fun x => (dx x s hs).continuousAt)
  have cx : Continuous (fun x => ux x t) := continuous_iff_continuousAt.mpr
    (fun x => (dxx x t ht).continuousAt)
  have mt : Measurable (fun x => ut x t) := by
    have e : (fun x => ut x t) = (fun x => ε * deriv (fun y => ux y t) x - u x t * ux x t) := by
      funext x
      rw [(dxx x t ht).deriv, ← pde x t ht,add_sub_cancel_right]
    rw [e]
    exact (measurable_const.mul (measurable_deriv _)).sub ((cu t ht).measurable.mul cx.measurable)
  have cF (s) (hs : s ∈ I) : Continuous (fun x => u x s ^ 2 / 2) := ((cu s hs).pow 2).div_const 2
  have dF (x s) (hs : s ∈ I) : HasDerivAt (fun y => u x y ^ 2 / 2) (u x s * ut x s) s := by
    convert ((dt x s hs).pow 2).div_const 2 using 1
    ring
  obtain ⟨int,d⟩ := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s x => u x s ^ 2 / 2) (F' := fun s x => u x s * ut x s) (bound := fun _ => C * C)
    hi (Eventually.mono hi (fun s hs => (cF s hs).aestronglyMeasurable))
    ((cF t ht).intervalIntegrable a b (μ := volume))
    (((cu t ht).measurable.mul mt).aestronglyMeasurable)
    (Eventually.of_forall fun x _ s hs => by
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul (hC x s hs).1 (hC x s hs).2 (abs_nonneg _) ((abs_nonneg _).trans (hC x s hs).1))
    intervalIntegrable_const (Eventually.of_forall fun x _ => dF x)
  have flux (x : ℝ) : HasDerivAt (fun y => ε * u y t * ux y t - u y t ^ 3 / 3)
      (u x t * ut x t + ε * ux x t ^ 2) x := by
    convert (((dx x t ht).const_mul ε).mul (dxx x t ht)).sub (((dx x t ht).pow 3).div_const 3) using 1
    rw [show ut x t = ε * uxx x t - u x t * ux x t from eq_sub_of_add_eq (pde x t ht)]
    ring
  have sq : IntervalIntegrable (fun x => ux x t ^ 2) volume a b := (cx.pow 2).intervalIntegrable a b (μ := volume)
  have cost := sq.const_mul ε
  have ft := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => flux x) (int.add cost)
  rw [intervalIntegral.integral_add int cost,intervalIntegral.integral_const_mul] at ft
  rw [← ft, add_sub_cancel_right]
  exact d

end Arche.Lessons.Astra.AnaSpreadHeatWave3.Balance

import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaMeasureMonotoneSortedCoins2.Measurable

open Set Filter Topology MeasureTheory

private theorem lost_sign :
    ∃ (X : Type) (_m : MeasurableSpace X) (g : X → ℝ),
      (∀ x, g x = 1 ∨ g x = -1) ∧ Measurable (fun x => (g x)^2) ∧ ¬ Measurable g := by
  let : MeasurableSpace Bool := ⊥
  let g : Bool → ℝ := fun x => if x then 1 else -1
  refine ⟨Bool,⊥,g,fun x => by cases x <;> simp [g],?_,?_⟩
  · rw [show (fun x => (g x)^2) = fun _ => (1 : ℝ) by funext x; cases x <;> norm_num [g]]
    exact measurable_const
  · intro h
    have m := MeasurableSpace.measurableSet_bot_iff.mp (h (measurableSet_singleton 1))
    have ht : true ∈ g ⁻¹' {1} := by simp [g]
    have hf : false ∉ g ⁻¹' {1} := by norm_num [g]
    rcases m with e | e
    · rw [e] at ht
      exact ht
    · rw [e] at hf
      exact hf trivial

/-- Index zero represents the first term. The infimum assertion needs no choice of values
for unbounded families at points where the question assumes a finite lower bound. -/
theorem sure_to_be_measurable {X : Type*} [MeasurableSpace X] (f : ℕ → X → ℝ)
    (h : ∀ n, Measurable (f n)) :
    Measurable (fun x => f 0 x * f 1 x) ∧
    ((∀ x, BddBelow (range fun n => f n x)) → Measurable (fun x => ⨅ n, f n x)) ∧
    (∃ (Y : Type) (_m : MeasurableSpace Y) (g : Y → ℝ),
      (∀ y, g y = 1 ∨ g y = -1) ∧ Measurable (fun y => (g y)^2) ∧ ¬ Measurable g) ∧
    MeasurableSet {x | Tendsto (fun n => f n x) atTop (𝓝 0)} :=
  ⟨(h 0).mul (h 1),fun _ => Measurable.iInf h,lost_sign,measurableSet_tendsto _ h⟩

end Arche.Lessons.Astra.ClaimsDevAnaMeasureMonotoneSortedCoins2.Measurable

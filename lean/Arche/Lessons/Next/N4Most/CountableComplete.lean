import Arche.Lessons.Next.N4Most.Baire
import Mathlib.Topology.Instances.Rat

/-!
A countable space without isolated points is not complete for any distance
(`top.most.countable-complete.proof`).
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N4Most.CountableComplete

open Set

/-- Step 1, for one complete metric: a nonempty countable space has an isolated point. -/
lemma exists_isolated (X : Type*) [MetricSpace X] [CompleteSpace X] [Nonempty X] [Countable X] :
    ∃ x : X, IsOpen ({x} : Set X) := by
  -- the one-point sets are closed, countably many, and cover the space
  obtain ⟨l, hl⟩ := exists_surjective_nat X
  have cover : (univ : Set X) ⊆ ⋃ n, {l n} := fun x _ =>
    mem_iUnion.2 ((hl x).imp fun _ h => h.symm)
  obtain ⟨n, V, hV, hVne, -, hVl⟩ := (Baire.baire isOpen_univ univ_nonempty).2.1
    (fun n => {l n}) (fun n => isClosed_singleton) cover
  exact ⟨l n, hVne.subset_singleton_iff.1 hVl ▸ hV⟩

/-- `m` is a complete metric on `X` with the open sets of the topology `t`. -/
def IsCompleteMetricFor {X : Type*} (t : TopologicalSpace X) (m : MetricSpace X) : Prop :=
  m.toUniformSpace.toTopologicalSpace = t ∧ @CompleteSpace X m.toUniformSpace

/-- The general statement. -/
theorem not_complete (X : Type*) [t : MetricSpace X] [Nonempty X] [Countable X]
    (hiso : ∀ x : X, ¬ IsOpen ({x} : Set X)) :
    ¬ ∃ m : MetricSpace X, IsCompleteMetricFor t.toUniformSpace.toTopologicalSpace m := by
  rintro ⟨m, hm, hc⟩
  obtain ⟨x, hx⟩ := @exists_isolated X m hc _ _
  exact hiso x (hm ▸ hx)

/-- `top.most.countable-complete.proof`. On a nonempty countable metric space without isolated
points there is no complete metric with the same open sets. In particular no complete metric gives
`ℚ` its usual topology. -/
theorem countable_complete :
    (∀ (X : Type*) [t : MetricSpace X] [Nonempty X] [Countable X],
      (∀ x : X, ¬ IsOpen ({x} : Set X)) →
        ¬ ∃ m : MetricSpace X, IsCompleteMetricFor t.toUniformSpace.toTopologicalSpace m) ∧
    ¬ ∃ m : MetricSpace ℚ, IsCompleteMetricFor (inferInstance : TopologicalSpace ℚ) m :=
  ⟨fun X _ _ _ h => not_complete X h, not_complete ℚ fun x => not_isOpen_singleton x⟩

end Arche.Lessons.Next.N4Most.CountableComplete

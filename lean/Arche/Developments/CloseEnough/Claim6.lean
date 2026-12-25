import Arche.Lessons.First.W4Topology.CountableComplements

set_option autoImplicit false

namespace Arche.Developments.CloseEnough.Claim6

/-!
Certificate for the claim `m6` of `dev.top.filters.filters-suffice.close-enough`, stated in
the problem "Can convergence tell two topologies apart?".

Filters are families of sets. `Proper 𝓕` says that `𝓕` is a proper filter, `reaches 𝓕 x` that every
open set around `x` belongs to `𝓕`, and `ConvergesTo a x` that every open set around `x` contains all
`a n` from some place on. `IsMetric d` are the axioms of a distance, and `metricTopology d` is the
topology of the sets that contain a ball around each of their points. `⊥` is the topology for which
every set is open.
-/

open Set _root_.Topology Arche.FilterNet
open Arche.Lessons.First.W4Topology Arche.Lessons.First.W4Topology.CountableComplements
open Arche.Lessons.First.W4Topology.MetricTopology Arche.Lessons.First.W4Topology.Products

/-- The claim `m6`. -/
theorem certificate :
    -- if the same proper filters converge to the same points, the topologies are equal
    (∀ (X : Type*) (σ τ : TopologicalSpace X),
      (∀ 𝓕 x, Proper 𝓕 → (@reaches X σ 𝓕 x ↔ @reaches X τ 𝓕 x)) → σ = τ) ∧
    -- the empty set and the sets with countable complement, and all sets, are two topologies on the
    -- real numbers with the same convergent sequences, the ones that are constant from some place on
    ((∀ U : Set ℝ, IsOpen[cocountable] U ↔ U = ∅ ∨ Uᶜ.Countable) ∧
      (∀ U : Set ℝ, IsOpen[(⊥ : TopologicalSpace ℝ)] U) ∧
      (∀ (a : ℕ → ℝ) (x : ℝ), @ConvergesTo ℝ cocountable a x ↔ @ConvergesTo ℝ ⊥ a x) ∧
      (∀ (a : ℕ → ℝ) (x : ℝ), @ConvergesTo ℝ cocountable a x ↔ ∃ N, ∀ n ≥ N, a n = x) ∧
      -- they are different, since `{0}` is open for the second only
      ¬ IsOpen[cocountable] {0} ∧ cocountable ≠ ⊥) ∧
    -- if two topologies come from distances and the same sequences converge to the same points, they
    -- are equal
    (∀ (X : Type*) (d e : X → X → ℝ), IsMetric d → IsMetric e →
      (∀ (a : ℕ → X) (x : X),
        @ConvergesTo X (metricTopology d) a x ↔ @ConvergesTo X (metricTopology e) a x) →
      metricTopology d = metricTopology e) := by
  refine ⟨fun X σ τ h => two_topologies.1 X σ τ h, ⟨isOpen_iff, fun _ => trivial, fun a x =>
      (converges_cocountable a x).trans (converges_discrete a x).symm, converges_cocountable,
      CountableComplements.not_isOpen_singleton 0, fun h =>
        CountableComplements.not_isOpen_singleton 0 (h ▸ (trivial : IsOpen[(⊥ : TopologicalSpace ℝ)] {0}))⟩,
    fun X d e hd he h => two_topologies.2.2 X d e hd he h⟩

end Arche.Developments.CloseEnough.Claim6

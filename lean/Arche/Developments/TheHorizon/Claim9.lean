import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Sequences
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Analysis.Normed.Module.Basic

set_option autoImplicit false

/-!
Certificate for the claim `m9` of `dev.ana.near.completion.the-horizon`, stated in the section
"The laws move in": what holds on a dense part and passes to the whole space.
-/

namespace Arche.Developments.TheHorizon.Claim9

open Filter Topology

/-- The claim `m9`. -/
theorem certificate :
    (∀ (X : Type*) [MetricSpace X] (D : Set X),
      -- dense: every point of the space is a limit of points of `D`
      (∀ x, ∃ a : ℕ → X, (∀ n, a n ∈ D) ∧ Tendsto a atTop (𝓝 x)) →
      -- two continuous maps that are equal on `D` are equal everywhere
      (∀ (Z : Type*) [MetricSpace Z] (f g : X → Z), Continuous f → Continuous g →
        (∀ x ∈ D, f x = g x) → ∀ x, f x = g x) ∧
      -- the same holds for `≤` between numbers
      ∀ f g : X → ℝ, Continuous f → Continuous g → (∀ x ∈ D, f x ≤ g x) → ∀ x, f x ≤ g x) ∧
    -- `<` need not pass: it holds between 0 and `|x|` for all `x ≠ 0`, and not at 0
    (Dense {x : ℝ | x ≠ 0} ∧ Continuous (fun x : ℝ => |x|) ∧ (∀ x : ℝ, x ≠ 0 → 0 < |x|) ∧
      ¬ ∀ x : ℝ, 0 < |x|) := by
  refine ⟨fun X _ D dense => ⟨fun Z _ f g hf hg h x => ?_, fun f g hf hg h x => ?_⟩,
    dense_compl_singleton 0, continuous_abs, fun x => abs_pos.2, fun h => by simpa using h 0⟩
  · obtain ⟨a, ha, lim⟩ := dense x
    refine tendsto_nhds_unique ((hf.tendsto x).comp lim) ?_
    exact ((hg.tendsto x).comp lim).congr fun n => (h (a n) (ha n)).symm
  · obtain ⟨a, ha, lim⟩ := dense x
    exact le_of_tendsto_of_tendsto' ((hf.tendsto x).comp lim) ((hg.tendsto x).comp lim)
      fun n => h (a n) (ha n)

end Arche.Developments.TheHorizon.Claim9

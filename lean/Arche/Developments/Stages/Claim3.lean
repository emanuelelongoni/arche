import Arche.Lessons.First.W4Topology.CountableComplements
import Arche.Lessons.First.W4Topology.Nets
import Mathlib.Data.PNat.Basic

set_option autoImplicit false

open Set Topology

namespace Arche.Developments.Stages.Claim3

/-!
Certificate for the claim `m3` of `dev.top.net.recover.stages`, stated in "Stages made to measure".

`Stages I` says that `I` with its reflexive and transitive relation is a directed set, and
`Converges η x` is the convergence of a net. `Around p` is the set of the open sets around `p`.
-/

open Arche.FilterNet (Stages)
open Arche.Lessons.First.W4Topology.Nets (Converges Around stages_around converges_of_mem)
open Arche.Lessons.First.W4Topology.CountableComplements

/-- The claim `m3`. -/
theorem certificate :
    -- the sets that are empty or have a countable complement are the open sets of a topology
    (∀ U : Set ℝ, IsOpen[cocountable] U ↔ U = ∅ ∨ Uᶜ.Countable) ∧
    -- every open set around `0` contains a number different from `0`
    (∀ U : Set ℝ, IsOpen[cocountable] U → 0 ∈ U → ∃ y ∈ U, y ≠ 0) ∧
    -- no sequence of numbers different from `0` converges to `0`
    (∀ x : ℕ+ → ℝ, (∀ n, x n ≠ 0) → ¬ @Converges ℕ+ _ ℝ cocountable x 0) ∧
    -- in any space `X`, let `A` meet every open set around `p`
    ∀ (X : Type*) [TopologicalSpace X] (p : X) (A : Set X),
      (∀ U : Set X, IsOpen U → p ∈ U → (U ∩ A).Nonempty) →
      -- the open sets around `p` are a directed set, in which smaller sets are later
      Stages (Around p) ∧ (∀ U V : Around p, U ≤ V ↔ V.carrier ⊆ U.carrier) ∧
      -- points can be chosen, and for any choice the net converges to `p`
      (∃ x : Around p → X, ∀ U, x U ∈ A ∧ x U ∈ U.carrier) ∧
      ∀ x : Around p → X, (∀ U, x U ∈ A ∧ x U ∈ U.carrier) → Converges x p := by
  refine ⟨isOpen_iff, fun U hU h0 => ?_, fun x hx h => ?_, fun X _ p A hA =>
    ⟨stages_around p, fun _ _ => Iff.rfl, ?_, fun x hx => converges_of_mem x fun U => (hx U).2⟩⟩
  · by_contra! h
    exact not_countable_compl_singleton 0
      ((countable_compl hU h0).mono (compl_subset_compl.2 fun y hy => h y hy))
  · obtain ⟨n, hn⟩ := h (range x)ᶜ (.inr (by rw [compl_compl]; exact countable_range x))
      (by rintro ⟨n, hn⟩; exact hx n hn)
    exact hn n le_rfl ⟨n, rfl⟩
  · choose x hx using fun U : Around p => hA U.carrier U.isOpen U.mem
    exact ⟨x, fun U => ⟨(hx U).2, (hx U).1⟩⟩

end Arche.Developments.Stages.Claim3

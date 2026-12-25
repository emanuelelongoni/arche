import Arche.Developments.ManyEarlyStages.Claim1

set_option autoImplicit false

/-!
Certificate for the claim `m5` of `dev.top.filters.nets-suffice.many-early-stages`, stated in the
problem "A net that has to arrive".

`CountableSets` is the set of all countable sets of real numbers, finite sets and the empty set
included. A set `D` is later than `C` if `C ⊆ D`.
-/

namespace Arche.Developments.ManyEarlyStages.Claim5

open Set Arche.FilterNet
open Arche.Lessons.First.W4Topology.Nets (Converges)
open Arche.Lessons.First.W4Topology.NetsOfNumbers

open Classical in
/-- The value is `0` if `5` is in the set, and `1` if not. -/
noncomputable def five (C : CountableSets) : ℝ := if (5 : ℝ) ∈ C.1 then 0 else 1

open Classical in
/-- The claim `m5`. -/
theorem certificate :
    -- the stages, and the union as a common later stage, also of a whole list of stages
    (∀ C : Set ℝ, C.Finite → C.Countable) ∧
    (∀ C D : CountableSets, C ≤ D ↔ C.1 ⊆ D.1) ∧ Stages CountableSets ∧
    (∀ C D : CountableSets, ∃ E : CountableSets, E.1 = C.1 ∪ D.1 ∧ C ≤ E ∧ D ≤ E) ∧
    (∀ C : ℕ+ → CountableSets, ∃ E : CountableSets, ∀ n, C n ≤ E) ∧
    -- the list of all numbers `1, 2, 3, …` has no common later number
    (¬ ∃ m : ℕ+, ∀ n : ℕ+, n ≤ m) ∧
    -- the net arrives
    (∀ (x : CountableSets → ℝ) (y : ℝ), Converges x y → ∃ C, ∀ D ≥ C, x D = y) ∧
    -- the example
    (∀ C, five C = if (5 : ℝ) ∈ C.1 then 0 else 1) ∧
    Converges five 0 ∧ (∃ C, five C = 0) ∧ ∃ C, five C = 1 := by
  have in5 (C : CountableSets) (h : (5 : ℝ) ∈ C.1) : five C = 0 := by simp [five, h]
  let F : CountableSets := ⟨{5}, countable_singleton 5⟩
  refine ⟨fun C h => h.countable, fun _ _ => Iff.rfl, stages_countable,
    fun C D => ⟨⟨C.1 ∪ D.1, C.2.union D.2⟩, rfl, show C.1 ⊆ _ from subset_union_left,
      show D.1 ⊆ _ from subset_union_right⟩,
    fun C => ⟨⟨⋃ n, (C n).1, countable_iUnion fun n => (C n).2⟩,
      fun n => show (C n).1 ⊆ _ from subset_iUnion (fun n => (C n).1) n⟩,
    fun ⟨m, h⟩ => (PNat.lt_add_right m 1).not_ge (h (m + 1)),
    fun _ _ => finally_equal, fun _ => rfl, fun U _ h => ⟨F, fun D hD => ?_⟩,
    ⟨F, in5 F rfl⟩, ⟨⟨∅, countable_empty⟩, by simp [five]⟩⟩
  rwa [in5 D ((show F.1 ⊆ D.1 from hD) rfl)]

end Arche.Developments.ManyEarlyStages.Claim5

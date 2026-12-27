import Arche.Lessons.Morse.TorusHeights
import Mathlib
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevTopMorseHeightsSevenSummits1.Cycle
open Arche.Lessons.Morse Arche.Lessons.Morse.HeightsSurface
open Arche.Lessons.Simplicial.Chains (Complex Face)
open Arche.Lessons.Simplicial.Components (Vertex)
open Finset Set

/-- A maximal stretch ends at precisely a marked member with unmarked successor
when the marked members are a proper subset of the cycle. -/
theorem certificate {n : ℕ} [NeZero n] (_hn : 3 ≤ n) (A : Set (ZMod n)) :
    let l := A.ncard
    let p := {i | i ∈ A ∧ i + 1 ∈ A}.ncard
    let r := {i | i ∈ A ∧ i + 1 ∉ A}.ncard
    (A = ∅ → 1 - (l:ℤ) + p = 1) ∧
    (A = Set.univ → 1 - (l:ℤ) + p = 1) ∧
    (A.Nonempty → A ≠ Set.univ → 1 ≤ r ∧ 1 - (l:ℤ) + p = 1 - (r:ℤ)) := by
  classical
  dsimp only
  refine ⟨by rintro rfl; simp,by rintro rfl; simp,?_⟩
  rintro ⟨i,hi⟩ h
  have out : ∃ z, z ∉ A := by by_contra! all; exact h (Set.eq_univ_of_forall all)
  have e : A.ncard = {i | i ∈ A ∧ i + 1 ∈ A}.ncard + {i | i ∈ A ∧ i + 1 ∉ A}.ncard := by
    rw [← Set.ncard_union_eq (by rw [Set.disjoint_left]; exact fun _ a b => b.2 a.2) (Set.toFinite _)]
    congr 1
    ext
    simp
    tauto
  refine ⟨Nat.succ_le_iff.mpr ((Set.ncard_pos (Set.toFinite _)).mpr
    ⟨last A out i,lastIn out hi,lastOut out⟩),?_⟩
  rw [e]
  push_cast
  ring
end Arche.Lessons.Astra.ClaimsDevTopMorseHeightsSevenSummits1.Cycle

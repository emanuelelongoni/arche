import Arche.Lessons.First.W4Topology.MetricTopology

set_option autoImplicit false

open Set Topology

namespace Arche.Developments.AllAround.Claim1

/-!
Certificate for the claim `m1` of `dev.top.nearness.axioms.all-around`: the strip of pixels.

`steps n` is the family of all sets of integers that contain `n - 1`, `n` and `n + 1`. The rules, the
neighbourhoods `IsNbhd` and the topology of a distance are those of the atoms' certificates.
-/

open Arche.Lessons.First.W4Topology.Neighbourhoods
open Arche.Lessons.First.W4Topology.MetricTopology

/-- A set that lies around each of its pixels is empty or the whole strip. -/
theorem open_iff (U : Set ℤ) : (∀ n ∈ U, U ∈ steps n) ↔ U = ∅ ∨ U = univ := by
  constructor
  · intro h
    refine U.eq_empty_or_nonempty.imp_right fun ⟨n, hn⟩ => eq_univ_of_forall fun m => ?_
    induction m using Int.inductionOn' (b := n) with
    | zero => exact hn
    | succ k _ hk => exact (h k hk).2.2
    | pred k _ hk => exact (h k hk).1
  · rintro (rfl | rfl) n hn
    · exact absurd hn (notMem_empty n)
    · exact ⟨trivial, trivial, trivial⟩

/-- The distance of the pixels. -/
def pixelDist (m n : ℤ) : ℝ := |(m : ℝ) - n|

theorem metric_pixelDist : IsMetric pixelDist where
  nonneg _ _ := abs_nonneg _
  eq_zero _ _ := abs_eq_zero.trans (sub_eq_zero.trans Int.cast_inj)
  symm _ _ := abs_sub_comm _ _
  triangle _ _ _ := abs_sub_le _ _ _

theorem pixelDist_eq (m n : ℤ) : pixelDist m n = ((|m - n| : ℤ) : ℝ) := by
  simp [pixelDist]

/-- With the radius `1/2` the pixel alone is left. -/
theorem half_ball (n : ℤ) : ball pixelDist n (1 / 2) = {n} := by
  ext m
  change pixelDist m n < 1 / 2 ↔ m = n
  constructor
  · intro h
    have h1 : ((|m - n| : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by
      rw [← pixelDist_eq]
      norm_num
      linarith
    exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 (Int.cast_lt.1 h1))
  · rintro rfl
    norm_num [pixelDist]

/-- The claim `m1`. -/
theorem certificate :
    -- the meaning of "around"
    (∀ (n : ℤ) (N : Set ℤ), N ∈ steps n ↔ n - 1 ∈ N ∧ n ∈ N ∧ n + 1 ∈ N) ∧
    -- the sets that are around each of their elements
    (∀ U : Set ℤ, (∀ n ∈ U, U ∈ steps n) ↔ U = ∅ ∨ U = univ) ∧
    -- the first three rules hold, and no topology has these neighbourhoods
    ThreeRules steps ∧ (¬ ∃ t : TopologicalSpace ℤ, ∀ n N, IsNbhd t n N ↔ N ∈ steps n) ∧
    -- the two examples
    {n | ({-1, 0, 1} : Set ℤ) ∈ steps n} = {0} ∧
    {n | ({2, 3, 4, 5, 6} : Set ℤ) ∈ steps n} = {3, 4, 5} ∧
    -- the distance: "next to" is "at most 1", a ball of radius 1/2 is one pixel, every set is open
    (IsMetric pixelDist ∧ (∀ m n, pixelDist m n ≤ 1 ↔ m = n - 1 ∨ m = n ∨ m = n + 1) ∧
      (∀ n, ball pixelDist n (1 / 2) = {n}) ∧
      ∀ U : Set ℤ, IsOpen[metricTopology pixelDist] U) := by
  refine ⟨fun _ _ => Iff.rfl, open_iff, threeRules_steps, no_topology, ?_, ?_, metric_pixelDist,
    fun m n => ?_, half_ball, fun U n hn => ⟨1 / 2, by norm_num, ?_⟩⟩
  · ext n
    simp only [steps, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    omega
  · ext n
    simp only [steps, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    omega
  · rw [pixelDist_eq, ← Int.cast_one, Int.cast_le, abs_le]
    omega
  · rw [half_ball]
    exact singleton_subset_iff.2 hn

end Arche.Developments.AllAround.Claim1

import Mathlib

open Set Metric
namespace Arche.Lessons.LebesgueMeasure.Vitali

variable {X ι : Type*} [MetricSpace X] (c : ι → X) (r : ι → ℝ)

/-- Process the largest ball first. Removing all its neighbours immediately
is equivalent to rejecting each when its turn arrives. -/
lemma greedy (s : Finset ι) :
    ∃ t : Finset ι, t ⊆ s ∧
      (t : Set ι).PairwiseDisjoint (fun i => ball (c i) (r i)) ∧
      ∀ j ∈ s, j ∈ t ∨ ∃ i ∈ t, r j ≤ r i ∧
        ¬ Disjoint (ball (c i) (r i)) (ball (c j) (r j)) := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : s.Nonempty
    · obtain ⟨i, hi, hmax⟩ := s.exists_max_image r h
      let u := (s.erase i).filter fun j =>
        Disjoint (ball (c i) (r i)) (ball (c j) (r j))
      have hu : u ⊂ s :=
        lt_of_le_of_lt (Finset.filter_subset _ _) (Finset.erase_ssubset hi)
      obtain ⟨t, ht, hd, hc⟩ := ih u hu
      refine ⟨insert i t, Finset.insert_subset hi (ht.trans hu.1), ?_, ?_⟩
      · rw [Finset.coe_insert]
        intro j hj k hk hjk
        rcases hj with rfl | hj <;> rcases hk with rfl | hk
        · exact (hjk rfl).elim
        · exact (Finset.mem_filter.mp (ht hk)).2
        · exact (Finset.mem_filter.mp (ht hj)).2.symm
        · exact hd hj hk hjk
      intro j hj
      by_cases hji : j = i
      · exact Or.inl (by simp [hji])
      by_cases d : Disjoint (ball (c i) (r i)) (ball (c j) (r j))
      · rcases hc j (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hji, hj⟩, d⟩) with
          hmem | ⟨k, hk, hrest⟩
        · exact Or.inl (Finset.mem_insert_of_mem hmem)
        · exact Or.inr ⟨k, Finset.mem_insert_of_mem hk, hrest⟩
      exact Or.inr ⟨i, Finset.mem_insert_self _ _, hmax j hj, d⟩
    · exact ⟨∅, Finset.empty_subset _, by simp, fun j hj => (h ⟨j, hj⟩).elim⟩

/-- ana.lebesgue.vitali.proof. A rejected ball reaches the selected
centre in three steps via its own centre and a common point. -/
theorem triples (s : Finset ι) :
    ∃ t : Finset ι, t ⊆ s ∧
      (t : Set ι).PairwiseDisjoint (fun i => ball (c i) (r i)) ∧
      (⋃ j ∈ s, ball (c j) (r j)) ⊆ ⋃ i ∈ t, ball (c i) (3 * r i) := by
  obtain ⟨t, ht, hd, hc⟩ := greedy c r s
  refine ⟨t, ht, hd, ?_⟩
  intro x hx
  obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hx
  rw [mem_ball] at hxj
  rcases hc j hj with h | ⟨i, hi, hle, hmeet⟩
  · exact mem_iUnion₂.mpr ⟨j, h, mem_ball.mpr (by linarith [dist_nonneg (x := x) (y := c j)])⟩
  obtain ⟨y, hyi, hyj⟩ := Set.not_disjoint_iff.mp hmeet
  refine mem_iUnion₂.mpr ⟨i, hi, mem_ball.mpr ?_⟩
  rw [mem_ball] at hyi hyj
  rw [dist_comm] at hyj
  linarith [dist_triangle x (c j) y, dist_triangle x y (c i)]

end Arche.Lessons.LebesgueMeasure.Vitali

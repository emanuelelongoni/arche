import Arche.Developments.Stages.Claim1
namespace Arche.Lessons.Astra.ClaimsDevTopNetRecoverStages1.Parts
open Arche.Developments.Stages.Claim1 Real
noncomputable section

/-- Strictly interior angular subdivision points of either half. -/
def inside (F : Finset Circle) (a b : ℝ) :=
  (angles F).filter fun x => decide (a < x ∧ x < b)

lemma mem {F : Finset Circle} {a b x : ℝ} :
    x ∈ inside F a b ↔ x ∈ angles F ∧ a < x ∧ x < b := by simp [inside]

lemma sorted (F : Finset Circle) (a b : ℝ) :
    (inside F a b).Pairwise (· ≤ ·) := (angles_sorted F).filter _

lemma bounds (F : Finset Circle) (a b : ℝ) :
    ∀ x ∈ inside F a b, a < x ∧ x < b := fun _ h => (mem.mp h).2

lemma insertEnds (F G : Finset Circle) (new : ∀ z ∈ G, z ∉ F → angle z ≤ π) :
    len G ≤ closedWay ((0 :: (inside G 0 π ++ π :: inside F π (2*π))).map
      fun t => (Circle.exp t : ℂ)) := by
  apply closedWay_sublist
  refine List.Sublist.map _ (List.sublist_of_subperm_of_pairwise
    (List.subperm_of_subset (show (angles G).Nodup from Finset.sort_nodup _ _) ?_)
    (angles_sorted G) ?_)
  · intro t ht
    obtain ⟨z,hz,rfl⟩ := mem_angles.mp ht
    obtain ⟨lo,hi⟩ := angle_mem z
    simp only [List.mem_cons,List.mem_append,mem]
    rcases lo.eq_or_lt with e|e
    · exact Or.inl e.symm
    rcases lt_trichotomy (angle z) π with l|l|l
    · exact Or.inr (.inl ⟨ht,e,l⟩)
    · exact Or.inr (.inr (.inl l))
    · have zf : z ∈ F := Classical.byContradiction fun h => l.not_ge (new z hz h)
      exact Or.inr (.inr (.inr ⟨mem_angles.mpr ⟨z,zf,rfl⟩,l,hi⟩))
  · rw [List.pairwise_cons,List.pairwise_append,List.pairwise_cons]
    refine ⟨?_, sorted _ _ _, ⟨?_, sorted _ _ _⟩, ?_⟩
    · intro x hx
      simp only [List.mem_append,List.mem_cons] at hx
      rcases hx with h|rfl|h
      · exact (bounds _ _ _ _ h).1.le
      · exact pi_pos.le
      · exact pi_pos.le.trans (bounds _ _ _ _ h).1.le
    · exact fun x hx => (bounds _ _ _ _ hx).1.le
    · intro x hx y hy
      have e := (bounds _ _ _ _ hx).2.le
      rcases List.mem_cons.mp hy with rfl | h
      · exact e
      · exact e.trans (bounds _ _ _ _ h).1.le

end
end Arche.Lessons.Astra.ClaimsDevTopNetRecoverStages1.Parts

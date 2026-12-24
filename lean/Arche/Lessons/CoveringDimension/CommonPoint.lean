import Arche.Lessons.Simplicial.Brouwer

/-!
# Closed sets that avoid the opposite faces of a simplex

The sets give a Sperner labelling of the vertices of repeated barycentric subdivisions.
-/

namespace Arche.Lessons.CoveringDimension.CommonPoint
open Arche.Lessons.Simplicial.Brouwer Filter Topology

/-- Step 1: in every repeated subdivision some simplex has a vertex in each set. -/
lemma labelled {n : ℕ} (F : Fin (n + 1) → Set (Δ (Fin (n + 1))))
    (cover : ⋃ i, F i = Set.univ) (pos : ∀ i, ∀ x ∈ F i, 0 < x.val i) (r : ℕ) :
    ∃ p, Room r p ∧ ∀ i, ∃ x ∈ p.2, x.1 ∈ F i := by
  have mem (x : V (Fin (n + 1))) : ∃ i, x.1 ∈ F i := by
    simpa using! (cover.symm ▸ Set.mem_univ x.1 : x.1 ∈ ⋃ i, F i)
  choose lab hlab using mem
  obtain ⟨p, hp, perm⟩ := rainbow r lab (fun x => pos _ _ (hlab x))
  refine ⟨p, hp, fun i => ?_⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (perm.symm.subset (by simp [base] : i ∈ base _))
  exact ⟨x, hx, hlab x⟩

/-- top.dimension.common-point.proof -/
theorem common_point {n : ℕ} (F : Fin (n + 1) → Set (Δ (Fin (n + 1))))
    (closed : ∀ i, IsClosed (F i)) (cover : ⋃ i, F i = Set.univ)
    (pos : ∀ i, ∀ x ∈ F i, 0 < x.val i) : (⋂ i, F i).Nonempty := by
  choose p hp x hx hF using labelled F cover pos
  -- Step 2: the simplices shrink to a point along a subsequence.
  obtain ⟨z, ψ, _, lim⟩ := converge 0 p hp x hx id strictMono_id
  exact ⟨z, Set.mem_iInter.mpr fun i =>
    (closed i).mem_of_tendsto (lim i) (Eventually.of_forall fun r => hF _ i)⟩

end Arche.Lessons.CoveringDimension.CommonPoint

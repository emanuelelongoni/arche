import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Geometry.Euclidean.PerpBisector

namespace Arche.Lessons.Astra.GeoCauchySecondLaneTwo1.Gluing

abbrev E := EuclideanSpace ℝ (Fin 3)

variable {V F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {G : SimpleGraph V}

/-- Step 4 of no-opening. The vertices of the two facets shared by adjacent stars
affinely span space. Equality across each edge therefore propagates along walks. -/
theorem glue (hG : G.Connected) (p : V → E) (f : V → F) (g : V → E → F)
    (hg : ∀ v, Isometry (g v)) (hv : ∀ v, g v (p v) = f v)
    (hedge : ∀ v w, G.Adj v w → ∃ s : Set V, affineSpan ℝ (p '' s) = ⊤ ∧
      ∀ u ∈ s, g v (p u) = f u ∧ g w (p u) = f u) :
    ∃ T : E → F, Isometry T ∧ ∀ v, T (p v) = f v := by
  have adj_eq (v w : V) (h : G.Adj v w) : g v = g w := by
    obtain ⟨s, span, agree⟩ := hedge v w h
    have e : (hg v).affineIsometryOfStrictConvexSpace.toAffineMap =
        (hg w).affineIsometryOfStrictConvexSpace.toAffineMap := by
      apply AffineMap.ext_on span
      rintro _ ⟨u, hu, rfl⟩
      exact (agree u hu).1.trans (agree u hu).2.symm
    exact funext fun x => DFunLike.congr_fun e x
  have walk_eq {v w : V} (walk : G.Walk v w) : g v = g w := by
    induction walk with
    | nil => rfl
    | cons h _ ih => exact (adj_eq _ _ h).trans ih
  obtain ⟨v⟩ := hG.nonempty
  refine ⟨g v, hg v, fun w => ?_⟩
  obtain ⟨walk⟩ := hG v w
  rw [walk_eq walk, hv]

/-- The three anchors lie in the bisector of g x and y. Its affine preimage
contains their entire affine span, so g x lies in the same bisector. -/
lemma extendFacet {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (g : E → F) (hg : Isometry g) (a b c x : E) (y : F)
    (hx : x ∈ affineSpan ℝ ({a,b,c} : Set E))
    (ha : dist y (g a) = dist x a) (hb : dist y (g b) = dist x b)
    (hc : dist y (g c) = dist x c) : g x = y := by
  let B := (AffineSubspace.perpBisector (g x) y).comap
    hg.affineIsometryOfStrictConvexSpace.toAffineMap
  have anchors : ({a,b,c} : Set E) ⊆ B := by
    intro z hz
    change g z ∈ AffineSubspace.perpBisector (g x) y
    rw [AffineSubspace.mem_perpBisector_iff_dist_eq', hg.dist_eq]
    rcases hz with rfl | rfl | hz
    · exact ha.symm
    · exact hb.symm
    · rw [Set.mem_singleton_iff.mp hz, hc]
  exact AffineSubspace.left_mem_perpBisector.mp (affineSpan_le_of_subset_coe anchors hx)

end Arche.Lessons.Astra.GeoCauchySecondLaneTwo1.Gluing

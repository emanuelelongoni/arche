import Arche.Lessons.Astra.AnaNearOSmallGapsAnalysis1.Lists

noncomputable section
namespace Arche.Lessons.Astra.AnaNearOSmallGapsAnalysis1.FiniteHull
open Set Filter Topology
open scoped Real
open Arche.Lessons.First.W5Near.NormMetric (IsNorm)
open Arche.Lessons.Astra.AnaNearOSmallGapsAnalysis1.Shared

variable {N : ℂ → ℝ} {S : Set ℂ}

/-- For a finite set in the unit ball, insert the unit point on each
nonzero ray in addition to the anchors of Step 3. -/
lemma include_points (h : IsNorm ℝ N) (fin : S.Finite) (sub : S ⊆ ball N) :
    ∃ n t, Polygon n t (Shared.unit N ∘ t) ∧ S ⊆ hull n (Shared.unit N ∘ t) := by
  induction S, fin using Set.Finite.induction_on with
  | empty =>
    obtain ⟨_,_,_,ord,_⟩ := Lists.nonempty h
    obtain ⟨n,t,P,_⟩ := Lists.enclose h ord
    exact ⟨n,t,P,empty_subset _⟩
  | @insert x S _ _ ih =>
    obtain ⟨n,t,P,s⟩ := ih ((subset_insert x S).trans sub)
    by_cases zero : x = 0
    · exact ⟨n,t,P,insert_subset (zero.symm ▸ interior_subset P.inside) s⟩
    have pos := h.pos zero
    have one : N ((N x)⁻¹ • x) = 1 := by
      rw [homogeneous h (inv_nonneg.mpr pos.le),inv_mul_cancel₀ pos.ne']
    obtain ⟨t',ord,mem,cover,_⟩ := Lists.insert h P.toTurn one
    refine ⟨_,_,Lists.polygon h ord (interior_mono cover P.inside),
      insert_subset ?_ (s.trans cover)⟩
    have le : N x ≤ 1 := sub (mem_insert _ _)
    have m := (convex_convexHull ℝ _).smul_mem_of_zero_mem (cover (interior_subset P.inside))
      mem (show N x ∈ Icc 0 1 from ⟨pos.le,le⟩)
    rwa [smul_smul,mul_inv_cancel₀ pos.ne',one_smul] at m

/-- Finite generation of the ball suffices, even if the generators are
unordered and may include interior points. -/
theorem exists_traversal (h : IsNorm ℝ N) (fin : S.Finite) (e : ball N = convexHull ℝ S) :
    ∃ n t p, Polygon n t p ∧ ball N = hull n p ∧ circumference N = travel N n p := by
  obtain ⟨n,t,P,s⟩ := include_points h fin (by rw [e]; exact subset_convexHull ℝ _)
  have eq : ball N = hull n (Shared.unit N ∘ t) := by
    refine Subset.antisymm ?_ (Lists.hull_in_ball h t n)
    rw [e]; exact convexHull_min s (convex_convexHull ℝ _)
  exact ⟨_,_,_,P,eq,Lists.perimeter h P eq⟩

end Arche.Lessons.Astra.AnaNearOSmallGapsAnalysis1.FiniteHull

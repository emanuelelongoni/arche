import Arche.Lessons.Astra.AnaPiecesComputation2.Shared

namespace Arche.Lessons.Astra.AnaPiecesComputation2.Geometry
open Shared

lemma shape (h d : ℝ) (hd : 0 < d) (hlt : d < h) :
    (0 : E) ∈ tri h d ∧ Metric.diam (tri h d) = 2*h ∧
    AffineIndependent ℝ ![p (-h) 0, p h 0, p 0 d] := by
  have hh := hd.trans hlt
  have left : p (-h) 0 ∈ tri h d := subset_convexHull ℝ _ (by simp)
  have right : p h 0 ∈ tri h d := subset_convexHull ℝ _ (by simp)
  refine ⟨?_, ?_, ?_⟩
  · have eq : (0 : E) = (1/2 : ℝ) • p (-h) 0 + (1/2 : ℝ) • p h 0 := by
      ext i
      fin_cases i <;> simp [p]
    rw [eq]
    exact convex_convexHull ℝ _ left right (by norm_num) (by norm_num) (by norm_num)
  · have sub : tri h d ⊆ Metric.closedBall 0 h := by
      apply convexHull_min _ (convex_closedBall _ _)
      intro v hv
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl <;>
        simp [Metric.mem_closedBall, EuclideanSpace.norm_eq, Fin.sum_univ_two, p,
          Real.sqrt_sq_eq_abs, abs_of_pos hh, abs_of_pos hd, hlt.le]
    have dist : dist (p (-h) 0) (p h 0) = 2*h := by
      simp [EuclideanSpace.dist_eq, Fin.sum_univ_two, p, Real.dist_eq, Real.sqrt_sq_eq_abs,
        abs_of_neg (show -h-h < 0 by linarith)]
      ring
    exact le_antisymm ((Metric.diam_mono sub Metric.isBounded_closedBall).trans
      (Metric.diam_closedBall hh.le)) (dist ▸ Metric.dist_le_diam_of_mem
        (Metric.isBounded_closedBall.subset sub) left right)
  · rw [affineIndependent_iff_of_fintype]
    intro w hw he i
    rw [Finset.weightedVSub_eq_linear_combination _ hw, Fin.sum_univ_three] at he
    rw [Fin.sum_univ_three] at hw
    have x := congrArg (fun z : E => z 0) he
    have y := congrArg (fun z : E => z 1) he
    simp [p] at x y
    have y0 : w 2 = 0 := y.resolve_right hd.ne'
    have x0 : w 1 - w 0 = 0 := (mul_eq_zero.mp (show (w 1 - w 0)*h = 0 by
      linarith)).resolve_right hh.ne'
    fin_cases i <;> norm_num <;> linarith

end Arche.Lessons.Astra.AnaPiecesComputation2.Geometry

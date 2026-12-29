import Arche.Lessons.Astra.AnaTilesCarleson1.Order
import Arche.Lessons.Astra.AnaTilesCarleson1.Partition

namespace Arche.Lessons.Astra.AnaTilesCarleson1.Geometry
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.AnaTilesCarleson1.Shared
open scoped SchwartzMap FourierTransform ComplexConjugate
set_option maxHeartbeats 600000
open Arche.Lessons.Astra.AnaTilesCarleson1
open Arche.Lessons.Astra.AnaTilesCarleson1.Grid
open Arche.Lessons.Astra.AnaTilesCarleson1.Nested
open Arche.Lessons.Astra.AnaTilesCarleson1.Halves
open Arche.Lessons.Astra.AnaTilesCarleson1.Order Arche.Lessons.Astra.AnaTilesCarleson1.Partition


variable {s u v t : Tile} {T U : Finset Tile} {x y : ℝ} {I J : D}
variable {E : Set ℝ} {ξ : ℝ → ℝ} {a : Tile → ℂ} {m σ : ℝ} {φ : Wave}

theorem in_wide (h : I.len ≤ J.len) (p : x ∈ I.box) (q : x ∈ J.triple) :
    I.box ⊆ J.triple := by
  apply Ico_subset_Ico
  · obtain ⟨z,hz⟩ := grid h (J.j-1)
    have eq : J.lo-J.len = (z:ℝ)*I.len := by
      unfold D.lo;rw [← hz];push_cast;ring
    by_contra! a
    have := cut z (a.trans_eq eq)
    linarith [p.2,q.1]
  · obtain ⟨z,hz⟩ := grid h (J.j+2)
    have eq : J.hi+J.len = (z:ℝ)*I.len := by
      unfold D.hi D.lo;rw [← hz];push_cast;ring
    exact (cut z ((p.1.trans_lt q.2).trans_eq eq)).trans_eq eq.symm

def gap (J I : D) := max 0 (max (I.lo-J.hi) (J.lo-I.hi))

theorem gap_le (p : x ∈ J.box) (q : y ∈ I.box) : gap J I ≤ |x-y| := by
  apply max_le (abs_nonneg _)
  apply max_le
  · linarith [p.2,q.1,neg_le_abs (x-y)]
  · linarith [p.1,q.2,le_abs_self (x-y)]

theorem gap_min (h : I.len ≤ J.len) (no : ¬ I.box ⊆ J.triple) : J.len ≤ gap I J := by
  have b : I.hi ≤ J.lo-J.len ∨ J.hi+J.len ≤ I.lo := by
    by_contra! a
    let x := max I.lo (J.lo-J.len)
    have p : x ∈ I.box := ⟨le_max_left _ _,max_lt (ends I) a.1⟩
    exact no (in_wide h p ⟨le_max_right _ _,max_lt a.2 (by linarith [ends J,pos J])⟩)
  unfold gap
  rcases b with b|b
  · exact le_max_of_le_right (le_max_of_le_left (by linarith))
  · exact le_max_of_le_right (le_max_of_le_right (by linarith))

/-- The distance and length bounds for the remote partition cells. -/
theorem remote (q : Tree T t) (p : J ∈ parts T) (no : ¬J.box ⊆ t.I.triple) :
    t.I.len ≤ gap J t.I ∧ J.len ≤ gap J t.I ∧ gap J t.I ≤ 6*J.len := by
  obtain ⟨u,hu,_,c⟩ := near_parent p (center J)
  have f := (gap_le (center J) ((q u hu).1 (center _))).trans c
  rcases le_total J.len t.I.len with h|h
  · exact ⟨gap_min h no,h.trans (gap_min h no),f⟩
  have z : ¬t.I.box ⊆ J.triple := fun v => p.1 u hu ((q u hu).1.trans v)
  have d := gap_min h z
  rw [gap,max_comm (J.lo-_) (t.I.lo-_)] at d
  exact ⟨h.trans d,d,f⟩

theorem long_inside (q : Tree T t) (p : J ∈ parts T) 
    (lt : s.I.len < t.I.len) (long : 2*J.len < s.I.len) : J.box ⊆ t.I.triple := by
  by_contra no
  obtain ⟨a,_,b⟩ := remote q p no
  linarith [twice lt,four long,pos J]
end
end Arche.Lessons.Astra.AnaTilesCarleson1.Geometry


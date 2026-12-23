import Arche.Lessons.Extremal.Kovari
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Finset.Sym
import Mathlib.Geometry.Euclidean.Basic
open SimpleGraph Finset
namespace Arche.Lessons.Extremal.UnitDistances
open scoped Classical

/-- The points of the Euclidean plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Join two points of `X` if their distance is `1`. -/
def unitGraph (X : Finset Plane) : SimpleGraph X where
  Adj a b := dist (a : Plane) b = 1
  symm := ⟨fun a b h => by rw [dist_comm]; exact h⟩
  loopless := ⟨fun a h => by simp at h⟩

/-- Two different points have at most two common neighbours: these lie on two different circles
of radius `1`. -/
lemma common (X : Finset Plane) (T : Finset X) (hT : #T = 2) :
    #{v | ∀ x ∈ T, (unitGraph X).Adj x v} < 3 := by
  obtain ⟨a, b, ne, rfl⟩ := card_eq_two.mp hT
  by_contra! three
  obtain ⟨p, q, r, hp, hq, hr, pq, pr, qr⟩ := two_lt_card_iff.mp three
  have on (v : X) (h : v ∈ univ.filter fun v => ∀ x ∈ ({a, b} : Finset X), (unitGraph X).Adj x v) :
      dist (v : Plane) a = 1 ∧ dist (v : Plane) b = 1 := by
    have h := (mem_filter.mp h).2
    exact ⟨(SimpleGraph.Adj.symm (h a (by simp)) : dist (v : Plane) a = 1),
      (SimpleGraph.Adj.symm (h b (by simp)) : dist (v : Plane) b = 1)⟩
  rcases EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (V := Plane) (P := Plane)
    (by simp) (Subtype.coe_ne_coe.mpr ne) (Subtype.coe_ne_coe.mpr pq) (on p hp).1 (on q hq).1
    (on r hr).1 (on p hp).2 (on q hq).2 (on r hr).2 with h | h
  · exact pr (Subtype.ext h).symm
  · exact qr (Subtype.ext h).symm

/-- x.comb.extremal.unit-distances.solution. The pairs are unordered pairs of points of `X`. -/
theorem unitDistances (X : Finset Plane) :
    (#{e ∈ X.sym2 | Sym2.lift ⟨fun a b : Plane => dist a b, dist_comm⟩ e = 1} : ℝ) ≤
      1 / √2 * (#X : ℝ) ^ (3 / 2 : ℝ) + #X / 2 := by
  -- The pairs are the edges of the graph.
  have pairs : #{e ∈ X.sym2 | Sym2.lift ⟨fun a b : Plane => dist a b, dist_comm⟩ e = 1} ≤
      #(unitGraph X).edgeFinset := by
    refine (card_le_card (t := (unitGraph X).edgeFinset.image (Sym2.map Subtype.val)) ?_).trans
      card_image_le
    intro e he
    induction e with | _ a b
    simp only [mem_filter, mk_mem_sym2_iff, Sym2.lift_mk] at he
    exact mem_image.mpr ⟨s(⟨a, he.1.1⟩, ⟨b, he.1.2⟩), mem_edgeFinset.mpr he.2, rfl⟩
  refine (Nat.cast_le.mpr pairs).trans ?_
  rcases X.eq_empty_or_nonempty with rfl | ne
  · have : #(unitGraph ∅).edgeFinset = 0 := card_eq_zero.mpr (by
      ext e; induction e with | _ a b; exact absurd a.2 (notMem_empty _))
    rw [this]; norm_num
  have : Nonempty X := ne.to_subtype
  -- The theorem with `t = 2` and `s = 3`.
  have k := Kovari.kovari (unitGraph X) 3 2 (by norm_num) (by norm_num) fun T hT => by
    convert common X T hT
  refine k.trans_eq ?_
  have two : ((3 : ℕ) : ℝ) - 1 = 2 := by norm_num
  have ex : (2 : ℝ) - 1 / (2 : ℕ) = 3 / 2 := by norm_num
  have r : (2 : ℝ) ^ (1 / ((2 : ℕ) : ℝ)) = √2 := by rw [Real.sqrt_eq_rpow]; norm_num
  have half : 1 / √2 = √2 / 2 := by
    have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    field_simp
    linarith
  rw [two, ex, r, half, Fintype.card_coe]
  push_cast
  ring
end Arche.Lessons.Extremal.UnitDistances

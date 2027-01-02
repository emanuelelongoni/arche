import Mathlib.Analysis.Complex.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Sym.Card
import Mathlib.Geometry.Euclidean.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic

/-! Pairs of points at a given distance in the plane `ℂ`, and the fact on drawings that
`geo.incidence.unit-distances` assumes. -/

noncomputable section
open Finset
open scoped Classical
namespace Arche.Lessons.Next.N10Incidence.Shared

/-- The unordered pairs of different points of `M` at the distance `d`. -/
def apart (M : Finset ℂ) (d : ℝ) : Finset (Sym2 ℂ) :=
  (M.offDiag.filter fun x => dist x.1 x.2 = d).image fun x => s(x.1, x.2)

/-- Each unordered pair consists of two ordered pairs. -/
lemma ordered (M : Finset ℂ) (d : ℝ) :
    #(M.offDiag.filter fun x => dist x.1 x.2 = d) = 2 * #(apart M d) := by
  rw [card_eq_sum_card_image (fun x : ℂ × ℂ => s(x.1, x.2)), apart, mul_comm, ← smul_eq_mul]
  refine sum_const_nat fun e he => ?_
  obtain ⟨⟨a, b⟩, hx, rfl⟩ := mem_image.mp he
  simp only [mem_filter, mem_offDiag] at hx
  obtain ⟨⟨ha, hb, hab⟩, hd⟩ := hx
  have : ((M.offDiag.filter fun x => dist x.1 x.2 = d).filter fun x => s(x.1, x.2) = s(a, b)) =
      {(a, b), (b, a)} := by
    ext ⟨x, y⟩
    simp only [mem_filter, mem_offDiag, Sym2.eq_iff, mem_insert, mem_singleton, Prod.mk.injEq]
    constructor
    · exact fun h => h.2
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨⟨⟨ha, hb, hab⟩, hd⟩, by simp⟩
      · exact ⟨⟨⟨hb, ha, hab.symm⟩, by rwa [dist_comm]⟩, by simp⟩
  rw [this, card_pair (by simp [hab])]

/-- Two different points have at most two points at the distance `1` from both. -/
lemma circles {a b x y z : ℂ} (hab : a ≠ b) (hxy : x ≠ y)
    (xa : dist x a = 1) (ya : dist y a = 1) (za : dist z a = 1)
    (xb : dist x b = 1) (yb : dist y b = 1) (zb : dist z b = 1) : z = x ∨ z = y :=
  EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two Complex.finrank_real_complex
    hab hxy xa ya za xb yb zb

/-- `A` is a simple arc in the plane with the ends `a` and `b`. -/
def IsArc (A : Set ℂ) (a b : ℂ) : Prop :=
  ∃ γ : ℝ → ℂ, ContinuousOn γ (Set.Icc 0 1) ∧ Set.InjOn γ (Set.Icc 0 1) ∧
    γ 0 = a ∧ γ 1 = b ∧ γ '' Set.Icc 0 1 = A

lemma IsArc.reverse {A : Set ℂ} {a b : ℂ} (h : IsArc A a b) : IsArc A b a := by
  obtain ⟨γ, c, i, g0, g1, im⟩ := h
  have rev : Set.MapsTo (fun t : ℝ => 1 - t) (Set.Icc 0 1) (Set.Icc 0 1) := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨fun t => γ (1 - t), c.comp (by fun_prop) rev, fun s hs t ht h => ?_, by simpa using g1,
    by simpa using g0, ?_⟩
  · have := i (rev hs) (rev ht) h
    simp only at this; linarith
  · rw [← im]; ext z; constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨1 - t, rev ht, rfl⟩
    · rintro ⟨t, ht, rfl⟩; exact ⟨1 - t, rev ht, by simp⟩

/-- A drawing of a graph in the plane: the vertices are different points, the edges are simple
arcs between their ends, and an edge contains no vertices but its ends. -/
structure IsDrawing {V : Type} (G : SimpleGraph V) (point : V → ℂ) (arc : Sym2 V → Set ℂ) :
    Prop where
  different : Function.Injective point
  simple : ∀ v w, G.Adj v w → IsArc (arc s(v, w)) (point v) (point w)
  avoids : ∀ e ∈ G.edgeSet, ∀ v, point v ∈ arc e → v ∈ e

/-- The fact on drawings that `geo.incidence.unit-distances` states and uses without a proof: if
in a drawing of a finite graph two edges without a common end never meet, then the graph has at
most three times as many edges as vertices. -/
def DrawingFact : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (point : V → ℂ) (arc : Sym2 V → Set ℂ),
    IsDrawing G point arc →
    (∀ e ∈ G.edgeSet, ∀ f ∈ G.edgeSet, (∀ v, ¬ (v ∈ e ∧ v ∈ f)) → Disjoint (arc e) (arc f)) →
    1 ≤ Fintype.card V → Nat.card G.edgeSet ≤ 3 * Fintype.card V

end Arche.Lessons.Next.N10Incidence.Shared

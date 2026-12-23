import Mathlib
import Arche.Lessons.Percolation.Crossings
import Arche.Lessons.Percolation.Symmetry

/-! The rectangle `R` with the vertices `(x, y)`, `0 ≤ x ≤ n + 1`, `0 ≤ y ≤ n`, the rectangle `R*` in
the dual grid, and the paths that cross them. As in `Grid` the pair `(a, b)` stands for the dual
vertex `(a + 1/2, b + 1/2)`. -/

noncomputable section
open MeasureTheory unitInterval Set
open scoped Classical
namespace Arche.Lessons.Percolation.Rectangle
open Arche.Lessons.Percolation.Shared Arche.Lessons.Percolation.Grid
open Arche.Lessons.Percolation.Symmetry

/-- There is a path in `H` from `u` to `v` with all vertices in `S`. -/
def PathIn {V : Type*} (H : SimpleGraph V) (S : Set V) (u v : V) : Prop :=
  ∃ w : H.Walk u v, w.IsPath ∧ ∀ x ∈ w.support, x ∈ S

/-- It is enough to have a walk, which may pass a vertex several times. -/
lemma pathIn_of_walk {V : Type*} {H : SimpleGraph V} {S : Set V} {u v : V} (w : H.Walk u v)
    (h : ∀ x ∈ w.support, x ∈ S) : PathIn H S u v :=
  ⟨w.toPath, w.toPath.2, fun x hx => h x (w.support_toPath_subset_support hx)⟩

lemma PathIn.refl {V : Type*} {H : SimpleGraph V} {S : Set V} {u : V} (h : u ∈ S) :
    PathIn H S u u := pathIn_of_walk .nil (by simpa using h)

lemma PathIn.tail {V : Type*} {H : SimpleGraph V} {S : Set V} {u v x : V} (h : PathIn H S u v)
    (a : H.Adj v x) (hx : x ∈ S) : PathIn H S u x := by
  obtain ⟨w, -, hw⟩ := h
  refine pathIn_of_walk (w.concat a) fun y hy => ?_
  rw [SimpleGraph.Walk.support_concat, List.mem_append,
    List.mem_singleton] at hy
  rcases hy with hy | rfl
  exacts [hw y hy, hx]

/-- The vertices of `R`. -/
def rect (n : ℕ) : Set Pt := {v | 0 ≤ v.1 ∧ v.1 ≤ n + 1 ∧ 0 ≤ v.2 ∧ v.2 ≤ n}

/-- The vertices of `R*`: `1/2 ≤ x ≤ n + 1/2` and `-1/2 ≤ y ≤ n + 1/2`. -/
def rectDual (n : ℕ) : Set Pt := {c | 0 ≤ c.1 ∧ c.1 ≤ n ∧ -1 ≤ c.2 ∧ c.2 ≤ n}

/-- The state of the dual edges, with `true` for the dual edges that are called closed: those that
cross a closed edge. So `openGraph (dualState ω)` is the graph of the closed dual edges. -/
def dualState (ω : grid.edgeSet → Bool) : dual.edgeSet → Bool := fun f => !ω (cross.symm f)

lemma dualState_cross (ω : grid.edgeSet → Bool) (e : grid.edgeSet) :
    dualState ω (cross e) = !ω e := by simp [dualState]

/-- An open path in `R` from the left side to the right side. -/
def Crosses (n : ℕ) (ω : grid.edgeSet → Bool) : Prop :=
  ∃ u v : Pt, u.1 = 0 ∧ v.1 = n + 1 ∧ PathIn (openGraph ω) (rect n) u v

/-- A path of closed dual edges in `R*` from the bottom to the top. -/
def CrossesDual (n : ℕ) (ω : grid.edgeSet → Bool) : Prop :=
  ∃ a b : Pt, a.2 = -1 ∧ b.2 = n ∧ PathIn (openGraph (dualState ω)) (rectDual n) a b

lemma adj_name {ω : grid.edgeSet → Bool} {u v : Pt} (h : (openGraph ω).Adj u v) :
    ∃ n, ω (edge n) = true ∧ (ends n = (u, v) ∨ ends n = (v, u)) := by
  obtain ⟨g, o⟩ := h
  obtain ⟨n, hn⟩ := exists_name g
  refine ⟨n, ?_, hn⟩
  rw [← o]
  congr 1
  refine Subtype.ext ?_
  rcases hn with h | h
  · rw [edge_val, h]
  · rw [edge_val, h]; exact Sym2.eq_swap

lemma adj_ends_open {ω : grid.edgeSet → Bool} {n : Name} (h : ω (edge n) = true) :
    (openGraph ω).Adj (ends n).1 (ends n).2 := ⟨adj_ends n, h⟩

/-- What does not change along the open edges in `S` does not change along a path in `S`. -/
lemma PathIn.invariant {α : Sort*} {ω : grid.edgeSet → Bool} {S : Set Pt} {u v : Pt}
    (h : PathIn (openGraph ω) S u v) {f : Pt → α}
    (hf : ∀ n, ω (edge n) = true → (ends n).1 ∈ S → (ends n).2 ∈ S →
      f (ends n).1 = f (ends n).2) : f u = f v := by
  obtain ⟨w, -, hw⟩ := h
  induction w with
  | nil => rfl
  | @cons u x v a w ih =>
    have hu : u ∈ S := hw u (by simp)
    have hx : x ∈ S := hw x (by simp)
    refine Eq.trans ?_ (ih fun y hy => hw y (by simp [hy]))
    obtain ⟨n, o, c | c⟩ := adj_name a
    · have := hf n o
      rw [c] at this
      exact this hu hx
    · have := hf n o
      rw [c] at this
      exact (this hx hu).symm

end Arche.Lessons.Percolation.Rectangle

import Mathlib
import Arche.Lessons.Percolation.Rectangle

/-! Auxiliary for `Crossing` and `NoInfinite`: how often a dual walk uses the dual edges at a dual
vertex, modulo `2`, and the change of the law at `1/2` if one passes to the dual edges. -/

noncomputable section
open MeasureTheory unitInterval Set
open scoped Classical
namespace Arche.Lessons.Percolation.Strands
open Arche.Lessons.Percolation.Shared Arche.Lessons.Percolation.Grid
open Arche.Lessons.Percolation.Symmetry Arche.Lessons.Percolation.Rectangle

/-- The sum of `q` over the names of the four edges at `c`: the degree of `c`, modulo `2`, if `q`
counts how often an edge is used. -/
def degree (q : Name → ZMod 2) (c : Pt) : ZMod 2 :=
  q (false, c.1, c.2) + q (false, c.1 - 1, c.2) + q (true, c.1, c.2) + q (true, c.1, c.2 - 1)

lemma degree_add (q r : Name → ZMod 2) (c : Pt) : degree (q + r) c = degree q c + degree r c := by
  simp only [degree, Pi.add_apply]; ring

/-- `1` at the point `a`, and `0` elsewhere. -/
def at_ (a c : Pt) : ZMod 2 := if c = a then 1 else 0

/-- `1` for the edge `e`, and `0` for the others. -/
def single (e : Sym2 Pt) (n : Name) : ZMod 2 := if (edge n).1 = e then 1 else 0

lemma single_comm (u v : Pt) : single s(u, v) = single s(v, u) := by rw [Sym2.eq_swap]

/-- One edge has the degree `1` at its two ends. -/
lemma degree_single {u v : Pt} (h : grid.Adj u v) (c : Pt) :
    degree (single s(u, v)) c = at_ u c + at_ v c := by
  have main : ∀ m : Name, degree (single s((ends m).1, (ends m).2)) c =
      at_ (ends m).1 c + at_ (ends m).2 c := by
    intro m
    have e : ∀ n, single s((ends m).1, (ends m).2) n = if n = m then 1 else 0 := fun n => by
      unfold single
      rw [← edge_val]
      simp only [Subtype.val_injective.eq_iff, edge.injective.eq_iff]
    simp only [degree, e, at_]
    obtain ⟨b, x, y⟩ := m
    obtain ⟨z, w⟩ := c
    cases b <;> simp only [ends, Prod.mk.injEq, true_and, reduceCtorEq, false_and, ite_false,
      add_zero, zero_add] <;> congr 1 <;> refine if_congr ?_ rfl rfl <;> omega
  obtain ⟨m, hm | hm⟩ := exists_name h
  · have := main m; rwa [hm] at this
  · have := main m
    rw [hm] at this
    rw [single_comm, this, add_comm]

/-- How often a walk uses the edge with the name `n`, modulo `2`. -/
def uses {a b : Pt} (w : dual.Walk a b) (n : Name) : ZMod 2 := (w.edges.count (edge n).1 : ℕ)

lemma uses_cons {a x b : Pt} (h : dual.Adj a x) (w : dual.Walk x b) :
    uses (.cons h w) = single s(a, x) + uses w := by
  funext n
  simp only [uses, single, SimpleGraph.Walk.edges_cons, List.count_cons, Pi.add_apply, beq_iff_eq]
  by_cases c : (edge n).1 = s(a, x)
  · simp [c, add_comm]
  · simp [c, Ne.symm c]

/-- A walk from `a` to `b` has even degrees, except for the ends if they are different. -/
lemma degree_uses {a b : Pt} (w : dual.Walk a b) (c : Pt) :
    degree (uses w) c = at_ a c + at_ b c := by
  induction w with
  | nil =>
    rw [CharTwo.add_self_eq_zero]
    simp [degree, uses]
  | @cons a x b h w ih =>
    rw [uses_cons, degree_add, degree_single h, ih, add_assoc, ← add_assoc (at_ x c),
      CharTwo.add_self_eq_zero, zero_add]

lemma mem_of_uses {a b : Pt} {w : dual.Walk a b} {n : Name} (h : uses w n ≠ 0) :
    (edge n).1 ∈ w.edges := by
  by_contra c
  exact h (by simp [uses, List.count_eq_zero_of_not_mem c])

/-! ### The law of the dual edges -/

lemma measurable_dualState : Measurable dualState := by unfold dualState; fun_prop

/-- For `p = 1/2` the closed dual edges behave exactly like the open edges. -/
lemma map_dualState : (law grid.edgeSet half).map dualState = law dual.edgeSet half := by
  have h1 : (law grid.edgeSet half).map (fun ω f => ω (cross.symm f)) = law dual.edgeSet half :=
    map_reindex cross.symm.injective
  have h2 := map_not (E := dual.edgeSet) half
  rw [symm_half] at h2
  have h3 := Measure.map_map (μ := law grid.edgeSet half) (g := fun (ω : dual.edgeSet → Bool) e => !ω e)
    (f := fun (ω : grid.edgeSet → Bool) f => ω (cross.symm f)) (by fun_prop) (by fun_prop)
  rw [h1, h2] at h3
  exact h3.symm

lemma law_dualState {A : Set (dual.edgeSet → Bool)} (mA : MeasurableSet A) :
    law grid.edgeSet half {ω | dualState ω ∈ A} = law dual.edgeSet half A := by
  have := Measure.map_apply (μ := law grid.edgeSet half) measurable_dualState mA
  rw [map_dualState] at this
  exact this.symm

end Arche.Lessons.Percolation.Strands

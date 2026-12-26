import Mathlib.Logic.Function.Basic
import Mathlib.Tactic

/-! Graphs need two places (`cat.looks.graphs`): the graph `D` with one vertex and the graph `A`
with one edge together tell homomorphisms apart, and no single graph does. The graphs are directed.
Loops, and several edges with the same source and target, are allowed. -/

namespace Arche.Lessons.Next.N6Looks.Graphs

universe u

/-- A directed graph: a set of vertices, a set of edges, and the source and the target of each
edge. -/
structure Graph where
  V : Type u
  E : Type u
  src : E → V
  tgt : E → V

/-- A homomorphism: a map on vertices and a map on edges that keep source and target. -/
@[ext]
structure Hom (X Y : Graph.{u}) where
  v : X.V → Y.V
  e : X.E → Y.E
  src_e : ∀ k, Y.src (e k) = v (X.src k)
  tgt_e : ∀ k, Y.tgt (e k) = v (X.tgt k)

/-- `f.comp s` is `f ∘ s`, first `s` and then `f`. -/
def Hom.comp {X Y Z : Graph.{u}} (f : Hom Y Z) (s : Hom X Y) : Hom X Z where
  v := f.v ∘ s.v
  e := f.e ∘ s.e
  src_e k := by simp [f.src_e, s.src_e]
  tgt_e k := by simp [f.tgt_e, s.tgt_e]

/-- The two vertices of `A`. -/
inductive Two : Type u
  | fst
  | snd

/-- The graph with one vertex and no edge. -/
def D : Graph.{u} := ⟨PUnit, PEmpty, PEmpty.elim, PEmpty.elim⟩

/-- The graph with two vertices and one edge, from the first to the second. -/
def A : Graph.{u} := ⟨Two, PUnit, fun _ => .fst, fun _ => .snd⟩

/-- Step 1. The arrow from `D` that picks the vertex `x`: no edge of `D` asks for anything. -/
def pickVertex {X : Graph.{u}} (x : X.V) : Hom D X where
  v _ := x
  e k := PEmpty.elim k
  src_e k := PEmpty.elim k
  tgt_e k := PEmpty.elim k

/-- Step 1. The arrow from `A` that picks the edge `k`: the two vertices of `A` go to the source
and to the target of `k`. -/
def pickEdge {X : Graph.{u}} (k : X.E) : Hom A X where
  v t := match t with
    | .fst => X.src k
    | .snd => X.tgt k
  e _ := k
  src_e _ := rfl
  tgt_e _ := rfl

/-- Step 1. An arrow `D → X` is the choice of a vertex of `X`. -/
theorem vertices (X : Graph.{u}) :
    Function.Bijective (fun s : Hom D X => s.v PUnit.unit) := by
  refine ⟨fun s t h => ?_, fun x => ⟨pickVertex x, rfl⟩⟩
  ext k
  · exact h
  · exact PEmpty.elim k

/-- Step 1. An arrow `A → X` is the choice of an edge of `X`. -/
theorem edges (X : Graph.{u}) :
    Function.Bijective (fun s : Hom A X => s.e PUnit.unit) := by
  refine ⟨fun s t h => ?_, fun k => ⟨pickEdge k, rfl⟩⟩
  have h' : s.e PUnit.unit = t.e PUnit.unit := h
  ext k
  · cases k with
    | fst => exact (s.src_e PUnit.unit).symm.trans ((congrArg X.src h').trans (t.src_e _))
    | snd => exact (s.tgt_e PUnit.unit).symm.trans ((congrArg X.tgt h').trans (t.tgt_e _))
  · exact h'

/-- Step 2. Two different homomorphisms differ at a vertex or at an edge, and this vertex or edge
is an arrow from `D` or from `A`. -/
theorem together {X Y : Graph.{u}} {f g : Hom X Y} (h : f ≠ g) :
    (∃ s : Hom D X, f.comp s ≠ g.comp s) ∨ ∃ s : Hom A X, f.comp s ≠ g.comp s := by
  have hd : (∃ x, f.v x ≠ g.v x) ∨ ∃ k, f.e k ≠ g.e k := by
    by_contra hn
    push Not at hn
    exact h (Hom.ext (funext hn.1) (funext hn.2))
  rcases hd with ⟨x, hx⟩ | ⟨k, hk⟩
  · exact .inl ⟨pickVertex x, fun he => hx (congrArg (fun s => s.v PUnit.unit) he)⟩
  · exact .inr ⟨pickEdge k, fun he => hk (congrArg (fun s => s.e PUnit.unit) he)⟩

/-- `S` is a separator: arrows out of `S` tell any two different homomorphisms apart. -/
def IsSeparator (S : Graph.{u}) : Prop :=
  ∀ (X Y : Graph.{u}) (f g : Hom X Y), f ≠ g → ∃ s : Hom S X, f.comp s ≠ g.comp s

/-- The graph `Y` of step 3: two vertices and no edge. -/
def TwoPoints : Graph.{u} := ⟨Two, PEmpty, PEmpty.elim, PEmpty.elim⟩

/-- The graph `Z` of step 3: two vertices and two edges from the first to the second. -/
def Parallel : Graph.{u} := ⟨Two, Two, fun _ => .fst, fun _ => .snd⟩

/-- Step 3, first half. A separator has no edge, because it has an arrow to `D`. -/
theorem no_edge {S : Graph.{u}} (hS : IsSeparator S) : IsEmpty S.E := by
  have hne : (pickVertex Two.fst : Hom D TwoPoints.{u}) ≠ pickVertex Two.snd := fun h =>
    Two.noConfusion (congrArg (fun s : Hom D TwoPoints.{u} => s.v PUnit.unit) h)
  obtain ⟨s, -⟩ := hS _ _ _ _ hne
  exact ⟨fun k => PEmpty.elim (s.e k)⟩

/-- Step 3, second half. The two arrows from `A` to the two parallel edges agree on vertices. So a
graph without edges does not tell them apart. -/
theorem no_separator (S : Graph.{u}) : ¬ IsSeparator S := by
  intro hS
  have hE := no_edge hS
  have hne : (pickEdge Two.fst : Hom A Parallel.{u}) ≠ pickEdge Two.snd := fun h =>
    Two.noConfusion (congrArg (fun s : Hom A Parallel.{u} => s.e PUnit.unit) h)
  obtain ⟨s, hs⟩ := hS _ _ _ _ hne
  refine hs (Hom.ext ?_ (funext fun k => hE.elim k))
  have hv : (pickEdge Two.fst : Hom A Parallel.{u}).v = (pickEdge Two.snd).v := by
    funext t
    cases t <;> rfl
  exact congrArg (· ∘ s.v) hv

/-- `cat.looks.graphs.proof`. (a) Arrows from `D` are vertices, and arrows from `A` are edges.
(b) `D` and `A` together tell different homomorphisms apart. (c) No single graph is a
separator. -/
theorem graphs :
    (∀ X : Graph.{u}, Function.Bijective (fun s : Hom D X => s.v PUnit.unit) ∧
      Function.Bijective (fun s : Hom A X => s.e PUnit.unit)) ∧
    (∀ (X Y : Graph.{u}) (f g : Hom X Y), f ≠ g →
      (∃ s : Hom D X, f.comp s ≠ g.comp s) ∨ ∃ s : Hom A X, f.comp s ≠ g.comp s) ∧
    ¬ ∃ S : Graph.{u}, IsSeparator S :=
  ⟨fun X => ⟨vertices X, edges X⟩, fun _ _ _ _ h => together h,
    fun ⟨S, hS⟩ => no_separator S hS⟩

end Arche.Lessons.Next.N6Looks.Graphs

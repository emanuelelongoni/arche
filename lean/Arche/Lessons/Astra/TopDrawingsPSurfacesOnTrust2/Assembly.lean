import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.VerticalEdges
import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.Triangulate

/-! Assemble the old and new edges after the choice of strips. The input records which curve each graph follows and how different closed chart pieces may meet. -/

noncomputable section
namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.Assembly

open Set Metric Filter Topology
open scoped Classical Manifold ContDiff RealInnerProductSpace
open Function Arche.Lessons.Manifolds Arche.Lessons.Manifolds.ChartFields
open Curves MatchEdges Shared Windows RimCuts SheetDisc VerticalEdges StripNet Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1
set_option linter.unusedSectionVars false
set_option maxHeartbeats 950000


/-- A finite collection of smooth arcs cut only at their original
ends. All intersections are marked. A rim will contribute two arcs. -/
structure Sketch (M : Type) [TopologicalSpace M] [ChartedSpace Plane M] where
  P : Set M
  C : Set (Curve M)
  fp : P.Finite
  fc : C.Finite
  ends : ∀ p ∈ C, p.ends ⊆ P
  common : ∀ p ∈ C, ∀ q ∈ C, p ≠ q → p.trace ∩ q.trace ⊆ P

variable {M ι : Type} [TopologicalSpace M] [ChartedSpace Plane M] [T2Space M]
  [IsManifold (𝓡 2) ∞ M] [IsManifold (𝓡 2) 1 M]

namespace Sketch
variable (G : Sketch M)

def lines := G.P ∪ ⋃ p ∈ G.C, p.trace
lemma included {p} (hp : p ∈ G.C) : p.trace ⊆ G.lines :=
  fun _ h => .inr (mem_iUnion₂.mpr ⟨p,hp,h⟩)
end Sketch

lemma inside_open (s : Band) : IsOpen s.inside := by
  refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
  have h := Icc_mem_nhds hz.1.1 hz.1.2
  have a := (s.cl.continuousAt h).comp (Complex.continuous_re.continuousAt (x := z))
  have b := (s.cu.continuousAt h).comp (Complex.continuous_re.continuousAt (x := z))
  have m : ∀ᶠ w in 𝓝 z, w.re ∈ Ioo s.a s.b :=
    Complex.continuous_re.continuousAt (Ioo_mem_nhds hz.1.1 hz.1.2)
  exact m.and ((a.eventually_lt Complex.continuous_im.continuousAt hz.2.1).and
    (Complex.continuous_im.continuousAt.eventually_lt b hz.2.2))

lemma open_face (T : Sheet M) : IsOpen T.interior := by
  have h := T.c.symm.toOpenPartialHomeomorph.isOpen_image_source_inter (inside_open T.s)
  rwa [inter_eq_self_of_subset_right (show T.s.inside ⊆ T.c.symm.toOpenPartialHomeomorph.source
    from (belongs _).trans T.target)] at h

structure Layout (G : Sketch M) (ι : Type) where
  T : ι → Sheet M
  V : Set M
  fin : V.Finite
  have_marks : G.P ⊆ V
  old : V ⊆ G.lines
  tips : ∀ i, Tips (T i) V
  dis : ∀ i j, i ≠ j → Disjoint (T i).interior (T j).interior
  cover : ∀ x, ∃ i, x ∈ (T i).closed
  off : ∀ i, Disjoint (T i).interior G.lines
  meets : ∀ i j, (T i).c ≠ (T j).c → (T i).closed ∩ (T j).closed ⊆ G.lines
  vertical : ∀ i p, vert p → (T i).edge p ∩ G.lines ⊆ V
  graph : ∀ i p, ¬ vert p → ∃ q ∈ G.C, (T i).edge p ⊆ q.trace

variable {G : Sketch M}
namespace Layout
variable (B : Layout G ι)

abbrev Old := Σ p : G.C, Subarcs.Piece p.val B.V

def part (j : B.Old) := Subarcs.arc j.1.val j.2

lemma old_finite : Finite B.Old := by
  have := G.fc.to_subtype
  have : ∀ p : G.C, Finite (Subarcs.Piece p.val B.V) :=
    fun p => Subarcs.pieces _ (B.fin.inter_of_right _)
  infer_instance

lemma old_in (j : B.Old) : (B.part j).trace ⊆ G.lines :=
  (Subarcs.trace _ _).trans (G.included j.1.2)

lemma old_edge (j : B.Old) : SmoothEdge B.V (B.part j).trace := by
  refine ⟨B.part j,rfl,Subset.antisymm (fun x hx =>
    ⟨(B.part j).end_mem hx,Subarcs.tips _ _ hx⟩) ?_⟩
  rintro x ⟨m,h⟩
  by_contra n
  exact Subarcs.avoids j.1.val j.2 ((B.part j).core_eq.symm.subset ⟨m,n⟩) h

lemma old_equal (i j : B.Old) {x} (a : x ∈ (B.part i).trace) (b : x ∈ (B.part j).trace)
    (n : x ∉ B.V) : (B.part i).trace = (B.part j).trace := by
  have eq : i.1 = j.1 := Subtype.ext (Classical.byContradiction fun ne => n (B.have_marks
    (G.common _ i.1.2 _ j.1.2 ne ⟨Subarcs.trace _ _ a,Subarcs.trace _ _ b⟩)))
  have h : x ∈ (B.part i).core := (B.part i).core_eq.symm.subset
    ⟨a,fun e => n (Subarcs.tips _ _ e)⟩
  rcases i with ⟨p,i⟩
  rcases j with ⟨q,j⟩
  change p = q at eq
  subst q
  exact congrArg (fun u => (Subarcs.arc p.val u).trace) (Subarcs.exclusive _ h b)

def C (i : ι) := (RimCuts.split _ _ B.fin (B.tips i)).choose
lemma cuts (i : ι) : Divides (B.T i) B.V (B.C i) :=
  (RimCuts.split _ _ B.fin (B.tips i)).choose_spec

abbrev All := Σ i, (B.T i).s.Occ (B.C i)
def seg (j : B.All) := (B.T j.1).s.part (B.C j.1) j.2
def side (j : B.All) := (B.T j.1).edge (B.seg j)
def edges := range (fun j => (B.part j).trace) ∪ range B.side

lemma sideOn (j : B.All) : B.side j ⊆ RadialCells.border (B.T j.1).interior := by
  rw [bd]; exact edge_sub _ _

lemma sideClosed (j : B.All) : B.side j ⊆ (B.T j.1).closed := by
  rw [← closure_eq]
  exact fun _ h => (B.sideOn j h).1

lemma type {e} (he : e ∈ B.edges) :
    (∃ i : B.Old, (B.part i).trace = e) ∨ (∃ i : B.All, vert (B.seg i) ∧ B.side i = e) := by
  rcases he with h|⟨j,rfl⟩
  · exact .inl h
  by_cases v : vert (B.seg j)
  · exact .inr ⟨j,v,rfl⟩
  obtain ⟨p,hp,m⟩ := B.graph j.1 _ v
  obtain ⟨l,r,a⟩ := B.cuts j.1 j.2
  obtain ⟨u,h⟩ := Subarcs.recognize p (B.seg j).ab _ (edge_cont _ (B.seg j))
    ((B.T j.1).injective _) (mapsTo_iff_image_subset.mpr m) l r a
  exact .inl ⟨⟨⟨p,hp⟩,u⟩,h.symm⟩

lemma all_smooth (e) (h : e ∈ B.edges) : SmoothEdge B.V e := by
  rcases B.type h with ⟨i,rfl⟩|⟨i,v,rfl⟩
  · exact B.old_edge i
  · exact VerticalEdges.smooth v (B.cuts _ _)

lemma apart (e) (he : e ∈ B.edges) (f) (hf : f ∈ B.edges)
    (x) (hx : x ∈ e) (hy : x ∈ f) (n : x ∉ B.V) : e = f := by
  rcases B.type he with ⟨i,rfl⟩|⟨i,v,rfl⟩ <;> rcases B.type hf with ⟨j,rfl⟩|⟨j,w,rfl⟩
  · exact B.old_equal i j hx hy n
  · exact (n (B.vertical _ _ w ⟨hy,B.old_in i hx⟩)).elim
  · exact (n (B.vertical _ _ v ⟨hx,B.old_in j hy⟩)).elim
  · have c : (B.T i.1).c = (B.T j.1).c := by
      by_contra g
      exact n (B.vertical _ _ v ⟨hx,B.meets _ _ g ⟨B.sideClosed i hx,B.sideClosed j hy⟩⟩)
    exact VerticalEdges.unique v w (B.cuts _ _) (B.cuts _ _) c hx hy n

lemma off_edges (i : ι) (x : M) (h : x ∈ (B.T i).interior) :
    x ∉ B.V ∧ ∀ e ∈ B.edges, x ∉ e := by
  have g : x ∉ G.lines := Set.disjoint_left.mp (B.off i) h
  refine ⟨fun v => g (B.old v),fun _ he m => ?_⟩
  rcases he with ⟨j,rfl⟩ | ⟨j,rfl⟩
  · exact g (B.old_in j m)
  · by_cases eq : i = j.1
    · subst i; exact (B.sideOn j m).2 h
    · have sub : (B.T j.1).interior ⊆ (B.T i).interiorᶜ := fun _ a =>
        Set.disjoint_left.mp (B.dis j.1 i (Ne.symm eq)) a
      exact closure_minimal sub (open_face _).isClosed_compl (B.sideOn j m).1 h

def net [Finite ι] : Net M ι where
  V := B.V
  E := B.edges
  fv := B.fin
  fe := by
    have := B.old_finite
    exact (finite_range _).union (finite_range _)
  arcs := B.all_smooth
  apart := B.apart
  T := B.T
  tips := B.tips
  C := B.C
  cuts := B.cuts
  trace i j := .inr ⟨⟨i,j⟩,rfl⟩
  cover := B.cover
  dis := B.dis
  off := B.off_edges

lemma original (p) (hp : p ∈ G.C) : ∃ E ⊆ B.edges, p.trace = ⋃₀ E := by
  refine ⟨range (fun i : Subarcs.Piece p B.V => (Subarcs.arc p i).trace),?_,?_⟩
  · rintro e ⟨i,rfl⟩
    exact .inl ⟨⟨⟨p,hp⟩,i⟩,rfl⟩
  · rw [sUnion_range]; exact Subarcs.union p ((G.ends p hp).trans B.have_marks)
      (B.fin.inter_of_right _)
end Layout

end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.Assembly

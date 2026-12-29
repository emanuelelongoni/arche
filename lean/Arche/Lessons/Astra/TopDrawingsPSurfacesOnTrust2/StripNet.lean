import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.RimCuts
import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.Cellulation
import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1.Nudge

/-! The net resulting from the strip construction. The border is divided in four ordered chains. Each occurrence traces one entire smooth edge, every face closure is an embedded disc and the actual open cells partition the surface. -/

noncomputable section
namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.StripNet

open Set Metric Filter Topology
open scoped Classical Manifold ContDiff RealInnerProductSpace
open Function Arche.Lessons.Manifolds Arche.Lessons.Manifolds.ChartFields
open Curves MatchEdges Shared Windows SheetDisc RadialCells Cellulation RimCuts Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1
set_option linter.unusedSectionVars false
set_option maxHeartbeats 950000


variable {M ι : Type} [TopologicalSpace M] [ChartedSpace Plane M] [T2Space M]

/-- Endpoints and smooth extensions are recorded independently of how
a face traces the edge. For example a graph need not be smooth as a
function of x at a vertical tangent. -/
def SmoothEdge (V e : Set M) := ∃ p : Curve M, p.trace = e ∧ p.ends = e ∩ V

structure Net (M ι : Type) [TopologicalSpace M] [ChartedSpace Plane M] where
  V : Set M
  E : Set (Set M)
  fv : V.Finite
  fe : E.Finite
  arcs : ∀ e ∈ E, SmoothEdge V e
  apart : ∀ e ∈ E, ∀ e' ∈ E, ∀ x ∈ e, x ∈ e' → x ∉ V → e = e'
  T : ι → Sheet M
  tips : ∀ i, Tips (T i) V
  C : ∀ i, (T i).s.Cuts
  cuts : ∀ i, Divides (T i) V (C i)
  trace : ∀ i j, (T i).edge ((T i).s.part (C i) j) ∈ E
  cover : ∀ x, ∃ i, x ∈ (T i).closed
  dis : ∀ i j, i ≠ j → Disjoint (T i).interior (T j).interior
  off : ∀ i, ∀ x ∈ (T i).interior, x ∉ V ∧ ∀ e ∈ E, x ∉ e

namespace Net
variable (A : Net M ι)

def draw : Nudge.Drawing (𝓡 2) M where
  corners := A.V
  edges := A.E
  fc := A.fv
  fe := A.fe
  arcs e he := by
    obtain ⟨p,rfl,_⟩ := A.arcs e he
    exact to_arc p

abbrev Id := A.V ⊕ A.E ⊕ ι

def corner (x : A.V) : A.Id := .inl x
def edge (e : A.E) : A.Id := .inr (.inl e)
def face (i : ι) : A.Id := .inr (.inr i)
def dim : A.Id → ℕ
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2
def cell : A.Id → Set M
  | .inl x => {x.val}
  | .inr (.inl e) => e.val \ A.V
  | .inr (.inr i) => (A.T i).interior

lemma arc (e : A.E) :
    ∃ p : Curve M, p.trace = e.val ∧ p.ends = e.val ∩ A.V ∧ p.core = A.cell (A.edge e) := by
  obtain ⟨p,h,t⟩ := A.arcs e.val e.2
  exact ⟨p,h,t,by rw [p.core_eq,h,t]; change _ = e.val \ A.V; ext; simp⟩

lemma eclose (e : A.E) : closure (A.cell (A.edge e)) = e.val := by
  obtain ⟨p,h,_,t⟩ := A.arc e
  rw [← t,p.closed,h]

lemma fcl (i : ι) : closure (A.cell (A.face i)) = (A.T i).closed :=
  closure_eq _

lemma nonempty (i : A.Id) : (A.cell i).Nonempty := by
  rcases i with v | e | i
  · exact ⟨v.val,rfl⟩
  · obtain ⟨p,_,_,h⟩ := A.arc e
    exact ((nonempty_Ioo.mpr p.ab).image p.f).mono h.subset
  · let T := A.T i
    obtain ⟨x,hx⟩ := nonempty_Ioo.mpr T.s.ab
    obtain ⟨y,hy⟩ := nonempty_Ioo.mpr (T.s.gap x hx)
    exact ⟨_,(⟨x,y⟩ : ℂ),⟨hx,hy⟩,rfl⟩

lemma unique (i j : A.Id) (x : M) (hx : x ∈ A.cell i) (hy : x ∈ A.cell j) : i = j := by
  rcases i with v|e|i <;> rcases j with w|f|j
  · exact congrArg Sum.inl (Subtype.ext ((show x = v.val from hx).symm.trans hy))
  · exact (hy.2 ((show x = v.val from hx).symm ▸ v.2)).elim
  · exact ((A.off j x hy).1 ((show x = v.val from hx).symm ▸ v.2)).elim
  · exact (hx.2 ((show x = w.val from hy).symm ▸ w.2)).elim
  · exact congrArg (fun a => A.edge a) (Subtype.ext (A.apart _ e.2 _ f.2 x hx.1 hy.1 hx.2))
  · exact ((A.off j x hy).2 _ e.2 hx.1).elim
  · exact ((A.off i x hx).1 ((show x = w.val from hy).symm ▸ w.2)).elim
  · exact ((A.off i x hx).2 _ f.2 hy.1).elim
  · exact congrArg A.face (Classical.byContradiction fun n => Set.disjoint_left.mp (A.dis i j n) hx hy)

def side (i : ι) (j : (A.T i).s.Occ (A.C i)) : A.E := ⟨_,A.trace i j⟩
lemma side_on (i : ι) (j) : (A.side i j).val ⊆ border (A.T i).interior := by
  rw [bd]; exact edge_sub _ _

lemma front (j : A.Id) {x} (hx : x ∈ border (A.cell j)) :
    ∃ i, A.dim i < A.dim j ∧ x ∈ A.cell i ∧ A.cell i ⊆ closure (A.cell j) := by
  rcases j with v | e | i
  · have h : x ∈ closure ({v.val} : Set M) := hx.1
    rw [closure_singleton] at h
    exact (hx.2 h).elim
  · have m := (A.eclose e).subset hx.1
    have v : x ∈ A.V := Classical.byContradiction fun n => hx.2 ⟨m,n⟩
    exact ⟨A.corner ⟨x,v⟩,Nat.zero_lt_one,rfl,singleton_subset_iff.mpr hx.1⟩
  · by_cases v : x ∈ A.V
    · exact ⟨A.corner ⟨x,v⟩,show 0 < 2 by decide,rfl,singleton_subset_iff.mpr hx.1⟩
    obtain ⟨j,h⟩ := edge_at _ _ (C := A.C i) (A.tips i) ((bd (A.T i)).subset hx) v
    exact ⟨A.edge (A.side i j),show 1 < 2 by decide,⟨h,v⟩,fun _ a =>
      (A.side_on i j a.1).1⟩

lemma rel {i j : A.Id} {x} (hx : x ∈ A.cell i) (hy : x ∈ closure (A.cell j)) (ne : i ≠ j) :
    A.dim i < A.dim j ∧ A.cell i ⊆ closure (A.cell j) := by
  obtain ⟨k,d,h,g⟩ := A.front j (show x ∈ border (A.cell j) from
    ⟨hy,fun m => ne (A.unique i j x hx m)⟩)
  rw [A.unique _ _ _ hx h]
  exact ⟨d,g⟩

lemma covers (x : M) : ∃ i, x ∈ A.cell i := by
  obtain ⟨i,h⟩ := A.cover x
  by_cases a : x ∈ A.cell (A.face i)
  · exact ⟨_,a⟩
  obtain ⟨j,_,b,_⟩ := A.front (A.face i) (show x ∈ border _ from ⟨(A.fcl i).symm.subset h,a⟩)
  exact ⟨_,b⟩

def cells : Cells M A.Id where
  dim := A.dim
  cell := A.cell
  contain i j x hx hy := by
    by_cases ne : i = j
    · subst j; exact subset_closure
    exact (A.rel hx hy ne).2
  less i j ne h := by
    obtain ⟨_,x⟩ := A.nonempty i
    exact (A.rel x (h x) ne).1
  cover := A.covers
  unique := A.unique
  point := by
    rintro (v|e|i) h
    · exact ⟨_,rfl⟩
    · exact absurd (show 1 = 0 from h) (by decide)
    · exact absurd (show 2 = 0 from h) (by decide)
  disc := by
    rintro (v|e|i) h
    · exact absurd (show 0 < 0 from h) (by decide)
    · obtain ⟨p,_,_,hp⟩ := A.arc e
      exact hp ▸ Subarcs.radial p
    · exact SheetDisc.radial (A.T i)

lemma lines (i : ι) : rimSet (A.T i) ⊆ A.draw.lines := by
  intro x hx
  by_cases m : x ∈ A.V
  · exact .inl m
  obtain ⟨j,h⟩ := edge_at _ _ (C := A.C i) (A.tips i) hx m
  exact .inr (mem_iUnion₂.mpr ⟨_,A.trace i j,h⟩)

lemma complement {x} (h : x ∉ A.draw.lines) : ∃ i, x ∈ (A.T i).interior := by
  obtain ⟨i,hi⟩ := A.cover x
  refine ⟨i,Classical.byContradiction fun e => h (A.lines i ?_)⟩
  rw [← bd]
  exact ⟨(closure_eq _).symm.subset hi,e⟩

lemma interior_off (i : ι) {x} (h : x ∈ (A.T i).interior) : x ∉ A.draw.lines := by
  rintro (v|m)
  · exact (A.off i x h).1 v
  obtain ⟨e,he,hx⟩ := mem_iUnion₂.mp m
  exact (A.off i x h).2 _ he hx
end Net

end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.StripNet

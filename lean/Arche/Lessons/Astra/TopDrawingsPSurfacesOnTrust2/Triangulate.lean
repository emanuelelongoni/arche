import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.StripNet
import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.Fans

/-! The order complex of the strip net has the corners, edges and faces as vertices. Identify each original edge and supply the precise input used by the index and two-sides arguments. -/

noncomputable section
namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.Triangulate

open Set Metric Filter Topology
open scoped Classical Manifold ContDiff RealInnerProductSpace
open Function Arche.Lessons.Manifolds Arche.Lessons.Manifolds.ChartFields
open Curves MatchEdges Shared Windows StripNet SheetDisc RadialCells Cellulation RimCuts Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1
set_option linter.unusedSectionVars false
set_option maxHeartbeats 950000


open Arche.Lessons.Singular.Space (sp supp)
variable {M ι : Type} [TopologicalSpace M] [ChartedSpace Plane M] [T2Space M]
  [IsManifold (𝓡 2) ∞ M] [IsManifold (𝓡 2) 1 M] (A : Net M ι)

lemma point_edge {v : M} (h : v ∈ A.V) {e : A.E} (m : v ∈ e.val) :
    A.cells.R.below (A.corner ⟨v,h⟩) (A.edge e) :=
  ⟨by simp [Net.edge,Net.corner],singleton_subset_iff.mpr ((A.eclose e).symm.subset m)⟩

variable [Fintype A.Id] [LinearOrder A.Id]

lemma vertices (e : A.E) :
    ∃ a b : A.V, a ≠ b ∧ ∀ v, A.cells.R.below v (A.edge e) ↔ v = A.corner a ∨ v = A.corner b := by
  obtain ⟨p,h,t,_⟩ := A.arc e
  have l := t.subset (mem_insert _ _)
  have r := t.subset (Or.inr rfl)
  let a : A.V := ⟨p.f p.a,l.2⟩
  let b : A.V := ⟨p.f p.b,r.2⟩
  refine ⟨a,b,fun e => p.ne (congrArg Subtype.val e),fun v => ⟨fun g => ?_,?_⟩⟩
  · obtain ⟨x,hx⟩ := A.nonempty v
    have m : x ∈ border (A.cell (A.edge e)) := A.cells.boundary g hx
    have n := (A.eclose e).subset m.1
    have ends : x ∈ p.ends := t.symm.subset ⟨n,Classical.byContradiction fun h => m.2 ⟨n,h⟩⟩
    rcases ends with a'|b'
    · exact .inl (A.unique _ _ _ hx a')
    · exact .inr (A.unique _ _ _ hx b')
  · rintro (rfl|rfl)
    · exact point_edge A l.2 l.1
    · exact point_edge A r.2 r.1

abbrev Face := {i // A.dim i = 2}
def number (i : ι) : Face A := ⟨A.face i,rfl⟩
lemma index (i : Face A) : ∃ j, A.face j = i.val := by
  rcases i with ⟨v | e | i,h⟩
  · contradiction
  · exact absurd (show 1 = 2 from h) (by decide)
  · exact ⟨i,rfl⟩
def atFace (i : Face A) := (index A i).choose
lemma idx (i : Face A) : A.face (atFace A i) = i.val := (index A i).choose_spec
lemma num (i : ι) : atFace A (number A i) = i := Sum.inr.inj (Sum.inr.inj (idx A _))

def net : PullNet.Net M (Face A) A.Id A.draw.lines where
  face i := A.T (atFace A i)
  divide i := A.C (atFace A i)
  label i j := A.edge (A.side (atFace A i) j)
  once i := by
    intro x y e
    have h := Sum.inl.inj (Sum.inr.inj e)
    exact RimCuts.once _ _ (A.cuts _) (congrArg Subtype.val h)
  agree := by
    intro i j x y e
    exact congrArg Subtype.val (Sum.inl.inj (Sum.inr.inj e))
  dis i j h := A.dis _ _ (fun e => h (Subtype.ext
    ((idx A i).symm.trans ((congrArg A.face e).trans (idx A j)))))
  off x h := by
    obtain ⟨i,hi⟩ := A.complement h
    exact ⟨number A i,by rw [num]; exact hi⟩
  on_lines i := A.lines _

lemma cover (x) : ∃ i, x ∈ ((net A).face i).closed := by
  obtain ⟨i,h⟩ := A.cover x
  exact ⟨number A i,by change x ∈ (A.T (atFace A (number A i))).closed; rwa [num]⟩

lemma incidence (i : ι) (j) : A.cells.R.below (A.edge (A.side i j)) (A.face i) :=
  ⟨by simp [Net.edge,Net.face],fun _ hx => (A.side_on i j hx.1).1⟩

lemma label (i : Face A) (v) : v ∈ range ((net A).label i) ↔
    A.dim v = 1 ∧ A.cells.R.below v i.val := by
  let t := atFace A i
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨rfl,(idx A i) ▸ incidence A t j⟩
  · rintro ⟨d,h⟩
    have ee : ∃ e, v = A.edge e := by
      rcases v with x|e|j
      · contradiction
      · exact ⟨e,rfl⟩
      · exact absurd (show 2 = 1 from d) (by decide)
    obtain ⟨e,rfl⟩ := ee
    obtain ⟨x,hx⟩ := A.nonempty (A.edge e)
    rw [← idx A i] at h
    have m : x ∈ rimSet (A.T t) := (bd _).subset (A.cells.boundary h hx)
    obtain ⟨j,hj⟩ := edge_at _ _ (C := A.C t) (A.tips t) m hx.2
    exact ⟨j,congrArg A.edge (show A.side t j = e from
      Subtype.ext (A.apart _ (A.trace t j) _ e.2 x hj hx.1 hx.2))⟩

lemma owner {x} (hx : x ∈ A.V) : A.cells.owner x = A.corner ⟨x,hx⟩ :=
  A.cells.who rfl

lemma ends (o : Fans.Occ (net A)) :
    Fans.start (net A) o ∈ A.V ∧ Fans.stop (net A) o ∈ A.V ∧
    Fans.start (net A) o ≠ Fans.stop (net A) o := by
  let p := Fans.seg (net A) o
  have a : Clean ((net A).face o.1) A.V p := A.cuts _ _
  exact ⟨a.1,a.2.1,fun e => p.ab.ne (((net A).face o.1).injective p
    (left_mem_Icc.mpr p.ab.le) (right_mem_Icc.mpr p.ab.le) e)⟩

lemma dim_zero {v} (h : v ∈ A.V) : A.dim (A.cells.owner v) = 0 := by
  rw [owner A h]; rfl

lemma incidences : Fans.Incidences (dim := A.dim) (net A) A.cells.R.below A.cells.owner where
  labels := label A
  ld o := dim_zero A (ends A o).1
  rd o := dim_zero A (ends A o).2.1
  ne o := by
    rw [owner A (ends A o).1,owner A (ends A o).2.1]
    exact fun e => (ends A o).2.2 (congrArg Subtype.val (Sum.inl.inj e))
  left o := by
    rw [owner A (ends A o).1]
    exact point_edge A (e := A.side _ o.2) (ends A o).1
      ⟨_,left_mem_Icc.mpr (Fans.seg (net A) o).ab.le,rfl⟩
  right o := by
    rw [owner A (ends A o).2.1]
    exact point_edge A (e := A.side _ o.2) (ends A o).2.1
      ⟨_,right_mem_Icc.mpr (Fans.seg (net A) o).ab.le,rfl⟩


lemma links : Links.Net A.cells.R.complex A.dim A.cells.R.below where
  dim_le := by rintro (v|e|i) <;> simp [Net.dim]
  smaller := A.cells.R.lower
  trans := A.cells.R.trans
  endpoint v h := by
    rcases v with x|e|i
    · contradiction
    · obtain ⟨a,_,_,m⟩ := vertices A e
      exact ⟨A.corner a,rfl,(m _).mpr (.inl rfl)⟩
    · exact absurd (show 2 = 1 from h) (by decide)
  chains _ := Iff.rfl

def isSide {V : Type} [Fintype V] [LinearOrder V]
    (K : Arche.Lessons.Simplicial.Chains.Complex V) (x y : V) :=
  ({x,y} : Finset V) ∈ K.faces

/-- All flags, with the two edges subdividing each original edge made
explicit as subsets of the realization. -/
def Triangles :=
  ∃ h : sp A.cells.R.complex ≃ₜ M,
    (∀ i x, x ∈ A.cell i ↔ (h.symm x).val ∈ A.cells.R.core i) ∧
    ∀ e : A.E, ∃ a b : A.V, a ≠ b ∧
      isSide A.cells.R.complex (A.corner a) (A.edge e) ∧
      isSide A.cells.R.complex (A.corner b) (A.edge e) ∧
      e.val = h '' A.cells.segment (A.corner a) (A.edge e) ∪
        h '' A.cells.segment (A.corner b) (A.edge e)

theorem triangles [CompactSpace M] : Triangles A := by
  obtain ⟨f,h⟩ := A.cells.realize
  refine ⟨f.symm,h,fun e => ?_⟩
  obtain ⟨a,b,n,v⟩ := vertices A e
  obtain ⟨u,w,eq⟩ := A.cells.halves f h (show A.cells.dim (A.corner a) = 0 from rfl)
    (show A.cells.dim (A.corner b) = 0 from rfl) v
  exact ⟨a,b,n,A.cells.side u,A.cells.side w,(A.eclose e).symm.trans eq⟩

theorem consequences (tri : Triangles A) : Fans.Strips M ∧ TwoWinds.Strips M := by
  obtain ⟨f,_⟩ := tri
  exact ⟨⟨A.Id,inferInstance,inferInstance,A.cells.R.complex,A.dim,A.cells.R.below,A.draw,net A,
      A.cells.owner,links A,⟨f⟩,incidences A,cover A⟩,
    ⟨A.Id,inferInstance,inferInstance,A.cells.R.complex,A.dim,A.cells.R.below,A.draw,net A,
      links A,⟨f⟩,label A⟩⟩

end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.Triangulate

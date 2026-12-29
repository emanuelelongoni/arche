import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.Atlas

/-! Step 2. Cut every curve at the finite marked set. Away from the marks a piece either belongs to the rim or lies entirely on one side of it. -/

noncomputable section
namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.Clip

open Set Metric Filter Topology
open scoped Classical Manifold ContDiff RealInnerProductSpace
open Function Arche.Lessons.Manifolds Arche.Lessons.Manifolds.ChartFields
open Curves RoundCharts Assembly Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1
set_option linter.unusedSectionVars false
set_option maxHeartbeats 950000


variable {M : Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold (𝓡 2) ∞ M] [IsManifold (𝓡 2) 1 M] [T2Space M]

variable (G : Sketch M) (D : Round M)

abbrev Parts := Σ p : G.C, Subarcs.Piece p.val G.P
def piece (i : Parts G) := Subarcs.arc i.1.val i.2
def localArcs := {p ∈ range (piece G) | p.trace ⊆ D.disc}

lemma finite : (localArcs G D).Finite := by
  have := G.fc.to_subtype
  have : ∀ p : G.C, Finite (Subarcs.Piece p.val G.P) :=
    fun p => Subarcs.pieces _ (G.fp.inter_of_right _)
  exact (finite_range _).subset (fun _ h => h.1)

lemma original {p} (hp : p ∈ localArcs G D) : ∃ q ∈ G.C, p.trace ⊆ q.trace := by
  obtain ⟨i,rfl⟩ := hp.1
  exact ⟨_,i.1.2,Subarcs.trace _ _⟩

lemma common {p q} (hp : p ∈ localArcs G D) (hq : q ∈ localArcs G D)
    {x} (a : x ∈ p.trace) (b : x ∈ q.trace) (n : x ∉ G.P) : p = q := by
  obtain ⟨⟨u,i⟩,rfl⟩ := hp.1
  obtain ⟨⟨v,j⟩,rfl⟩ := hq.1
  have e : u = v := Subtype.ext (Classical.byContradiction fun ne =>
    n (G.common _ u.2 _ v.2 ne ⟨Subarcs.trace _ _ a,Subarcs.trace _ _ b⟩))
  subst v
  have h : x ∈ (Subarcs.arc u.val i).core :=
    (Subarcs.arc _ _).core_eq.symm.subset ⟨a,fun e => n (Subarcs.tips _ _ e)⟩
  have eq : i = j := Subarcs.exclusive _ h b
  rw [eq]

variable (rim : ∀ b, RimArcs.arc D b ∈ G.C)
include rim

lemma rim_in : D.rim ⊆ G.lines := by
  rw [RimArcs.cover]
  exact union_subset (G.included (rim _)) (G.included (rim _))

lemma stay (p : Curve M) (hp : p ∈ G.C) (i : Subarcs.Piece p G.P)
    {x} (hx : x ∈ (Subarcs.arc p i).core) (d : x ∈ D.disc) :
    (Subarcs.arc p i).trace ⊆ D.disc := by
  by_cases e : ∃ b, p = RimArcs.arc D b
  · obtain ⟨b,rfl⟩ := e
    exact (Subarcs.trace _ _).trans ((RimArcs.on_rim D b).trans D.rim_sub)
  let q := Subarcs.arc p i
  have off (y) (hy : y ∈ q.core) : y ∉ D.rim := by
    rw [RimArcs.cover]
    have a (b) (h : y ∈ (RimArcs.arc D b).trace) :=
      Subarcs.avoids p i hy (G.common p hp _ (rim b) (fun u => e ⟨b,u⟩)
        ⟨Subarcs.trace p i (q.subset hy),h⟩)
    exact fun m => m.elim (a true) (a false)
  have bySide (y) (h : y ∈ q.core) (m : y ∈ D.disc) : y ∈ D.core :=
    (D.split m).resolve_right (off y h)
  have conn : IsPreconnected q.core := isPreconnected_Ioo.image q.f
    (q.continuous.mono Ioo_subset_Icc_self)
  have incl : q.core ⊆ D.core := conn.subset_left_of_subset_union D.op D.closed.isOpen_compl
    (Set.disjoint_left.mpr fun _ h n => n (D.core_sub h))
    (fun y hy => or_iff_not_imp_right.mpr fun nn => bySide y hy (not_not.mp nn))
    ⟨x,hx,bySide x hx d⟩
  rw [← Curve.closed]
  exact closure_minimal (incl.trans D.core_sub) D.closed

theorem cover {x} (l : x ∈ G.lines) (d : x ∈ D.disc) (n : x ∉ G.P) :
    ∃ p ∈ localArcs G D, x ∈ p.trace := by
  obtain ⟨p,hp,a⟩ := mem_iUnion₂.mp (l.resolve_left n)
  obtain ⟨i,b⟩ := Subarcs.cover p (G.ends _ hp) (G.fp.inter_of_right _) a
  have h : x ∈ (Subarcs.arc p i).core :=
    (Subarcs.arc _ _).core_eq.symm.subset ⟨b,fun e => n (Subarcs.tips _ _ e)⟩
  exact ⟨Subarcs.arc p i,⟨⟨⟨⟨p,hp⟩,i⟩,rfl⟩,stay G D rim _ hp i h d⟩,b⟩

end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.Clip

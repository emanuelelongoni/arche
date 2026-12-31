import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.AxisCuts
import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.Clip
import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.RotateChart

/-! The exceptional coordinates in a chart include every marked point, endpoint and vertical tangent. Their inverse image on the drawing is finite. -/

noncomputable section
namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.Projection

open Set Metric Filter Topology
open scoped Classical Manifold ContDiff RealInnerProductSpace
open Function Arche.Lessons.Manifolds Arche.Lessons.Manifolds.ChartFields
open Curves RoundCharts Assembly AxisCuts Windows RotateChart Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1
set_option linter.unusedSectionVars false
set_option maxHeartbeats 950000


variable {M : Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold (𝓡 2) ∞ M] [IsManifold (𝓡 2) 1 M] [T2Space M]

structure Project (G : Sketch M) (D : Round M) where
  C : Set (Curve M)
  fin : C.Finite
  sub : ∀ p ∈ C, p.trace ⊆ D.disc
  original : ∀ p ∈ C, ∃ q ∈ G.C, p.trace ⊆ q.trace
  common : ∀ p ∈ C, ∀ q ∈ C, ∀ x ∈ p.trace, x ∈ q.trace → x ∉ G.P → p = q
  cover : ∀ x ∈ G.lines, x ∈ D.disc → x ∉ G.P → ∃ p ∈ C, x ∈ p.trace
  crit : ∀ p ∈ C, {t ∈ J | deriv (xcoord D p) t = 0}.Finite
  rim : D.rim ⊆ G.lines

lemma select (G : Sketch M) (D : Round M) (h : ∀ b, RimArcs.arc D b ∈ G.C) :
    ∃ E : Round M, E.disc = D.disc ∧ E.core = D.core ∧ Nonempty (Project G E) := by
  obtain ⟨E,s,u,t,c⟩ := RotateChart.choose D (Clip.finite G D) (fun _ m => m.2)
  exact ⟨E,s,u,⟨⟨_,Clip.finite G D,fun _ m => (show _ ⊆ D.disc from m.2).trans s.symm.subset,
    fun _ m => Clip.original G D m,fun _ a _ b _ => Clip.common G D a b,
    fun _ l d => Clip.cover G D h l (s.subset d),c,t.subset.trans (Clip.rim_in G D h)⟩⟩⟩

namespace Project
variable {G : Sketch M} {D : Round M} (P : Project G D)

def axis (i : P.C) : Axis where
  x := xcoord D i.val
  smooth t ht := Complex.reCLM.contDiff.contDiffAt.comp t
    (RotateChart.diff D i.val (i.val.smooth_unit ht).self_of_nhds (atJ D (P.sub _ i.2) ht).1).1
  crit := P.crit _ i.2

def X := insert (-D.r) (insert D.r
  ((fun x => (D.c x).re) '' (G.P ∩ D.disc) ∪ ⋃ i : P.C, (P.axis i).x '' (P.axis i).exceptional))

lemma fx : P.X.Finite := by
  have := P.fin.to_subtype
  exact (((G.fp.inter_of_left _).image _).union
    (Set.finite_iUnion fun i => (P.axis i).finite.image _)).insert _ |>.insert _
lemma neg : -D.r ∈ P.X := .inl rfl
lemma pos : D.r ∈ P.X := .inr (.inl rfl)
lemma marked {x} (h : x ∈ G.P) (d : x ∈ D.disc) : (D.c x).re ∈ P.X :=
  .inr (.inr (.inl ⟨x,⟨h,d⟩,rfl⟩))
lemma special (i : P.C) : (P.axis i).x '' (P.axis i).exceptional ⊆ P.X :=
  fun _ h => .inr (.inr (.inr (mem_iUnion.mpr ⟨i,h⟩)))

def vertices := {x ∈ G.lines ∩ D.disc | (D.c x).re ∈ P.X}

lemma fv : P.vertices.Finite := by
  have := P.fin.to_subtype
  apply (G.fp.union (Set.finite_iUnion fun i : P.C =>
    ((P.axis i).finite_ticks P.fx).image i.val.unit)).subset
  rintro x ⟨⟨l,d⟩,m⟩
  by_cases a : x ∈ G.P
  · exact .inl a
  obtain ⟨p,hp,b⟩ := P.cover x l d a
  obtain ⟨t,ht,rfl⟩ := p.unit_image.symm.subset b
  exact .inr (mem_iUnion.mpr ⟨⟨p,hp⟩,t,⟨ht,m⟩,rfl⟩)

abbrev Parts := Σ i : P.C, (P.axis i).Part P.X

lemma parts : Finite P.Parts := by
  have := P.fin.to_subtype
  have : ∀ i : P.C, Finite ((P.axis i).Part P.X) := fun i => (P.axis i).parts P.fx
  infer_instance

abbrev Graph (w : Window P.X) := {u : P.Parts //
  (P.axis u.1).x '' Icc u.2.a u.2.b = Icc w.a w.b ∧
  (P.axis u.1).x '' Ioo u.2.a u.2.b = Ioo w.a w.b}

instance (w : Window P.X) : Finite (P.Graph w) := by
  have := P.parts
  infer_instance


variable {w : Window P.X}
def param (g : P.Graph w) := (P.axis g.val.1).inv g.val.2
def point (g : P.Graph w) := g.val.1.val.unit ∘ P.param g
def height (g : P.Graph w) := Complex.im ∘ D.c ∘ P.point g

lemma within (g : P.Graph w) {x} (hx : x ∈ Icc w.a w.b) : P.param g x ∈ J :=
  (P.axis g.val.1).domain g.val.2 (((P.axis g.val.1).value g.val.2 g.2.1).1 hx)

lemma in_disc (g : P.Graph w) {x} (hx : x ∈ Icc w.a w.b) : P.point g x ∈ D.disc :=
  atJ D (P.sub _ g.val.1.2) (P.within g hx)

lemma coords (g : P.Graph w) {x} (hx : x ∈ Icc w.a w.b) :
    D.c (P.point g x) = (⟨x,P.height g x⟩ : ℂ) :=
  Complex.ext (((P.axis g.val.1).value g.val.2 g.2.1).2 hx) rfl

lemma bounds (g : P.Graph w) {x} (hx : x ∈ Icc w.a w.b) :
    ‖(⟨x,P.height g x⟩ : ℂ)‖ ≤ D.r := by
  rw [← P.coords g hx]
  exact (P.in_disc g hx).2

lemma follows (g : P.Graph w) :
    ∃ q ∈ G.C, ∀ x ∈ Icc w.a w.b, D.c.symm ⟨x,P.height g x⟩ ∈ q.trace := by
  obtain ⟨q,hq,s⟩ := P.original _ g.val.1.2
  refine ⟨q,hq,fun x hx => ?_⟩
  rw [← P.coords g hx,left_inv _ (P.in_disc g hx).1]
  exact s (g.val.1.val.unit_image.subset (mem_image_of_mem _ (P.within g hx)))

lemma cont (g : P.Graph w) : ContinuousOn (P.height g) (Icc w.a w.b) := by
  have c := (P.axis g.val.1).cinv (P.special _) g.val.2 g.2.1
  have b : ContinuousOn (P.point g) (Icc w.a w.b) :=
    g.val.1.val.unit_cont.comp c (fun _ hx => P.within g hx)
  exact Complex.continuous_im.comp_continuousOn
    (D.c.contMDiffOn.continuousOn.comp b (fun _ hx => (P.in_disc g hx).1))

lemma smooth (g : P.Graph w) (x) (hx : x ∈ Ioo w.a w.b) : ContDiffAt ℝ ∞ (P.height g) x := by
  have m := Ioo_subset_Icc_self hx
  have c : ContDiffAt ℝ ∞ (P.param g) x :=
    (P.axis g.val.1).smooth_inv (P.special _) g.val.2 g.2.1 g.2.2 hx
  have dz := (RotateChart.diff D g.val.1.val (g.val.1.val.smooth_unit (P.within g m)).self_of_nhds
    (P.in_disc g m).1).1
  exact Complex.imCLM.contDiff.contDiffAt.comp x (dz.comp x c)


lemma hit {z : ℂ} (hz : z ∈ closedBall (0:ℂ) D.r) (l : D.c.symm z ∈ G.lines)
    (hx : z.re ∈ Ioo w.a w.b) : ∃ g : P.Graph w, P.height g z.re = z.im := by
  have n : D.c.symm z ∉ G.P := by
    intro m
    have e := P.marked m (D.of_z hz)
    rw [right_inv _ (D.sub hz)] at e
    exact w.clear _ hx e
  obtain ⟨p,hp,b⟩ := P.cover _ l (D.of_z hz) n
  obtain ⟨t,ht,eq⟩ := p.unit_image.symm.subset b
  let i : P.C := ⟨p,hp⟩
  let A := P.axis i
  have e : D.c (p.unit t) = z := by rw [eq,right_inv _ (D.sub hz)]
  have et : A.x t = z.re := congrArg Complex.re e
  obtain ⟨u,hu⟩ := A.find (P.special i) P.fx ht
  obtain ⟨v,a,b'⟩ := A.map (P.special i) u
  have eqw := Window.equal w v hx (a.subset ⟨t,hu,et⟩)
  subst v
  refine ⟨⟨⟨i,u⟩,a,b'⟩,?_⟩
  change (D.c (p.unit (A.inv u z.re))).im = z.im
  rw [← et,A.left (P.special i) u hu,e]

lemma exclusive (g k : P.Graph w) {x} (hx : x ∈ Ioo w.a w.b) (eq : P.height g x = P.height k x) :
    g = k := by
  have a := Ioo_subset_Icc_self hx
  have b := P.in_disc g a
  have d := P.in_disc k a
  have e : P.point g x = P.point k x := D.c.injOn b.1 d.1 (by rw [P.coords g a,P.coords k a,eq])
  have n : P.point g x ∉ G.P := by
    intro m
    have h := P.marked m b
    rw [P.coords g a] at h
    exact w.clear _ hx h
  have tr (p : P.Graph w) : P.point p x ∈ p.val.1.val.trace :=
    p.val.1.val.unit_image.subset (mem_image_of_mem _ (P.within p a))
  have same : g.val.1 = k.val.1 := Subtype.ext (P.common _ g.val.1.2 _ k.val.1.2 _
    (tr g) (e.symm ▸ tr k) n)
  have sg := P.within g a
  have sk := P.within k a
  have ug := (P.axis g.val.1).inner (P.special _) g.val.2 g.2.2 hx
  have uk := ((P.axis k.val.1).value k.val.2 k.2.1).1 a
  obtain ⟨⟨i,u⟩,gu⟩ := g
  obtain ⟨⟨j,v⟩,kv⟩ := k
  change i = j at same
  subst j
  have h : (P.axis i).inv u x = (P.axis i).inv v x := i.val.unit_inj sg sk e
  have l : (P.axis i).inv u x ∈ Icc v.a v.b := h.symm ▸ uk
  exact Subtype.ext (congrArg (fun r => Sigma.mk i r) (Window.equal u v ug l))

end Project

end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.Projection

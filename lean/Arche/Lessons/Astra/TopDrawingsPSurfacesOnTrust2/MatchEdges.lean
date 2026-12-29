import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.ChartMetric
import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.StripDirection
import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.StripBoundary

/-! One occurrence of an edge in each of two charts. Equality of the underlying sets gives both changes of parameter, with no chosen orientations. -/

noncomputable section
namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.MatchEdges

open Set Metric Filter Topology
open scoped ContDiff ComplexConjugate Classical
open Arche.Lessons.VectorFields.Rotation Arche.Lessons.VectorFields.RotationSum
open Winds Shared ChartMetric StripBoundary
open scoped Manifold RealInnerProductSpace
open Arche.Lessons.Manifolds.ChartFields
open Function
set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000


variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 2) 1 S]


structure Sheet (S : Type) [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] where
  s : Band
  c : SurfaceChart S
  target : s.region ⊆ c.target

namespace Sheet

variable (T U : Sheet S)

def interior := T.c.symm '' T.s.inside
def closed := T.c.symm '' T.s.region
def trace (p : T.s.Segment) := T.c.symm ∘ p.line
def edge (p : T.s.Segment) := T.trace p '' p.dom

lemma at_edge {p : T.s.Segment} {t : ℝ} (ht : t ∈ p.dom) : p.line t ∈ T.c.target :=
  T.target (p.on_rim ht).1

lemma injective (p : T.s.Segment) : InjOn (T.trace p) p.dom := by
  intro t ht u hu e
  have a := congrArg T.c e
  simp only [trace,comp_apply,right_inv T.c (T.at_edge ht),right_inv T.c (T.at_edge hu)] at a
  exact (p.read t).symm.trans ((congrArg (Band.param p.side) a).trans (p.read u))

lemma edge_source (p : T.s.Segment) : T.edge p ⊆ T.c.source := by
  rintro _ ⟨_,ht,rfl⟩
  exact mem_source T.c (T.at_edge ht)

variable {T U}

def reparam (p : T.s.Segment) (q : U.s.Segment) :=
  Band.param q.side ∘ U.c ∘ T.trace p

variable {p : T.s.Segment} {q : U.s.Segment}

lemma common (same : T.edge p = U.edge q) {t : ℝ} (ht : t ∈ p.dom) :
    p.line t ∈ overlap T.c U.c := by
  refine ⟨T.at_edge ht,U.edge_source q ?_⟩
  rw [← same]
  exact ⟨t,ht,rfl⟩

lemma identify (same : T.edge p = U.edge q) {t : ℝ} (ht : t ∈ p.dom) :
    reparam (T := T) (U := U) p q t ∈ q.dom ∧
    T.trace p t = U.trace q (reparam (T := T) (U := U) p q t) := by
  have b : T.trace p t ∈ U.edge q := same ▸ (show T.trace p t ∈ T.edge p from ⟨t,ht,rfl⟩)
  obtain ⟨u,hu,eq⟩ := b
  have a : reparam (T := T) (U := U) p q t = u := by
    change Band.param q.side (U.c (T.trace p t)) = u
    rw [← eq,trace,Function.comp_apply,right_inv U.c (U.at_edge hu),q.read]
  rw [a]
  exact ⟨hu,eq.symm⟩

lemma inverse (same : T.edge p = U.edge q) {t : ℝ} (ht : t ∈ p.dom) :
    reparam (T := U) (U := T) q p (reparam (T := T) (U := U) p q t) = t := by
  obtain ⟨hu,a⟩ := identify same ht
  obtain ⟨hv,b⟩ := identify same.symm hu
  exact T.injective p hv ht (a.trans b).symm

lemma bij (same : T.edge p = U.edge q) :
    BijOn (reparam (T := T) (U := U) p q) p.dom q.dom := by
  refine ⟨fun _ ht => (identify same ht).1,?_,?_⟩
  · intro t ht u hu e
    rw [← inverse same ht,← inverse same hu,e]
  · intro u hu
    exact ⟨_,(identify same.symm hu).1,inverse same.symm hu⟩

lemma continuous (same : T.edge p = U.edge q) :
    ContinuousOn (reparam (T := T) (U := U) p q) p.dom := by
  have h : ContinuousOn (U.c ∘ T.c.symm) (overlap T.c U.c) :=
    fun z hz => (transition _ _ hz).continuousAt.continuousWithinAt
  exact (Band.linear q.side).continuous.comp_continuousOn
    (h.comp p.cont fun _ ht => common same ht)

lemma change (same : T.edge p = U.edge q) {t : ℝ} (ht : t ∈ p.dom) :
    U.c (T.c.symm (p.line t)) = q.line (reparam (T := T) (U := U) p q t) := by
  obtain ⟨hu,a⟩ := identify same ht
  exact (congrArg U.c a).trans (right_inv U.c (U.at_edge hu))

lemma apart (same : T.edge p = U.edge q) (dis : Disjoint T.interior U.interior)
    {t : ℝ} (ht : t ∈ p.dom) :
    ∀ᶠ z in 𝓝 (p.line t), z ∈ T.s.inside → U.c (T.c.symm z) ∉ U.s.inside := by
  filter_upwards [(overlap_open _ _).mem_nhds (common same ht)] with z hz hT hU
  exact Set.disjoint_left.mp dis ⟨z,hT,rfl⟩ ⟨_,hU,left_inv U.c hz.2⟩

open scoped Matrix
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Reads (T : Sheet S) (F : S → E)
    (X Y : (x : S) → TangentSpace (𝓡 2) x) (A : Data T.s) : Prop where
  shape : A.G = metric ∘ derivIn T.c F
  first : A.v.v = loc T.c X
  second : A.w.v = loc T.c Y

theorem pair {F : S → E} {X Y : (x : S) → TangentSpace (𝓡 2) x}
    {B : Data T.s} {C : Data U.s}
    (hB : Reads T F X Y B) (hC : Reads U F X Y C)
    (same : T.edge p = U.edge q) (dis : Disjoint T.interior U.interior) :
    Paired (B.arc p) (C.arc q) := by
  let φ := reparam (T := T) (U := U) p q
  let ψ := reparam (T := U) (U := T) q p
  let A (t : ℝ) := mat (derivIn T.c U.c (p.line t))
  have cm : MapsTo p.line p.dom (overlap T.c U.c) := fun _ h => common same h
  have ca : ContinuousOn (fun t => (A t).det) p.dom :=
    (continuous_id.matrix_det (n := Fin 2) (R := ℝ)).comp_continuousOn
      (matrix_cont.comp_continuousOn ((transition_cont _ _).comp p.cont cm))
  have unit : ∀ t ∈ p.dom, (A t).det ≠ 0 := by
    intro t ht
    unfold A
    rw [det_eq]
    exact transition_ne _ _ (cm ht)
  have orient := StripDirection.direction p q (f := U.c ∘ T.c.symm) (φ := φ)
    (continuous same) (bij same) (fun _ ht => change same ht)
    (fun _ ht => ⟨_,transition _ _ (cm ht),matrix_action _⟩) ca unit
    (fun _ ht => apart same dis ht)
  have inv : ∀ t ∈ p.dom, ψ (φ t) = t := fun _ ht => inverse same ht
  have map : MapsTo ψ q.dom p.dom := (bij same.symm).mapsTo
  refine ⟨ψ,A ∘ ψ,continuous same.symm,map,?_,?_⟩
  · intro t ht
    have hz := cm (map ht)
    have idn : U.c (T.c.symm (p.line (ψ t))) = q.line t :=
      (congrArg U.c (identify same.symm ht).2.symm).trans (right_inv U.c (U.at_edge ht))
    change B.G (p.line (ψ t)) = (A (ψ t))ᵀ * C.G (q.line t) * A (ψ t) ∧
      C.v.v (q.line t) = act (A (ψ t)) (B.v.v (p.line (ψ t))) ∧
      C.w.v (q.line t) = act (A (ψ t)) (B.w.v (p.line (ψ t)))
    rw [← idn,hB.shape,hC.shape,hB.first,hC.first,hB.second,hC.second]
    refine ⟨relation _ _ F hz,?_,?_⟩
    · exact (vector _ _ X hz).trans (matrix_action _ _)
    · exact (vector _ _ Y hz).trans (matrix_action _ _)
  · have a := inv p.a (left_mem_Icc.mpr p.ab.le)
    have b := inv p.b (right_mem_Icc.mpr p.ab.le)
    rcases orient with ⟨pos,l,r⟩ | ⟨neg,l,r⟩
    · rw [l] at a
      rw [r] at b
      exact .inl ⟨fun _ ht => pos _ (map ht),b,a⟩
    · rw [l] at a
      rw [r] at b
      exact .inr ⟨fun _ ht => neg _ (map ht),a,b⟩

end Sheet

end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.MatchEdges

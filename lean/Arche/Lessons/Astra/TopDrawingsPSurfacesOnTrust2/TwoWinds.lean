import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.IndexTransfer
import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.PullNet
import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1.Wind
import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1.Nudge

/-! The comparison theorem for two continuous tangent fields on a closed smooth surface. -/

noncomputable section
namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.TwoWinds

open Set Metric Filter Topology
open scoped ContDiff ComplexConjugate Classical
open Arche.Lessons.VectorFields.Rotation Arche.Lessons.VectorFields.RotationSum
open StripFields Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1
open scoped Manifold RealInnerProductSpace
open Arche.Lessons.Manifolds.ChartFields
open Function
set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000


open MeasureTheory
open Arche.Lessons.Singular.Space (sp)
variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 2) 1 S]

variable [T2Space S] [CompactSpace S] [SecondCountableTopology S]

/-- The input from top.drawings.strips, applied with no prescribed arcs.
A face is a chart with a strip, including its boundary divisions at net
corners. The labels of the pieces are just the incident one-cells in the
order complex. We use only the incidence and homeomorphism of part (b).
In particular no pairing or sign rule is supplied. -/
def Strips (S : Type) [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] :=
  ∃ (V : Type) (_ : Fintype V) (_ : LinearOrder V) (K : Arche.Lessons.Simplicial.Chains.Complex V)
    (dim : V → ℕ) (inc : V → V → Prop) (D : Nudge.Drawing (𝓡 2) S)
    (A : PullNet.Net S {i // dim i = 2} V D.lines),
    Links.Net K dim inc ∧ Nonempty (sp K ≃ₜ S) ∧
    ∀ i e, e ∈ range (A.label i) ↔ dim e = 1 ∧ inc e i.val

/-- Move a finite set of points off a finite drawing. Nudge.position is
the simultaneous transversality statement applied to the zero-dimensional
pieces of the second drawing and all pieces of the first. -/
theorem move (D : Nudge.Drawing (𝓡 2) S) (Z : Finset S) :
    ∃ d : PullNet.Push S, ∀ x ∈ Z, d x ∉ D.lines := by
  let points : Nudge.Drawing (𝓡 2) S :=
    ⟨Z,∅,Z.finite_toSet,finite_empty,fun _ h => False.elim h⟩
  obtain ⟨n,h,r,hf⟩ := Nudge.family (M := S) (𝓡 2)
  have ae := Nudge.position hf.smooth hf.pos hf.full (by simp) D points
  have pos : volume (Metric.ball (0 : Fields.Params n) r) ≠ 0 :=
    (Metric.isOpen_ball.measure_pos volume ⟨0,Metric.mem_ball_self hf.pos⟩).ne'
  obtain ⟨s,hs,good⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae pos (ae_restrict_of_ae ae)
  obtain ⟨d,hd⟩ := hf.diffeos s
  exact ⟨d,fun x hx => by rw [hd]; exact (good hs).1 _ hx⟩

lemma faces {V : Type} [Fintype V] [LinearOrder V]
    {K : Arche.Lessons.Simplicial.Chains.Complex V}
    {dim : V → ℕ} {inc : V → V → Prop} {D : Nudge.Drawing (𝓡 2) S}
    (A : PullNet.Net S {i // dim i = 2} V D.lines)
    (N : Links.Net K dim inc) (f : sp K ≃ₜ S)
    (labels : ∀ i e, e ∈ range (A.label i) ↔ dim e = 1 ∧ inc e i.val)
    (i) (x) : {j | A.label i x ∈ range (A.label j)}.ncard = 2 := by
  have pl : LinksLocal.Plane (sp K) := by
    intro z
    obtain ⟨U,op,hz,⟨u⟩⟩ := Smooth.plane S (f z)
    exact ⟨f.symm '' U,f.symm.isOpenMap U op,⟨_,hz,f.symm_apply_apply z⟩,
      ⟨(f.symm.image U).symm.trans u⟩⟩
  let e := A.label i x
  have he : dim e = 1 := ((labels i e).mp ⟨x,rfl⟩).1
  have eq : Subtype.val '' {j | A.label i x ∈ range (A.label j)} =
      {j | dim j = 2 ∧ inc e j} := by
    ext j
    constructor
    · rintro ⟨k,hk,rfl⟩
      exact ⟨k.property,((labels k _).mp hk).2⟩
    · rintro ⟨hj,h⟩
      exact ⟨⟨j,hj⟩,(labels _ e).mpr ⟨he,h⟩,rfl⟩
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective,eq]
  exact Links.step6 pl N e he

/-- Wind.value uses the distinguished chart at a point. Transfer proves
that the numbers fed to the strip formula are those same integers. -/
def index (X : Fields.Field (𝓡 2) S) (c : Wind.ContinuousField X) (h : (Wind.zeros X).Finite) :
    Indexed S where
  X := X
  Z := h.toFinset
  N := Wind.value X
  zero := fun _ => h.mem_toFinset
  cv := IndexTransfer.continuous X c
  ind := fun b p hp => IndexTransfer.transfer X c (chart (𝓡 2) p) b (mem_chart p) hp
    (Wind.isolated h p) (Wind.value_spec c h p)

/-- top.drawings.two-winds.proof. This supplies exactly the hypothesis
used in Wind, Poincare and Landscape. -/
theorem certificate (strips : Strips S) : Wind.TwoWinds S := by
  intro X Y cX cY fX fY
  obtain ⟨V,ft,ord,K,dim,inc,D,A,N,⟨f⟩,labels⟩ := strips
  let B := index X cX fX
  let C := index Y cY fY
  obtain ⟨d,h⟩ := move D (B.Z ∪ C.Z)
  rw [Wind.total,Wind.total,dite_eq_left fX,dite_eq_left fY]
  exact PullNet.sum A B C d h (faces (D := D) A N f labels)

end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.TwoWinds

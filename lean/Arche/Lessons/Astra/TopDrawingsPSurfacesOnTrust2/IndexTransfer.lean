import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.StripFields
import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1.Change

/-! From the reference chart of a continuous field to every strip chart, using top.intersections.index. No differentiability of the fields is used. -/

noncomputable section
namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.IndexTransfer

open Set Metric Filter Topology
open scoped ContDiff ComplexConjugate Classical
open Arche.Lessons.VectorFields.Rotation Arche.Lessons.VectorFields.RotationSum
open ChartMetric StripFields Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1
open scoped Manifold RealInnerProductSpace
open Arche.Lessons.Manifolds.ChartFields
open Function
set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000


open LocalIndex (V transport)
open Arche.Lessons.VectorFields.ZeroIndex
variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 2) 1 S]


def plane (c : Chart (𝓡 2) S V) : SurfaceChart S :=
  c.trans LocalIndex.e.toContinuousLinearEquiv.toDiffeomorph.toPartialDiffeomorph

def model (c : SurfaceChart S) : Chart (𝓡 2) S V :=
  c.trans LocalIndex.e.symm.toContinuousLinearEquiv.toDiffeomorph.toPartialDiffeomorph

variable (X : Fields.Field (𝓡 2) S)

lemma convert_d {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (c : Chart (𝓡 2) S E)
    (L : E ≃L[ℝ] F) {p : S} (hp : p ∈ c.source) :
    loc (c.trans L.toDiffeomorph.toPartialDiffeomorph) X (L (c p)) = L (loc c X (c p)) := by
  let a := L.toDiffeomorph.toPartialDiffeomorph
  change loc (c.trans a) X (c.trans a p) = _
  rw [loc_apply _ X (show p ∈ (c.trans a).source from ⟨hp,mem_univ _⟩),
    loc_apply c X hp]
  refine (d_trans c a hp (mem_univ _) (X p)).trans ?_
  exact DFunLike.congr_fun (L.toContinuousLinearMap.fderiv (x := c p)) _

lemma continuous (h : ∀ c : Chart (𝓡 2) S V, ContinuousOn (loc c X) c.target)
    (c : SurfaceChart S) : ContinuousOn (loc c X) c.target := by
  have m : MapsTo LocalIndex.e.symm c.target (model c).target := by
    intro z hz
    refine ⟨mem_univ _,?_⟩
    change LocalIndex.e (LocalIndex.e.symm z) ∈ c.target
    rwa [LocalIndex.e.apply_symm_apply]
  refine (LocalIndex.e.continuous.comp_continuousOn
    ((h (model c)).comp LocalIndex.e.symm.continuous.continuousOn m)).congr ?_
  intro z hz
  have a : loc (model c) X (LocalIndex.e.symm (c (c.symm z))) =
      LocalIndex.e.symm (loc c X (c (c.symm z))) :=
    convert_d X c LocalIndex.e.symm.toContinuousLinearEquiv (mem_source _ hz)
  rw [right_inv _ hz] at a
  simp only [Function.comp_apply,a,LocalIndex.e.apply_symm_apply]

lemma transport_eq (c : Chart (𝓡 2) S V) {z : ℂ} (hz : z ∈ (plane c).target) :
    loc (plane c) X z = transport (loc c X) z := by
  have h : LocalIndex.e.symm z ∈ c.target := hz.2
  have a : loc (plane c) X (LocalIndex.e (c (c.symm (LocalIndex.e.symm z)))) =
      LocalIndex.e (loc c X (c (c.symm (LocalIndex.e.symm z)))) :=
    convert_d X c LocalIndex.e.toContinuousLinearEquiv (mem_source _ h)
  rw [right_inv c h,LocalIndex.e.apply_symm_apply] at a
  exact a

theorem transfer (h : ∀ c : Chart (𝓡 2) S V, ContinuousOn (loc c X) c.target)
    (c : Chart (𝓡 2) S V) (b : SurfaceChart S) {p : S} (hp : p ∈ c.source)
    (hb : p ∈ b.source) (nz : ∀ᶠ q in 𝓝[≠] p, X q ≠ 0) {n : ℤ}
    (hn : IsIndex (transport (loc c X)) (LocalIndex.e (c p)) n) :
    IsIndex (loc b X) (b p) n := by
  let a := plane c
  have ma : p ∈ a.source := ⟨hp,mem_univ _⟩
  have m : a p ∈ overlap a b :=
    ⟨mem_target a ma,show a.symm (a p) ∈ b.source by rwa [left_inv a ma]⟩
  have cv : ContinuousOn (transport (loc c X)) (overlap a b \ {a p}) :=
    ((continuous X h a).mono (sdiff_subset.trans inter_subset_left)).congr
      fun _ hz => (transport_eq X c hz.1.1).symm
  have eq : (b ∘ a.symm) (a p) = b p := by rw [comp_apply,left_inv a ma]
  rw [← eq]
  exact coordinates (overlap_open a b) m cv (Change.punctured c hp nz)
    (fun _ hz => transition _ _ hz) (transition_cont a b) (fun _ hz => transition_ne _ _ hz)
    (fun z hz => by rw [← transport_eq X c hz.1.1]; exact vector a b X hz.1) hn

end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.IndexTransfer

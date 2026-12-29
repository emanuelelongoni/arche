import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.Rims
import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.VerticalEdges

/-! Finite cover by round chart discs. Rescale before choosing the radii, then use a regular level of squared distance simultaneously on all arcs already present. -/

noncomputable section
namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.RoundCharts

open Set Metric Filter Topology
open scoped Classical Manifold ContDiff RealInnerProductSpace
open Function Arche.Lessons.Manifolds Arche.Lessons.Manifolds.ChartFields
open Curves ChartMetric Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1
set_option linter.unusedSectionVars false
set_option maxHeartbeats 950000


def scale {w : ℂ} (nw : w ≠ 0) : ℂ ≃L[ℝ] ℂ where
  toFun z := w * z
  invFun z := w⁻¹ * z
  left_inv := inv_mul_cancel_left₀ nw
  right_inv := mul_inv_cancel_left₀ nw
  map_add' _ _ := mul_add _ _ _
  map_smul' _ _ := mul_smul_comm _ _ _
  continuous_toFun := continuous_const.mul continuous_id
  continuous_invFun := continuous_const.mul continuous_id

variable {M : Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold (𝓡 2) ∞ M] [IsManifold (𝓡 2) 1 M] [T2Space M]

def change (c : SurfaceChart M) (L : ℂ ≃L[ℝ] ℂ) : SurfaceChart M :=
  c.trans L.toDiffeomorph.toPartialDiffeomorph

lemma source (c : SurfaceChart M) (L : ℂ ≃L[ℝ] ℂ) (x : M) :
    x ∈ (change c L).source ↔ x ∈ c.source := ⟨fun h => h.1,fun h => ⟨h,trivial⟩⟩

lemma target (c : SurfaceChart M) (L : ℂ ≃L[ℝ] ℂ) (z : ℂ) :
    z ∈ (change c L).target ↔ L.symm z ∈ c.target := ⟨fun h => h.2,fun h => ⟨trivial,h⟩⟩

structure Large (M : Type) [TopologicalSpace M] [ChartedSpace Plane M] where
  c : SurfaceChart M
  covers : closedBall (0:ℂ) 2 ⊆ c.target

namespace Large
variable (A : Large M)

def small := {x ∈ A.c.source | ‖A.c x‖ < 1}
lemma op : IsOpen A.small :=
  A.c.toOpenPartialHomeomorph.isOpen_inter_preimage
    (isOpen_lt continuous_norm (continuous_const (y := (1:ℝ))))

lemma around (x : M) : ∃ a : Large M, x ∈ a.small := by
  let L : Plane ≃ₗᵢ[ℝ] ℂ :=
    ((stdOrthonormalBasis ℝ ℂ).reindex (finCongr Complex.finrank_real_complex)).repr.symm
  let c : SurfaceChart M :=
    (LocalForm.centred (𝓡 2) x).trans L.toContinuousLinearEquiv.toDiffeomorph.toPartialDiffeomorph
  have hx : x ∈ c.source := ⟨LocalForm.mem_centred _,trivial⟩
  have zero : c x = 0 := by
    change L (LocalForm.centred (𝓡 2) x x) = _
    rw [LocalForm.centred_apply,map_zero]
  have m := mem_target c hx
  rw [zero] at m
  obtain ⟨r,hr,incl⟩ := Metric.isOpen_iff.mp c.open_target 0 m
  let h : (↑(r/3) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  let f := (scale h).symm
  have big : closedBall (0:ℂ) 2 ⊆ (change c f).target := by
    intro z hz
    apply (target c f z).mpr
    apply incl
    rw [mem_ball_zero_iff]
    change ‖(↑(r/3) : ℂ) * z‖ < r
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    nlinarith [mem_closedBall_zero_iff.mp hz]
  refine ⟨⟨_,big⟩, (source c f x).mpr hx,?_⟩
  change ‖f (c x)‖ < 1
  simp [zero]

theorem finite [CompactSpace M] :
    ∃ B : Set (Large M), B.Finite ∧ ∀ x : M, ∃ a ∈ B, x ∈ a.small := by
  have cov : (univ : Set M) ⊆ ⋃ a : Large M, a.small := fun x _ => mem_iUnion.mpr (around x)
  obtain ⟨B,h⟩ := isCompact_univ.elim_finite_subcover _ op cov
  exact ⟨B,B.finite_toSet,fun x => by obtain ⟨i,m,e⟩ := mem_iUnion₂.mp (h (mem_univ x)); exact ⟨i,m,e⟩⟩
end Large

structure Round (M : Type) [TopologicalSpace M] [ChartedSpace Plane M] where
  c : SurfaceChart M
  r : ℝ
  pos : 0 < r
  sub : closedBall (0:ℂ) r ⊆ c.target

namespace Round
variable (D : Round M)

def disc := {x ∈ D.c.source | ‖D.c x‖ ≤ D.r}
def core := {x ∈ D.c.source | ‖D.c x‖ < D.r}
def rim := {x ∈ D.c.source | ‖D.c x‖ = D.r}

lemma core_sub : D.core ⊆ D.disc := fun _ h => ⟨h.1,h.2.le⟩
lemma rim_sub : D.rim ⊆ D.disc := fun _ h => ⟨h.1,h.2.le⟩

lemma split {x} (hx : x ∈ D.disc) : x ∈ D.core ∨ x ∈ D.rim :=
  hx.2.lt_or_eq.imp (fun h => ⟨hx.1,h⟩) (fun h => ⟨hx.1,h⟩)

lemma of_z {z} (h : z ∈ closedBall (0:ℂ) D.r) : D.c.symm z ∈ D.disc :=
  ⟨mem_source _ (D.sub h),by rw [right_inv _ (D.sub h)]; exact mem_closedBall_zero_iff.mp h⟩
lemma image : D.disc = D.c.symm '' closedBall (0:ℂ) D.r := by
  ext x
  exact ⟨fun h => ⟨_,mem_closedBall_zero_iff.mpr h.2,left_inv _ h.1⟩,
    by rintro ⟨_,h,rfl⟩; exact D.of_z h⟩

lemma closed : IsClosed D.disc := by
  rw [D.image]
  exact ((isCompact_closedBall _ _).image_of_continuousOn
    (D.c.symm.contMDiffOn.continuousOn.mono D.sub)).isClosed

lemma op : IsOpen D.core := D.c.toOpenPartialHomeomorph.isOpen_inter_preimage
  (isOpen_lt continuous_norm (continuous_const (y := D.r)))

lemma boundary : frontier D.disc ⊆ D.rim := by
  intro x hx
  exact (D.split (D.closed.closure_subset hx.1)).resolve_left fun h =>
    hx.2 (interior_maximal D.core_sub D.op h)
end Round

theorem radius (A : Large M) {C : Set (Curve M)} (fin : C.Finite) :
    ∃ D : Round M, A.small ⊆ D.core ∧ ∀ p ∈ C, (D.rim ∩ p.trace).Finite := by
  have := fin.to_subtype
  have d (p : C) (t : ℝ) (ht : t ∈ J) (m : p.val.unit t ∈ A.c.source) :
      DifferentiableAt ℝ (A.c ∘ p.val.unit) t := by
    have r := (p.val.smooth_unit ht).self_of_nhds
    exact ((A.c.contMDiffOn.contMDiffAt (A.c.open_source.mem_nhds m)).comp t r.1).contDiffAt
      |>.differentiableAt (by simp)
  obtain ⟨r,hr,h⟩ := Rims.inChart A.c.toOpenPartialHomeomorph A.covers (fun p : C => p.val.unit)
    (fun p => p.val.unit_cont) d
  let D : Round M := ⟨A.c,r,zero_lt_one.trans hr.1,
    (closedBall_subset_closedBall hr.2.le).trans A.covers⟩
  refine ⟨D,fun _ e => ⟨e.1,e.2.trans hr.1⟩,fun p hp => ?_⟩
  rw [← p.unit_image]
  exact h ⟨p,hp⟩

end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.RoundCharts

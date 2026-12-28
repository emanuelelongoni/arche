import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.Shared
import Arche.Lessons.Manifolds.ChartFields

/-! The Gram matrix in a complex coordinate chart, from an immersion. The chart rule is the chain rule, applied to the inverse chart on the right. -/

noncomputable section
namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.ChartMetric

open Set Metric Filter Topology
open scoped ContDiff ComplexConjugate Classical
open Arche.Lessons.VectorFields.Rotation Arche.Lessons.VectorFields.RotationSum
open Winds Shared
open scoped Manifold RealInnerProductSpace
open Arche.Lessons.Manifolds.ChartFields
open Function
set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000


open Complex (basisOneI)
open scoped Matrix

abbrev SurfaceChart (S : Type) [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] :=
  Chart (𝓡 2) S ℂ

def mat (D : ℂ →L[ℝ] ℂ) : Winds.M :=
  LinearMap.toMatrix basisOneI basisOneI D.toLinearMap

lemma matrix_action (D : ℂ →L[ℝ] ℂ) (z : ℂ) : D z = act (mat D) z := by
  have e := LinearMap.toMatrix_mulVec_repr basisOneI basisOneI D.toLinearMap z
  apply Complex.ext
  · simpa [mat,act,Matrix.mulVec,dotProduct,Fin.sum_univ_two] using (congrFun e 0).symm
  · simpa [mat,act,Matrix.mulVec,dotProduct,Fin.sum_univ_two] using (congrFun e 1).symm

lemma det_eq (D : ℂ →L[ℝ] ℂ) : (mat D).det = D.det :=
  LinearMap.det_toMatrix basisOneI _

lemma matrix_cont : Continuous mat := by
  let h : (ℂ →L[ℝ] ℂ) →ₗ[ℝ] Winds.M :=
    (LinearMap.toMatrix basisOneI basisOneI).toLinearMap.comp (ContinuousLinearMap.coeLM ℝ)
  exact h.continuous_of_finiteDimensional

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def metric (L : ℂ →L[ℝ] E) : Winds.M := Matrix.gram ℝ (L ∘ basisOneI)

lemma metric_pos {L : ℂ →L[ℝ] E} (h : Injective L) : (metric L).PosDef :=
  Matrix.posDef_gram_of_linearIndependent
    (basisOneI.linearIndependent.map_injOn L.toLinearMap h.injOn)

lemma metric_cont : Continuous (metric (E := E)) := by
  apply continuous_matrix
  intro i j
  change Continuous fun L : ℂ →L[ℝ] E => ⟪L (basisOneI i), L (basisOneI j)⟫
  fun_prop

lemma metric_rule {L R : ℂ →L[ℝ] E} {D : ℂ →L[ℝ] ℂ} (e : ∀ v, L v = R (D v)) :
    metric L = (mat D)ᵀ * metric R * mat D := by
  have expand (i : Fin 2) :
      L (basisOneI i) = ∑ k, mat D k i • R (basisOneI k) := by
    simp only [← map_smul,← map_sum,e]
    congr 1
    simp only [mat,LinearMap.toMatrix_apply,ContinuousLinearMap.coe_coe]
    exact (basisOneI.sum_repr (D (basisOneI i))).symm
  ext i j
  simp only [metric,Matrix.gram_apply,Function.comp_apply,expand,inner_add_right,inner_add_left,
    real_inner_smul_left,real_inner_smul_right,Matrix.mul_apply,Matrix.transpose_apply,
    Fin.sum_univ_two]
  ring

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 2) 1 S]

/-- The derivative of F in c-coordinates. -/
def derivIn (c : SurfaceChart S) (F : S → E) (z : ℂ) : ℂ →L[ℝ] E :=
  (mfderiv (𝓡 2) 𝓘(ℝ,E) F (c.symm z)).comp (e c z)

variable (c b : SurfaceChart S)

lemma chart_deriv {F : S → E} {z : ℂ} (hz : z ∈ c.target)
    (sm : ContMDiffAt (𝓡 2) 𝓘(ℝ,E) ∞ F (c.symm z)) :
    HasFDerivAt (F ∘ c.symm) (derivIn c F z) z := by
  have t := mfderiv_comp z (sm.mdifferentiableAt (by simp))
    (c.symm.mdifferentiableAt (by simp) hz)
  rw [mfderiv_eq_fderiv] at t
  change HasFDerivAt _ ((mfderiv (𝓡 2) 𝓘(ℝ,E) F (c.symm z)).comp
    (mfderiv 𝓘(ℝ,ℂ) (𝓡 2) c.symm z)) _
  rw [← t]
  exact ((contMDiffAt_iff_contDiffAt.mp (sm.comp z
    (c.symm.contMDiffOn.contMDiffAt (c.open_target.mem_nhds hz)))).differentiableAt (by simp)).hasFDerivAt

lemma deriv_cont {F : S → E} {U : Set ℂ} (op : IsOpen U) (t : U ⊆ c.target)
    (sm : ∀ z ∈ U, ContMDiffAt (𝓡 2) 𝓘(ℝ,E) ∞ F (c.symm z)) :
    ContinuousOn (derivIn c F) U := by
  have h : ContDiffOn ℝ ∞ (F ∘ c.symm) U := fun z hz =>
    (contMDiffAt_iff_contDiffAt.mp ((sm z hz).comp z
      (c.symm.contMDiffOn.contMDiffAt (c.open_target.mem_nhds (t hz))))).contDiffWithinAt
  exact (h.continuousOn_fderiv_of_isOpen op (by simp)).congr fun z hz =>
    (chart_deriv c (t hz) (sm z hz)).fderiv.symm

def overlap : Set ℂ := c.target ∩ c.symm ⁻¹' b.source
lemma overlap_open : IsOpen (overlap c b) :=
  c.symm.toOpenPartialHomeomorph.isOpen_inter_preimage b.open_source

lemma transition {z : ℂ} (hz : z ∈ overlap c b) :
    HasFDerivAt (b ∘ c.symm) (derivIn c b z) z :=
  chart_deriv c hz.1 (b.contMDiffOn.contMDiffAt (b.open_source.mem_nhds hz.2))

lemma transition_cont : ContinuousOn (derivIn c b) (overlap c b) :=
  deriv_cont c (overlap_open c b) inter_subset_left fun _ hz =>
    b.contMDiffOn.contMDiffAt (b.open_source.mem_nhds hz.2)

lemma deriv_inj {F : S → E} {z : ℂ} (hz : z ∈ c.target)
    (inj : Injective (mfderiv (𝓡 2) 𝓘(ℝ,E) F (c.symm z))) :
    Injective (derivIn c F z) := inj.comp (eEquiv c hz).injective

lemma transition_ne {z : ℂ} (hz : z ∈ overlap c b) : (derivIn c b z).det ≠ 0 := by
  intro zero
  exact LinearMap.det_eq_zero_iff_ker_ne_bot.mp zero
    (LinearMap.ker_eq_bot.mpr (deriv_inj c hz.1 (fun _ _ h => d_inj b hz.2 h)))

lemma relation (F : S → E) {z : ℂ} (hz : z ∈ overlap c b) :
    metric (derivIn c F z) =
      (mat (derivIn c b z))ᵀ * metric (derivIn b F (b (c.symm z))) * mat (derivIn c b z) := by
  apply metric_rule
  intro v
  change _ = mfderiv (𝓡 2) 𝓘(ℝ,E) F (b.symm (b (c.symm z)))
    (e b (b (c.symm z)) (d b (c.symm z) (e c z v)))
  rw [left_inv b hz.2,e_d b hz.2]
  rfl

lemma vector (X : (x : S) → TangentSpace (𝓡 2) x) {z : ℂ} (hz : z ∈ overlap c b) :
    loc b X (b (c.symm z)) = derivIn c b z (loc c X z) := by
  rw [loc_apply b X hz.2]
  have h := e_d c (mem_source c hz.1) (X (c.symm z))
  rw [right_inv c hz.1] at h
  exact congrArg (d b (c.symm z)) h.symm

end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.ChartMetric

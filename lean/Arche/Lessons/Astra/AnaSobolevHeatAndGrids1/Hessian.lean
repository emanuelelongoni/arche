import Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.Divergence
import Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.LocalLp

/-! Step 3. The divergence identity, symmetrized by subtracting the curl of uₓuᵧ. -/

noncomputable section
namespace Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.Hessian

open Set Metric Filter Topology
open _root_.MeasureTheory Arche.Lessons.SobolevSpaces.Basic
open Arche.Lessons.SobolevSpaces.Dirichlet Shared ClassicalSolution Frames LocalLp Sides CornerEstimates Divergence Divergence.Flow
open scoped Classical ContDiff Gradient RealInnerProductSpace ENNReal
set_option maxHeartbeats 650000


variable {U : Set Plane} {P : Polygon U} {u f g : Scalar} {x : Plane}

abbrev dx := @partial' 2 0
abbrev dy := @partial' 2 1

def detH (u : Scalar) (x : Plane) :=
  dx (dx u) x * dy (dy u) x - dx (dy u) x ^ 2

/-- Twice the field in the text, less (∂ᵧ(uₓuᵧ),-∂ₓ(uₓuᵧ)).
This collects the exact tangential derivative on the sides into a field
of zero divergence before applying Green's formula. -/
def cofactor (u : Scalar) : Flow :=
  ⟨dx u * dy (dy u) - dy u * dy (dx u),
   dy u * dx (dx u) - dx u * dx (dy u)⟩

lemma symmetry (s : ContDiffAt ℝ ∞ u x) (i j : Fin 2) :
    partial' i (partial' j u) x = partial' j (partial' i u) x := by
  have t : ContDiffAt ℝ 2 u x := s.of_le (by simp)
  rw [partial_two t, partial_two t]
  exact t.isSymmSndFDerivAt (by simp) _ _

lemma pd_sub (s : ContDiffAt ℝ ∞ f x) (t : ContDiffAt ℝ ∞ g x) (i : Fin 2) :
    partial' i (f - g) x = partial' i f x - partial' i g x := by
  rw [partial', fderiv_sub (s.differentiableAt (by simp)) (t.differentiableAt (by simp))]
  rfl

lemma divergence_identity (s : Smooth U u) (h : x ∈ U) :
    (cofactor u).div x = 2 * detH u x := by
  have X := s.pderiv 0
  have Y := s.pderiv 1
  have m := X.pderiv 0
  have n := Y.pderiv 1
  have r := Y.pderiv 0
  have t := X.pderiv 1
  change partial' 0 (dx u * dy (dy u) - dy u * dy (dx u)) x +
    partial' 1 (dy u * dx (dx u) - dx u * dx (dy u)) x = _
  unfold dx dy
  erw [pd_sub ((X x h).mul (n x h)) ((Y x h).mul (t x h)),
    pd_sub ((Y x h).mul (m x h)) ((X x h).mul (r x h)),
    pd_mul (n x h) (X x h), pd_mul (t x h) (Y x h),
    pd_mul (m x h) (Y x h), pd_mul (r x h) (X x h)]
  simp only [detH, dx, dy, symmetry (X x h) 0 1, symmetry (Y x h) 0 1, symmetry (s x h) 1 0]
  ring

lemma flow_smooth (s : Smooth U u) :
    Smooth U (cofactor u).x ∧ Smooth U (cofactor u).y := by
  have X := s.pderiv 0
  have Y := s.pderiv 1
  exact ⟨fun x h => ((X x h).mul (Y.pderiv 1 x h)).sub ((Y x h).mul (X.pderiv 1 x h)),
    fun x h => ((Y x h).mul (X.pderiv 0 x h)).sub ((X x h).mul (Y.pderiv 0 x h))⟩

lemma det_integrable (s : Smooth U u) (b : SideData P u) (a : CornerData P u) :
    IntegrableOn (detH u) U := by
  have h := hessian_L2 s b a
  have t : Integrable (fun x => dx (dy u) x ^ 2) (volume.restrict U) := by
    simpa only [sq,dx,dy] using integrable_prod (h 0 1) (h 0 1)
  exact (integrable_prod (h 0 0) (h 1 1)).sub t

lemma good (s : Smooth U u) (b : SideData P u) (a : CornerData P u) :
    (cofactor u).Good U := by
  refine ⟨(flow_smooth s).1,(flow_smooth s).2,?_⟩
  apply ((det_integrable s b a).const_mul 2).congr
  exact (ae_restrict_mem P.isOpen.measurableSet).mono fun _ m => (divergence_identity s m).symm

lemma normal_eq_of_germ {v : Scalar} (h : v =ᶠ[𝓝 x] u) (n : Plane) :
    (cofactor v).normal n x = (cofactor u).normal n x := by
  have d (i) := (partial_eq h i).eq_of_nhds
  have t (i j) := (partial_eq (partial_eq h j) i).eq_of_nhds
  simp only [cofactor, normal, Pi.sub_apply, Pi.mul_apply, dx, dy, t, d]

lemma normal_smooth (s : Smooth U u) (n : Plane) :
    Smooth U ((cofactor u).normal n) :=
  fun x h => (((flow_smooth s).1 x h).mul contDiffAt_const).add
    (((flow_smooth s).2 x h).mul contDiffAt_const)

end Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.Hessian

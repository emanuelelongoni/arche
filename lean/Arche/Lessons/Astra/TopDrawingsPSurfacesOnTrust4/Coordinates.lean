import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust4.Charts

namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust4.Coordinates
noncomputable section
open Real Set Critical Descent
open scoped ContDiff Manifold Topology

abbrev E := EuclideanSpace ℝ (Fin 2)

/-- The Euclidean coordinates used by the handle theorem and the
Cartesian coordinates used for the covering plane. -/
def xy : E ≃L[ℝ] P := LinearEquiv.toContinuousLinearEquiv
  { toFun := fun v => (v 0,v 1)
    invFun := fun p => WithLp.toLp 2 ![p.1,p.2]
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    left_inv := by
      intro v
      ext i
      fin_cases i <;> rfl
    right_inv := fun _ => rfl }

def hill := height ∘ xy

lemma sm : ContDiff ℝ ∞ hill := smooth.comp xy.contDiff

lemma diff (v u : E) : fderiv ℝ hill v u = fderiv ℝ height (xy v) (xy u) := by
  have hd := ((smooth.differentiable (by simp)) (xy v)).hasFDerivAt
  exact DFunLike.congr_fun (hd.comp v xy.hasFDerivAt).fderiv u

lemma crit (v : E) : fderiv ℝ hill v = 0 ↔ fderiv ℝ height (xy v) = 0 := by
  constructor
  · intro h
    apply ContinuousLinearMap.ext
    intro p
    obtain ⟨u,rfl⟩ := xy.surjective p
    rw [← diff,h]
    rfl
  · intro h
    apply ContinuousLinearMap.ext
    intro u
    rw [diff,h]
    rfl

lemma second (v u w : E) :
    fderiv ℝ (fderiv ℝ hill) v u w = Hessian.H (xy v) (xy u) (xy w) := by
  let B : (P →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] ℝ := xy.toContinuousLinearMap.precomp ℝ
  have eq : fderiv ℝ hill = B ∘ (fderiv ℝ height ∘ xy) := by
    funext p
    exact ContinuousLinearMap.ext (diff p)
  have hd := ((smooth.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero (xy v)).hasFDerivAt
  have he := (B.hasFDerivAt.comp v (hd.comp v xy.hasFDerivAt)).fderiv
  rw [eq,he]
  rfl

def mat (v : E) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => fderiv ℝ (fderiv ℝ hill) v
    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

def eig (t : ℝ) : ℝ := -(2*π)^2 * cos (2*π*t)

lemma diagonal (v : E) : mat v = Matrix.diagonal ![eig (xy v).1, eig (xy v).2] := by
  have a : xy (EuclideanSpace.single 0 1) = ((1:ℝ),0) := by
    change ((EuclideanSpace.single (0 : Fin 2) (1:ℝ)) 0,
      (EuclideanSpace.single (0 : Fin 2) (1:ℝ)) 1) = _
    simp
  have b : xy (EuclideanSpace.single 1 1) = ((0:ℝ),1) := by
    change ((EuclideanSpace.single (1 : Fin 2) (1:ℝ)) 0,
      (EuclideanSpace.single (1 : Fin 2) (1:ℝ)) 1) = _
    simp
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mat,second,a,b,Hessian.formula,eig]

def index (v : E) := ((mat v).charpoly.roots.filter (· < 0)).card

lemma roots (v : E) : (mat v).charpoly.roots = {eig (xy v).1} + {eig (xy v).2} := by
  rw [diagonal,Matrix.charpoly_diagonal,Fin.prod_univ_two,Polynomial.roots_mul
      (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)),
      Polynomial.roots_X_sub_C,Polynomial.roots_X_sub_C]
  rfl

lemma sign : eig 0 < 0 ∧ 0 < eig (1/2) := by
  simp only [eig,mul_zero,cos_zero,mul_one,show 2*π*(1/2) = π by ring,cos_pi,
    mul_neg_one,neg_neg]
  constructor <;> nlinarith [Real.pi_pos]

lemma indices (v : E) (hv : xy v ∈ tile) (hc : fderiv ℝ hill v = 0) :
    (mat v).det ≠ 0 ∧
    ((index v = 0 ↔ xy v = (1/2,1/2)) ∧
     (index v = 1 ↔ xy v = (0,1/2) ∨ xy v = (1/2,0)) ∧
     (index v = 2 ↔ xy v = (0,0))) := by
  have c := (critical _ hv).mp ((crit v).mp hc)
  rw [diagonal,Matrix.det_diagonal,Fin.prod_univ_two,index,roots]
  rcases c with ⟨a|a,b|b⟩ <;>
    norm_num [Prod.ext_iff,a,b,sign.1,sign.2.not_gt,sign.1.ne,sign.2.ne',
      Multiset.filter_singleton,Multiset.filter_add]

lemma tr {X : Type} [TopologicalSpace X] {q : P → X}
    (ht : ContMDiffTransitions 𝓘(ℝ,P) ∞ q) :
    ContMDiffTransitions (𝓡 2) ∞ (q ∘ xy) := by
  intro u v e
  obtain ⟨σ,h,hd,he⟩ := ht e
  refine ⟨xy.symm ∘ (σ ∘ xy),by simp [h],?_,?_⟩
  · apply ContDiffAt.contMDiffAt
    exact xy.symm.contDiff.contDiffAt.comp u
      ((contMDiffAt_iff_contDiffAt.mp hd).comp u xy.contDiff.contDiffAt)
  · filter_upwards [he.comp_tendsto (xy.continuous.continuousAt (x := u)).tendsto] with p hp
    simpa [Function.comp] using hp

end
end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust4.Coordinates

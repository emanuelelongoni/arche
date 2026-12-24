import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic

/-! Gradients, critical points and the matrix of the second derivatives, for the certificates of
top.morse.generic and top.morse.lemma. -/
noncomputable section
namespace Arche.Lessons.Morse.Shared
open Topology

variable {n : ℕ}

/-- `ℝⁿ` with the Euclidean norm. -/
abbrev X (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The unit vector in the direction `i`. -/
abbrev unit (i : Fin n) : X n := EuclideanSpace.single i 1

/-- The partial derivative in the direction `i`. -/
def part (i : Fin n) (f : X n → ℝ) (x : X n) : ℝ := fderiv ℝ f x (unit i)

def grad (f : X n → ℝ) (x : X n) : X n := WithLp.toLp 2 fun i => part i f x

/-- The matrix of the second derivatives. -/
def hess (f : X n → ℝ) (x : X n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => part i (part j f) x

/-- A critical point is nondegenerate if the matrix of the second derivatives is invertible. -/
def Nondegenerate (f : X n → ℝ) (x : X n) : Prop := IsUnit (hess f x)

variable {f : X n → ℝ} {x : X n}

lemma part_eq (h : ContDiffAt ℝ 2 f x) (i j : Fin n) :
    hess f x i j = fderiv ℝ (fderiv ℝ f) x (unit i) (unit j) := by
  have d : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (h.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have := ((ContinuousLinearMap.apply ℝ ℝ (unit j)).hasFDerivAt.comp x d.hasFDerivAt).fderiv
  exact DFunLike.congr_fun this (unit i)

/-- The order of the two partial derivatives does not matter. -/
lemma hess_symm (h : ContDiffAt ℝ 2 f x) : (hess f x).transpose = hess f x := by
  ext i j
  rw [Matrix.transpose_apply,part_eq h,part_eq h]
  exact (h.isSymmSndFDerivAt (by simp)).eq _ _

lemma gradSmooth {U : Set (X n)} {m k : WithTop ℕ∞} (ho : IsOpen U) (hf : ContDiffOn ℝ k f U)
    (h : m + 1 ≤ k) : ContDiffOn ℝ m (grad f) U :=
  contDiffOn_euclidean.mpr fun _ => (hf.fderiv_of_isOpen ho h).clm_apply contDiffOn_const

/-- The entries of the derivative of the gradient are the second partial derivatives. -/
lemma gradEntry (d : DifferentiableAt ℝ (grad f) x) (i j : Fin n) :
    (fderiv ℝ (grad f) x (unit i)) j = hess f x i j :=
  (DFunLike.congr_fun ((EuclideanSpace.proj j : X n →L[ℝ] ℝ).hasFDerivAt.comp x
    d.hasFDerivAt).fderiv (unit i)).symm

/-- The derivative of the gradient at `x` has the determinant of the matrix of the second
derivatives. -/
lemma gradDet (d : DifferentiableAt ℝ (grad f) x) :
    (fderiv ℝ (grad f) x).det = (hess f x).det := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  rw [ContinuousLinearMap.det,← LinearMap.det_toMatrix b,← Matrix.det_transpose]
  congr 1
  ext i j
  rw [Matrix.transpose_apply,LinearMap.toMatrix_apply,← gradEntry d]
  simp [b]

end Arche.Lessons.Morse.Shared

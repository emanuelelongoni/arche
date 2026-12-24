import Mathlib.LinearAlgebra.CliffordAlgebra.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-! Shared definitions for the Clifford algebras of the cluster `ring-clifford`
(atom `ring.clifford.algebra`). The algebra of a quadratic space is Mathlib's
`CliffordAlgebra q`, the quotient of the tensor algebra by `v ⊗ v - q v`.
The space is `E n = ℝⁿ` with its Euclidean norm. -/

namespace Arche.Lessons.CliffordAlgebras.Defs

open CliffordAlgebra

/-- The Euclidean space `ℝⁿ`. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The form `|v|²`. -/
noncomputable def posForm (n : ℕ) : QuadraticForm ℝ (E n) :=
  LinearMap.BilinMap.toQuadraticMap (innerₗ (E n))

/-- The form `-|v|²`. -/
noncomputable def negForm (n : ℕ) : QuadraticForm ℝ (E n) := -posForm n

@[simp] lemma posForm_apply {n : ℕ} (v : E n) : posForm n v = ‖v‖ ^ 2 := by
  simp [posForm, LinearMap.BilinMap.toQuadraticMap_apply]

@[simp] lemma negForm_apply {n : ℕ} (v : E n) : negForm n v = -‖v‖ ^ 2 := by simp [negForm]

/-- The algebra `C_n` of the form `-|v|²`. -/
abbrev C (n : ℕ) := CliffordAlgebra (negForm n)

/-- The algebra `C'_n` of the form `|v|²`. -/
abbrev C' (n : ℕ) := CliffordAlgebra (posForm n)

/-- The standard basis of `ℝⁿ`. -/
noncomputable def stdBasis (n : ℕ) : Module.Basis (Fin n) ℝ (E n) :=
  (EuclideanSpace.basisFun (Fin n) ℝ).toBasis

@[simp] lemma stdBasis_apply {n : ℕ} (i : Fin n) :
    stdBasis n i = EuclideanSpace.single i (1 : ℝ) := by simp [stdBasis]

@[simp] lemma stdBasis_repr {n : ℕ} (v : E n) (i : Fin n) : (stdBasis n).repr v i = v i := by
  simp [stdBasis]

/-- The generator `e_i` of `C_n`. -/
noncomputable def e {n : ℕ} (i : Fin n) : C n := ι (negForm n) (EuclideanSpace.single i 1)

/-- The generator `e'_i` of `C'_n`. -/
noncomputable def e' {n : ℕ} (i : Fin n) : C' n := ι (posForm n) (EuclideanSpace.single i 1)

lemma posForm_ortho {n : ℕ} {v w : E n} (h : inner ℝ v w = 0) : (posForm n).IsOrtho v w := by
  rw [QuadraticMap.isOrtho_def]
  simp [@norm_add_sq_real, h]

lemma negForm_ortho {n : ℕ} {v w : E n} (h : inner ℝ v w = 0) : (negForm n).IsOrtho v w := by
  rw [QuadraticMap.isOrtho_def]
  simp only [negForm_apply, @norm_add_sq_real, h]; ring

lemma single_inner {n : ℕ} {i j : Fin n} (h : i ≠ j) :
    inner ℝ (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) = 0 := by
  simp [EuclideanSpace.inner_single_left, h]

/-- `v² = -|v|²` in `C_n`. -/
lemma sq_C {n : ℕ} (v : E n) :
    ι (negForm n) v * ι (negForm n) v = algebraMap ℝ (C n) (-‖v‖ ^ 2) := by
  rw [ι_sq_scalar, negForm_apply]

/-- `v² = |v|²` in `C'_n`. -/
lemma sq_C' {n : ℕ} (v : E n) :
    ι (posForm n) v * ι (posForm n) v = algebraMap ℝ (C' n) (‖v‖ ^ 2) := by
  rw [ι_sq_scalar, posForm_apply]

lemma anticomm_C {n : ℕ} {v w : E n} (h : inner ℝ v w = 0) :
    ι (negForm n) v * ι (negForm n) w = -(ι (negForm n) w * ι (negForm n) v) :=
  ι_mul_ι_comm_of_isOrtho (negForm_ortho h)

lemma anticomm_C' {n : ℕ} {v w : E n} (h : inner ℝ v w = 0) :
    ι (posForm n) v * ι (posForm n) w = -(ι (posForm n) w * ι (posForm n) v) :=
  ι_mul_ι_comm_of_isOrtho (posForm_ortho h)

/-- `e_i² = -1`. -/
lemma e_sq {n : ℕ} (i : Fin n) : (e i : C n) * e i = -1 := by simp [e]

/-- `e'_i² = 1`. -/
lemma e'_sq {n : ℕ} (i : Fin n) : (e' i : C' n) * e' i = 1 := by simp [e']

/-- `e_i e_j = -e_j e_i` for `i ≠ j`. -/
lemma e_anticomm {n : ℕ} {i j : Fin n} (h : i ≠ j) : (e i : C n) * e j = -(e j * e i) :=
  anticomm_C (single_inner h)

/-- `e'_i e'_j = -e'_j e'_i` for `i ≠ j`. -/
lemma e'_anticomm {n : ℕ} {i j : Fin n} (h : i ≠ j) : (e' i : C' n) * e' j = -(e' j * e' i) :=
  anticomm_C' (single_inner h)

end Arche.Lessons.CliffordAlgebras.Defs

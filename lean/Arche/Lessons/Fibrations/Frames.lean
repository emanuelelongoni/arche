import Arche.Lessons.Fibrations.Shared
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.CStarAlgebra.Matrix

/-! Step 1 of top.fibrations.rotation-groups.proof: the map that sends a matrix to its first column
is locally trivial. The real and the complex case are treated together: for `𝕜 = ℝ` the group
`G 𝕜 n` is `SO(n)`, and for `𝕜 = ℂ` it is `SU(n)`. -/

namespace Arche.Lessons.Fibrations.Frames
open Set Topology Shared Matrix InnerProductSpace
noncomputable section

variable (𝕜 : Type*) [RCLike 𝕜]

/-- `SO(n)` or `SU(n)`, with the topology as a set of matrices. -/
abbrev G (n : ℕ) := specialUnitaryGroup (Fin n) 𝕜

abbrev E (n : ℕ) := EuclideanSpace 𝕜 (Fin n)

/-- The sphere of the vectors of length one in `𝕜^n`. -/
abbrev Sph (n : ℕ) := Metric.sphere (0 : E 𝕜 n) 1

variable {𝕜} {n : ℕ}

/-- The columns of a matrix. -/
def col {m : ℕ} (A : Matrix (Fin m) (Fin m) 𝕜) (j : Fin m) : E 𝕜 m := WithLp.toLp 2 fun i => A i j

omit [RCLike 𝕜] in
@[simp] lemma col_apply {m : ℕ} (A : Matrix (Fin m) (Fin m) 𝕜) (j i : Fin m) :
    col A j i = A i j := rfl

/-- The matrix with given columns. -/
def mat {m : ℕ} (v : Fin m → E 𝕜 m) : Matrix (Fin m) (Fin m) 𝕜 := Matrix.of fun i j => v j i

lemma inner_col {m : ℕ} (A : Matrix (Fin m) (Fin m) 𝕜) (a b : Fin m) :
    inner 𝕜 (col A a) (col A b) = (star A * A) a b := by
  rw [Matrix.mul_apply, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]

/-- A matrix with orthonormal columns is unitary. -/
lemma mat_unitary {m : ℕ} {v : Fin m → E 𝕜 m} (h : Orthonormal 𝕜 v) :
    mat v ∈ unitaryGroup (Fin m) 𝕜 := by
  rw [mem_unitaryGroup_iff']
  ext a b
  rw [← inner_col, Matrix.one_apply]
  exact orthonormal_iff_ite.1 h a b

lemma col_unit {m : ℕ} {A : Matrix (Fin m) (Fin m) 𝕜} (h : A ∈ unitaryGroup (Fin m) 𝕜) (j : Fin m) :
    ‖col A j‖ = 1 := by
  have : inner 𝕜 (col A j) (col A j) = (1 : 𝕜) := by
    rw [inner_col, mem_unitaryGroup_iff'.1 h, Matrix.one_apply_eq]
  rw [inner_self_eq_norm_sq_to_K] at this
  have h' : ‖col A j‖ ^ 2 = 1 := by exact_mod_cast this
  nlinarith [norm_nonneg (col A j)]

/-- The map `A ↦ A e₁`. -/
def first (A : G 𝕜 (n + 1)) : Sph 𝕜 (n + 1) :=
  ⟨col A.1 0, mem_sphere_zero_iff_norm.2 (col_unit A.2.1 0)⟩

lemma first_apply (A : G 𝕜 (n + 1)) (i) : (first A : E 𝕜 (n + 1)) i = A.1 i 0 := rfl

lemma col_continuous {m : ℕ} (j : Fin m) :
    Continuous fun A : Matrix (Fin m) (Fin m) 𝕜 => col A j := by
  unfold col
  fun_prop

lemma first_continuous : Continuous (first : G 𝕜 (n + 1) → Sph 𝕜 (n + 1)) :=
  ((col_continuous 0).comp continuous_subtypeVal).subtype_mk _

lemma first_mul (A B : G 𝕜 (n + 1)) (i) :
    (first (A * B) : E 𝕜 (n + 1)) i = (A.1 *ᵥ (first B : E 𝕜 (n + 1))) i := rfl

/-! The smaller group as the matrices that fix `e₁`. -/

/-- The matrix with `1` in the first place and `B` in the other rows and columns. -/
def blk (B : Matrix (Fin n) (Fin n) 𝕜) : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜 :=
  Matrix.of (Fin.cons (Fin.cons 1 0) fun i => Fin.cons 0 (B i))

@[simp] lemma blk_00 (B : Matrix (Fin n) (Fin n) 𝕜) : blk B 0 0 = 1 := rfl
@[simp] lemma blk_0s (B : Matrix (Fin n) (Fin n) 𝕜) (j) : blk B 0 (Fin.succ j) = 0 := rfl
@[simp] lemma blk_s0 (B : Matrix (Fin n) (Fin n) 𝕜) (i) : blk B (Fin.succ i) 0 = 0 := rfl
@[simp] lemma blk_ss (B : Matrix (Fin n) (Fin n) 𝕜) (i j) :
    blk B (Fin.succ i) (Fin.succ j) = B i j := rfl

lemma blk_mul (B C : Matrix (Fin n) (Fin n) 𝕜) : blk (B * C) = blk B * blk C := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [Matrix.mul_apply, Fin.sum_univ_succ]

lemma blk_one : blk (1 : Matrix (Fin n) (Fin n) 𝕜) = 1 := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [Matrix.one_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

lemma blk_star (B : Matrix (Fin n) (Fin n) 𝕜) : blk (star B) = star (blk B) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [Matrix.star_apply]

lemma blk_det (B : Matrix (Fin n) (Fin n) 𝕜) : (blk B).det = B.det := by
  rw [det_succ_row_zero, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, blk_00, blk_0s, one_mul, mul_zero, zero_mul,
    Finset.sum_const_zero, add_zero]
  rfl

lemma blk_injective : Function.Injective (blk : Matrix (Fin n) (Fin n) 𝕜 → _) := fun B C h => by
  ext i j
  exact congrFun (congrFun h i.succ) j.succ

lemma blk_mem {B : Matrix (Fin n) (Fin n) 𝕜} : blk B ∈ G 𝕜 (n + 1) ↔ B ∈ G 𝕜 n := by
  rw [mem_specialUnitaryGroup_iff, mem_specialUnitaryGroup_iff, blk_det, mem_unitaryGroup_iff,
    mem_unitaryGroup_iff, ← blk_star, ← blk_mul, ← blk_one, blk_injective.eq_iff]

/-- The inclusion of the smaller group. -/
def emb : G 𝕜 n →* G 𝕜 (n + 1) where
  toFun B := ⟨blk B.1, blk_mem.2 B.2⟩
  map_one' := Subtype.ext blk_one
  map_mul' B C := Subtype.ext (blk_mul B.1 C.1)

lemma emb_continuous : Continuous (emb : G 𝕜 n → G 𝕜 (n + 1)) := by
  refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) _
  have (i j : Fin n) : Continuous fun B : G 𝕜 n => B.1 i j :=
    continuous_subtypeVal.matrix_elem i j
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact this _ _

/-- A matrix that fixes `e₁` is in the smaller group. -/
lemma fixes {B : G 𝕜 (n + 1)} (h : first B = first 1) : blk (B.1.submatrix Fin.succ Fin.succ) = B.1 := by
  have c (i) : B.1 i 0 = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) i 0 :=
    congrArg (fun x : Sph 𝕜 (n + 1) => (x : E 𝕜 (n + 1)) i) h
  have r (j) : B.1 0 j = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) 0 j := by
    have := congrFun (congrFun (mem_unitaryGroup_iff'.1 B.2.1) 0) j
    rw [Matrix.mul_apply, Fin.sum_univ_succ] at this
    simpa [Matrix.star_apply, c, Matrix.one_apply, Fin.succ_ne_zero] using this
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases
  · simp [c]
  · simp [r, (Fin.succ_ne_zero _).symm]
  · simp [c, Fin.succ_ne_zero]
  · rfl

lemma first_emb (B : G 𝕜 n) : first (emb B) = first (1 : G 𝕜 (n + 1)) := by
  refine Subtype.ext (PiLp.ext fun i => ?_)
  change blk B.1 i 0 = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) i 0
  cases i using Fin.cases
  · simp
  · simp [Fin.succ_ne_zero]

/-- The matrices of the larger group that fix `e₁` are those of the smaller group. -/
def stab : G 𝕜 n ≃ₜ {B : G 𝕜 (n + 1) // first B = first 1} where
  toFun B := ⟨emb B, first_emb B⟩
  invFun B := ⟨B.1.1.submatrix Fin.succ Fin.succ, by
    rw [← blk_mem, fixes B.2]
    exact B.1.2⟩
  left_inv B := rfl
  right_inv B := Subtype.ext (Subtype.ext (fixes B.2))
  continuous_toFun := emb_continuous.subtype_mk _
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) _
    exact (continuous_subtypeVal.comp continuous_subtypeVal).matrix_elem i.succ j.succ

end
end Arche.Lessons.Fibrations.Frames

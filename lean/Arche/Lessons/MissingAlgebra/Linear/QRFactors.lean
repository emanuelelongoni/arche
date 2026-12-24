import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic
import Arche.Lessons.MissingAlgebra.Linear.TriangularPermutation

/-! The factors `Q` and `R` of an invertible complex matrix: Steps 1 and 2 of
`lin.further.qr.proof`. -/

namespace Arche.Lessons.MissingAlgebra.Linear.QRFactors
open Matrix InnerProductSpace Filter Topology
open Arche.Lessons.MissingAlgebra.Linear.TriangularPermutation

variable {n : ℕ}

/-- Unitary. -/
def Unit' (Q : Matrix (Fin n) (Fin n) ℂ) : Prop := Qᴴ * Q = 1

/-- Upper triangular with positive diagonal entries; the prose calls this positive. -/
def Pos (R : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  Upper R ∧ ∀ i, 0 < (R i i).re ∧ (R i i).im = 0

lemma Unit'.right {Q : Matrix (Fin n) (Fin n) ℂ} (h : Unit' Q) : Q * Qᴴ = 1 :=
  mul_eq_one_comm.mp h

lemma Unit'.mul {P Q : Matrix (Fin n) (Fin n) ℂ} (p : Unit' P) (q : Unit' Q) : Unit' (P * Q) := by
  unfold Unit' at *
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Pᴴ, p, Matrix.one_mul, q]

lemma Unit'.star {Q : Matrix (Fin n) (Fin n) ℂ} (h : Unit' Q) : Unit' Qᴴ := by
  unfold Unit'; rw [conjTranspose_conjTranspose]; exact h.right

lemma Unit'.isUnit {Q : Matrix (Fin n) (Fin n) ℂ} (h : Unit' Q) : IsUnit Q :=
  IsUnit.of_mul_eq_one _ h.right

lemma unit_one : Unit' (1 : Matrix (Fin n) (Fin n) ℂ) := by simp [Unit']

lemma Pos.ne {R : Matrix (Fin n) (Fin n) ℂ} (h : Pos R) (i) : R i i ≠ 0 := fun e => by
  have := (h.2 i).1; rw [e] at this; simp at this

lemma Pos.isUnit {R : Matrix (Fin n) (Fin n) ℂ} (h : Pos R) : IsUnit R := upper_unit h.1 h.ne

/-- Products of positive matrices are positive. -/
lemma Pos.mul {R S : Matrix (Fin n) (Fin n) ℂ} (r : Pos R) (s : Pos S) : Pos (R * S) := by
  refine ⟨upper_mul r.1 s.1, fun i => ?_⟩
  rw [upper_mul_diag r.1 s.1, Complex.mul_re, Complex.mul_im, (r.2 i).2, (s.2 i).2]
  simp [mul_pos (r.2 i).1 (s.2 i).1]

/-- Inverses of positive matrices are positive. -/
lemma Pos.inv {R : Matrix (Fin n) (Fin n) ℂ} (r : Pos R) : Pos R⁻¹ := by
  have up := upper_inv r.1 r.isUnit
  refine ⟨up, fun i => ?_⟩
  have e := upper_mul_diag up r.1 i
  rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det R).mp r.isUnit), one_apply_eq] at e
  have e' : R⁻¹ i i = (((R i i).re)⁻¹ : ℝ) := by
    rw [eq_comm, mul_eq_one_iff_eq_inv₀ (r.ne i)] at e
    rw [e, show R i i = ((R i i).re : ℂ) from Complex.ext rfl (by simp [(r.2 i).2])]
    simp
  rw [e']
  exact ⟨by simpa using (r.2 i).1, by simp⟩

lemma pos_one : Pos (1 : Matrix (Fin n) (Fin n) ℂ) :=
  ⟨fun i j h => one_apply_ne h.ne', fun i => by simp⟩

/-- The columns, as vectors with the usual inner product. -/
noncomputable def cols (M : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 fun i => M i j

/-- The unitary factor: from each column subtract its orthogonal projection to the span of the
earlier ones, and divide by the length. -/
noncomputable def qf (M : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => gramSchmidtNormed ℂ (cols M) j i

/-- The triangular factor. -/
noncomputable def rf (M : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ := (qf M)ᴴ * M

lemma cols_li {M : Matrix (Fin n) (Fin n) ℂ} (h : IsUnit M) : LinearIndependent ℂ (cols M) := by
  have := Matrix.linearIndependent_col_iff_isUnit.mpr h
  exact this.map' (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).symm.toLinearMap (LinearEquiv.ker _)

lemma qf_unit {M : Matrix (Fin n) (Fin n) ℂ} (h : IsUnit M) : Unit' (qf M) := by
  have o := gramSchmidtNormed_orthonormal (cols_li h)
  ext i j
  have := (orthonormal_iff_ite.mp o) i j
  rw [PiLp.inner_apply] at this
  rw [Matrix.mul_apply, Matrix.one_apply, ← this]
  exact Finset.sum_congr rfl fun k _ => by simp [qf, mul_comm]

lemma rf_apply (M : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    rf M i j = inner ℂ (gramSchmidtNormed ℂ (cols M) i) (cols M j) := by
  rw [rf, Matrix.mul_apply, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun k _ => by simp [qf, cols, mul_comm]

lemma rf_pos {M : Matrix (Fin n) (Fin n) ℂ} (h : IsUnit M) : Pos (rf M) := by
  constructor
  · intro i j l
    rw [rf_apply, gramSchmidtNormed, inner_smul_left, gramSchmidt_inv_triangular ℂ _ l, mul_zero]
  · intro i
    have ne := gramSchmidt_ne_zero (𝕜 := ℂ) i (cols_li h)
    -- The last coefficient is the length of the difference.
    have e : rf M i i = (‖gramSchmidt ℂ (cols M) i‖ : ℝ) := by
      have dot : inner ℂ (gramSchmidt ℂ (cols M) i) (cols M i) =
          (‖gramSchmidt ℂ (cols M) i‖ : ℂ) ^ 2 := by
        conv_lhs => rw [gramSchmidt_def'' ℂ (cols M) i]
        rw [inner_add_right, inner_sum, Finset.sum_eq_zero, add_zero, inner_self_eq_norm_sq_to_K]
        · rfl
        · intro k hk
          rw [inner_smul_right, gramSchmidt_orthogonal ℂ _ (Finset.mem_Iio.mp hk).ne', mul_zero]
      have nz : (‖gramSchmidt ℂ (cols M) i‖ : ℂ) ≠ 0 := by
        exact_mod_cast norm_ne_zero_iff.mpr ne
      rw [rf_apply, gramSchmidtNormed, inner_smul_left, dot]
      simp only [map_inv₀, Complex.coe_algebraMap, Complex.conj_ofReal]
      field_simp
    rw [e]
    exact ⟨by simpa using ne, by simp⟩

/-- Step 1, existence. -/
lemma factor {M : Matrix (Fin n) (Fin n) ℂ} (h : IsUnit M) : M = qf M * rf M := by
  rw [rf, ← Matrix.mul_assoc, (qf_unit h).right, Matrix.one_mul]

/-- Step 1, uniqueness. -/
lemma unique {Q Q' R R' : Matrix (Fin n) (Fin n) ℂ} (q : Unit' Q) (q' : Unit' Q') (r : Pos R)
    (r' : Pos R') (e : Q * R = Q' * R') : Q = Q' ∧ R = R' := by
  have dR := (Matrix.isUnit_iff_isUnit_det R).mp r.isUnit
  -- `Q'* Q = R' R⁻¹` is unitary and positive.
  let W := R' * R⁻¹
  have wp : Pos W := r'.mul r.inv
  have we : Q'ᴴ * Q = W := by
    have : Q'ᴴ * (Q * R) * R⁻¹ = Q'ᴴ * (Q' * R') * R⁻¹ := by rw [e]
    rwa [← Matrix.mul_assoc Q'ᴴ Q' R', q', Matrix.one_mul, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv_cancel_right _ _ dR] at this
  have wu : Unit' W := we ▸ q'.star.mul q
  -- Its inverse is upper triangular and is the conjugate transpose, which is lower triangular.
  have inv : W⁻¹ = Wᴴ := Matrix.inv_eq_left_inv wu
  have low (i j) (l : j < i) : W j i = 0 := by
    have := wp.inv.1 i j l
    rw [inv, conjTranspose_apply] at this
    exact star_eq_zero.mp this
  -- So it is diagonal with positive entries of absolute value `1`.
  have one : W = 1 := by
    ext i j
    rcases lt_trichotomy i j with l | rfl | l
    · rw [low j i l, one_apply_ne l.ne]
    · have h := upper_mul_diag (A := Wᴴ) (B := W) (inv ▸ wp.inv.1) wp.1 i
      rw [wu, conjTranspose_apply, one_apply_eq] at h
      obtain ⟨p, z⟩ := wp.2 i
      have re := congrArg Complex.re h
      simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, z,
        Complex.one_re] at re
      rw [one_apply_eq]
      refine Complex.ext ?_ z
      rw [Complex.one_re]; nlinarith
    · rw [wp.1 i j l, one_apply_ne l.ne']
  rw [one] at we
  have Qe : Q = Q' := by
    calc Q = Q' * (Q'ᴴ * Q) := by rw [← Matrix.mul_assoc, q'.right, Matrix.one_mul]
      _ = Q' := by rw [we, Matrix.mul_one]
  refine ⟨Qe, ?_⟩
  subst Qe
  calc R = Qᴴ * (Q * R) := by rw [← Matrix.mul_assoc, q, Matrix.one_mul]
    _ = R' := by rw [e, ← Matrix.mul_assoc, q, Matrix.one_mul]

/-- Step 2. Each vector of the construction depends continuously on an invertible matrix: it is made
by finitely many sums, products and divisions by lengths that are not zero. -/
lemma gs_cont {M : Matrix (Fin n) (Fin n) ℂ} (h : IsUnit M) (j : Fin n) :
    ContinuousAt (fun B : Matrix (Fin n) (Fin n) ℂ => gramSchmidt ℂ (cols B) j) M := by
  have col (j : Fin n) : Continuous fun B : Matrix (Fin n) (Fin n) ℂ => cols B j :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => continuous_id.matrix_elem i j)
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    have e : (fun B : Matrix (Fin n) (Fin n) ℂ => gramSchmidt ℂ (cols B) j) = fun B =>
        cols B j - ∑ i ∈ Finset.Iio j, (inner ℂ (gramSchmidt ℂ (cols B) i) (cols B j) /
          (‖gramSchmidt ℂ (cols B) i‖ : ℂ) ^ 2) • gramSchmidt ℂ (cols B) i := by
      ext1 B
      rw [eq_sub_iff_add_eq]
      exact (gramSchmidt_def'' ℂ (cols B) j).symm
    rw [e]
    have term (i) (hi : i ∈ Finset.Iio j) : ContinuousAt (fun B : Matrix (Fin n) (Fin n) ℂ =>
        (inner ℂ (gramSchmidt ℂ (cols B) i) (cols B j) /
          (‖gramSchmidt ℂ (cols B) i‖ : ℂ) ^ 2) • gramSchmidt ℂ (cols B) i) M := by
      have c := ih i (Finset.mem_Iio.mp hi)
      have top : ContinuousAt (fun B : Matrix (Fin n) (Fin n) ℂ =>
          inner ℂ (gramSchmidt ℂ (cols B) i) (cols B j)) M := Filter.Tendsto.inner c (col j).continuousAt
      have len : ContinuousAt (fun B : Matrix (Fin n) (Fin n) ℂ =>
          (‖gramSchmidt ℂ (cols B) i‖ : ℂ) ^ 2) M :=
        (Complex.continuous_ofReal.continuousAt.comp c.norm).pow 2
      have ne : (‖gramSchmidt ℂ (cols M) i‖ : ℂ) ^ 2 ≠ 0 := by
        have := gramSchmidt_ne_zero (𝕜 := ℂ) i (cols_li h)
        simpa using this
      exact (top.div len ne).smul c
    have sum : ContinuousAt (fun B : Matrix (Fin n) (Fin n) ℂ => ∑ i ∈ Finset.Iio j,
        (inner ℂ (gramSchmidt ℂ (cols B) i) (cols B j) /
          (‖gramSchmidt ℂ (cols B) i‖ : ℂ) ^ 2) • gramSchmidt ℂ (cols B) i) M :=
      tendsto_finsetSum _ term
    exact (col j).continuousAt.sub sum

lemma qf_cont {M : Matrix (Fin n) (Fin n) ℂ} (h : IsUnit M) : ContinuousAt qf M := by
  refine continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => ?_
  have c := gs_cont h j
  have ne := gramSchmidt_ne_zero (𝕜 := ℂ) j (cols_li h)
  have g : ContinuousAt (fun B : Matrix (Fin n) (Fin n) ℂ => gramSchmidtNormed ℂ (cols B) j) M := by
    unfold gramSchmidtNormed
    exact ((Complex.continuous_ofReal.continuousAt.comp c.norm).inv₀ (by simpa using ne)).smul c
  exact ((PiLp.continuous_apply 2 (fun _ : Fin n => ℂ) i).continuousAt.comp g)

/-- Step 2. If `M_k → 1` then both factors tend to `1`. -/
lemma tendsto_factors {M : ℕ → Matrix (Fin n) (Fin n) ℂ} (h : Tendsto M atTop (𝓝 1)) :
    Tendsto (fun k => qf (M k)) atTop (𝓝 1) ∧ Tendsto (fun k => rf (M k)) atTop (𝓝 1) := by
  have one : qf (1 : Matrix (Fin n) (Fin n) ℂ) = 1 :=
    (unique (qf_unit isUnit_one) unit_one (rf_pos isUnit_one) pos_one
      ((factor isUnit_one).symm.trans (Matrix.mul_one 1).symm)).1
  have q : Tendsto (fun k => qf (M k)) atTop (𝓝 1) := by
    have := (qf_cont (n := n) isUnit_one).tendsto.comp h
    rwa [one] at this
  refine ⟨q, ?_⟩
  have := (((continuous_id.matrix_conjTranspose).tendsto (1 : Matrix (Fin n) (Fin n) ℂ)).comp q).mul h
  simpa [rf] using this

end Arche.Lessons.MissingAlgebra.Linear.QRFactors

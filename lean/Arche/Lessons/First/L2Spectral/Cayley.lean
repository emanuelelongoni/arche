import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! Cayley's transform: `Q = (I - A)(I + A)⁻¹` for a real antisymmetric matrix `A`. -/

namespace Arche.Lessons.First.L2Spectral.Cayley
open Matrix
variable {m : Type*} [Fintype m] [DecidableEq m]

/-- `-1` is an eigenvalue of `Q`. -/
def HasMinusOne (Q : Matrix m m ℝ) : Prop := ∃ x : m → ℝ, x ≠ 0 ∧ Q *ᵥ x = (-1 : ℝ) • x

/-- The fraction `(I - X)(I + X)⁻¹`. -/
noncomputable def cay (X : Matrix m m ℝ) : Matrix m m ℝ := (1 - X) * (1 + X)⁻¹

omit [DecidableEq m] in
/-- Step 1: the transpose moves to the other side, so `⟨Ax, x⟩ = -⟨Ax, x⟩`. -/
lemma self_zero {A : Matrix m m ℝ} (h : Aᵀ = -A) (x : m → ℝ) : (A *ᵥ x) ⬝ᵥ x = 0 := by
  have e : (A *ᵥ x) ⬝ᵥ x = -((A *ᵥ x) ⬝ᵥ x) := by
    calc (A *ᵥ x) ⬝ᵥ x = x ⬝ᵥ (Aᵀ *ᵥ x) := by
          rw [mulVec_transpose, dotProduct_comm x, ← dotProduct_mulVec, dotProduct_comm]
      _ = -(x ⬝ᵥ (A *ᵥ x)) := by rw [h, neg_mulVec, dotProduct_neg]
      _ = -((A *ᵥ x) ⬝ᵥ x) := by rw [dotProduct_comm]
  linarith

/-- A square matrix with trivial kernel is invertible. -/
lemma unit_of_kernel {M : Matrix m m ℝ} (h : ∀ x, M *ᵥ x = 0 → x = 0) : IsUnit M := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv, hv'⟩ := exists_mulVec_eq_zero_iff.mpr h0
  exact hv (h v hv')

/-- Step 1: if `(I + A)x = 0`, then `0 = ⟨x + Ax, x⟩ = ‖x‖²`. -/
lemma unit_add {A : Matrix m m ℝ} (h : Aᵀ = -A) : IsUnit (1 + A) := by
  refine unit_of_kernel fun x hx => ?_
  have e : (x + A *ᵥ x) ⬝ᵥ x = 0 := by
    rw [← one_mulVec x, mulVec_mulVec, mul_one, ← add_mulVec, one_mulVec, hx, zero_dotProduct]
  rw [add_dotProduct, self_zero h, add_zero] at e
  exact dotProduct_self_eq_zero.mp e

lemma unit_sub {A : Matrix m m ℝ} (h : Aᵀ = -A) : IsUnit (1 - A) := by
  rw [sub_eq_add_neg]
  exact unit_add (by rw [transpose_neg, h])

lemma inv_mul' {M : Matrix m m ℝ} (h : IsUnit M) : M⁻¹ * M = 1 :=
  nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp h)
lemma mul_inv' {M : Matrix m m ℝ} (h : IsUnit M) : M * M⁻¹ = 1 :=
  mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp h)

/-- Step 2: `QᵀQ = (I - A)⁻¹(I + A)(I - A)(I + A)⁻¹ = I`. -/
lemma orthogonal {A : Matrix m m ℝ} (h : Aᵀ = -A) : (cay A)ᵀ * cay A = 1 := by
  have t1 : (1 - A)ᵀ = 1 + A := by rw [transpose_sub, transpose_one, h, sub_neg_eq_add]
  have t2 : (1 + A)ᵀ = 1 - A := by rw [transpose_add, transpose_one, h, sub_eq_add_neg]
  have c : (1 + A) * (1 - A) = (1 - A) * (1 + A) := by noncomm_ring
  calc (cay A)ᵀ * cay A = (1 - A)⁻¹ * ((1 + A) * (1 - A)) * (1 + A)⁻¹ := by
        rw [cay, transpose_mul, transpose_nonsing_inv, t1, t2]; simp only [Matrix.mul_assoc]
    _ = ((1 - A)⁻¹ * (1 - A)) * ((1 + A) * (1 + A)⁻¹) := by rw [c]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [inv_mul' (unit_sub h), mul_inv' (unit_add h), mul_one]

/-- Step 2: a matrix and its transpose have the same determinant. -/
lemma det_one {A : Matrix m m ℝ} (h : Aᵀ = -A) : (cay A).det = 1 := by
  have e : (1 - A).det = (1 + A).det := by
    rw [← det_transpose, transpose_sub, transpose_one, h, sub_neg_eq_add]
  rw [cay, det_mul, e, ← det_mul, mul_inv' (unit_add h), Matrix.det_one]

/-- Step 2: with `x = (I + A)y` the equation `Qx = -x` gives `2y = 0`. -/
lemma no_minus_one {A : Matrix m m ℝ} (h : Aᵀ = -A) : ¬ HasMinusOne (cay A) := by
  rintro ⟨x, hx, e⟩
  obtain ⟨y, rfl⟩ : ∃ y, x = (1 + A) *ᵥ y :=
    ⟨(1 + A)⁻¹ *ᵥ x, by rw [mulVec_mulVec, mul_inv' (unit_add h), one_mulVec]⟩
  rw [mulVec_mulVec, cay, Matrix.mul_assoc, inv_mul' (unit_add h), mul_one, sub_mulVec,
    add_mulVec, one_mulVec] at e
  have y0 : y = 0 := by
    funext i
    have := congrFun e i
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at this
    simp only [Pi.zero_apply]
    linarith
  exact hx (by rw [y0, mulVec_zero])

/-- Step 3: `I + Q` is invertible. -/
lemma unit_one_add {Q : Matrix m m ℝ} (h : ¬ HasMinusOne Q) : IsUnit (1 + Q) := by
  refine unit_of_kernel fun x hx => by_contra fun h0 => h ⟨x, h0, ?_⟩
  rw [add_mulVec, one_mulVec] at hx
  rw [neg_one_smul]
  exact eq_neg_of_add_eq_zero_right hx

/-- Step 3: from `Q = (I - A)(I + A)⁻¹` follows `(I + Q)A = I - Q`, so `A` is determined. -/
lemma determined {Q A : Matrix m m ℝ} (h : Aᵀ = -A) (hQ : ¬ HasMinusOne Q) (e : Q = cay A) :
    A = (1 + Q)⁻¹ * (1 - Q) := by
  have e1 : Q + Q * A = 1 - A := by
    calc Q + Q * A = Q * (1 + A) := by rw [mul_add, mul_one]
      _ = 1 - A := by rw [e, cay, Matrix.mul_assoc, inv_mul' (unit_add h), mul_one]
  have e2 : (1 + Q) * A = 1 - Q := by
    rw [add_mul, one_mul, eq_sub_iff_add_eq, add_assoc, add_comm (Q * A), e1, add_sub_cancel]
  rw [← e2, ← Matrix.mul_assoc, inv_mul' (unit_one_add hQ), one_mul]

/-- Step 3: the matrix defined by the formula is antisymmetric and gives `Q`. -/
lemma way_back {Q : Matrix m m ℝ} (o : Qᵀ * Q = 1) (hQ : ¬ HasMinusOne Q) :
    ((1 + Q)⁻¹ * (1 - Q))ᵀ = -((1 + Q)⁻¹ * (1 - Q)) ∧ cay ((1 + Q)⁻¹ * (1 - Q)) = Q := by
  have u := unit_one_add hQ
  have o' : Q * Qᵀ = 1 := mul_eq_one_comm.mp o
  -- all matrices built from `Q` commute
  have c : (1 + Q)⁻¹ * (1 - Q) = (1 - Q) * (1 + Q)⁻¹ := by
    have c0 : (1 + Q) * (1 - Q) = (1 - Q) * (1 + Q) := by noncomm_ring
    calc (1 + Q)⁻¹ * (1 - Q) = (1 + Q)⁻¹ * ((1 - Q) * (1 + Q)) * (1 + Q)⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc (1 - Q), mul_inv' u, mul_one]
      _ = (1 - Q) * (1 + Q)⁻¹ := by rw [← c0, ← Matrix.mul_assoc, inv_mul' u, one_mul]
  constructor
  · -- `Q⁻¹(I + Q) = I + Q⁻¹`, so `(I + Q⁻¹)⁻¹ Q⁻¹ = (Q + I)⁻¹`
    have t : Q * (1 + Qᵀ) = 1 + Q := by rw [mul_add, o', mul_one, add_comm]
    have uT : IsUnit (1 + Qᵀ) := by
      have := (isUnit_transpose (1 + Q)).mpr u
      rwa [transpose_add, transpose_one] at this
    have i : (1 + Qᵀ)⁻¹ * Qᵀ = (1 + Q)⁻¹ := by
      rw [← t, Matrix.mul_inv_rev, inv_eq_left_inv o]
    have cT : (1 - Qᵀ) * (1 + Qᵀ)⁻¹ = (1 + Qᵀ)⁻¹ * (1 - Qᵀ) := by
      have := congrArg transpose c
      simpa only [transpose_mul, transpose_nonsing_inv, transpose_add, transpose_sub,
        transpose_one] using this
    calc ((1 + Q)⁻¹ * (1 - Q))ᵀ = (1 - Qᵀ) * (1 + Qᵀ)⁻¹ := by
          simp only [transpose_mul, transpose_nonsing_inv, transpose_add, transpose_sub,
            transpose_one]
      _ = (1 + Qᵀ)⁻¹ * (Qᵀ * Q) * (1 - Qᵀ) := by rw [cT, o, mul_one]
      _ = ((1 + Qᵀ)⁻¹ * Qᵀ) * (Q * (1 - Qᵀ)) := by simp only [Matrix.mul_assoc]
      _ = (1 + Q)⁻¹ * (Q - 1) := by rw [i, mul_sub, o', mul_one]
      _ = -((1 + Q)⁻¹ * (1 - Q)) := by rw [← Matrix.mul_neg, neg_sub]
  · have p : 1 + (1 + Q)⁻¹ * (1 - Q) = (2 : ℝ) • (1 + Q)⁻¹ := by
      calc 1 + (1 + Q)⁻¹ * (1 - Q) = (1 + Q)⁻¹ * ((1 + Q) + (1 - Q)) := by
            rw [mul_add, inv_mul' u]
        _ = (1 + Q)⁻¹ * ((2 : ℝ) • 1) := by congr 1; rw [two_smul]; abel
        _ = _ := by rw [Matrix.mul_smul, mul_one]
    have q : 1 - (1 + Q)⁻¹ * (1 - Q) = (2 : ℝ) • ((1 + Q)⁻¹ * Q) := by
      calc 1 - (1 + Q)⁻¹ * (1 - Q) = (1 + Q)⁻¹ * ((1 + Q) - (1 - Q)) := by
            rw [mul_sub ((1 + Q)⁻¹) (1 + Q), inv_mul' u]
        _ = (1 + Q)⁻¹ * ((2 : ℝ) • Q) := by congr 1; rw [two_smul]; abel
        _ = _ := by rw [Matrix.mul_smul]
    have pinv : ((2 : ℝ) • (1 + Q)⁻¹)⁻¹ = (2⁻¹ : ℝ) • (1 + Q) := by
      apply inv_eq_left_inv
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv' u]
      norm_num
    have cQ : Q * (1 + Q) = (1 + Q) * Q := by noncomm_ring
    rw [cay, p, q, pinv, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc, cQ,
      ← Matrix.mul_assoc, inv_mul' u, one_mul]
    norm_num

/-- Step 4: the matrix for `n = 2`. -/
lemma plane (t : ℝ) : cay !![0, -t; t, 0] =
    (1 / (1 + t ^ 2)) • !![1 - t ^ 2, 2 * t; -(2 * t), 1 - t ^ 2] := by
  have h : (1 + t ^ 2) ≠ 0 := by positivity
  have s : (1 : Matrix (Fin 2) (Fin 2) ℝ) - !![0, -t; t, 0] = !![1, t; -t, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have i : (1 + !![0, -t; t, 0] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ =
      (1 / (1 + t ^ 2)) • !![1, t; -t, 1] := by
    apply inv_eq_left_inv
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp; ring
  rw [cay, i, s, Matrix.mul_smul]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- x.lin.spectral.cayley.solution: parts (a), (b), (c) for every finite index set, and (d). -/
theorem cayley :
    (∀ A : Matrix m m ℝ, Aᵀ = -A →
      -- (a)
      ((∀ x : m → ℝ, (A *ᵥ x) ⬝ᵥ x = 0) ∧ IsUnit (1 + A)) ∧
      -- (b)
      ((1 - A) * (1 + A)⁻¹)ᵀ * ((1 - A) * (1 + A)⁻¹) = 1 ∧
      ((1 - A) * (1 + A)⁻¹).det = 1 ∧ ¬ HasMinusOne ((1 - A) * (1 + A)⁻¹)) ∧
    -- (c)
    (∀ Q : Matrix m m ℝ, Qᵀ * Q = 1 → ¬ HasMinusOne Q →
      (∃! A : Matrix m m ℝ, Aᵀ = -A ∧ Q = (1 - A) * (1 + A)⁻¹) ∧
      ∀ A : Matrix m m ℝ, Aᵀ = -A → Q = (1 - A) * (1 + A)⁻¹ → A = (1 + Q)⁻¹ * (1 - Q)) ∧
    -- (d)
    (∀ A : Matrix (Fin 2) (Fin 2) ℝ, Aᵀ = -A ↔ ∃ t : ℝ, A = !![0, -t; t, 0]) ∧
    (∀ t : ℝ, (1 - !![0, -t; t, 0]) * (1 + !![0, -t; t, 0])⁻¹ =
      (1 / (1 + t ^ 2)) • !![1 - t ^ 2, 2 * t; -(2 * t), 1 - t ^ 2]) ∧
    (∀ t : ℚ, ∃ R : Matrix (Fin 2) (Fin 2) ℚ, cay !![0, -(t : ℝ); (t : ℝ), 0] = R.map (↑)) ∧
    ((1 - !![0, -(1 / 2); 1 / 2, 0]) * (1 + !![0, -(1 / 2); 1 / 2, 0])⁻¹ =
        (!![3 / 5, 4 / 5; -(4 / 5), 3 / 5] : Matrix (Fin 2) (Fin 2) ℝ) ∧
      (!![3 / 5, 4 / 5; -(4 / 5), 3 / 5] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *
        !![3 / 5, 4 / 5; -(4 / 5), 3 / 5] = 1) := by
  have anti (t : ℝ) : (!![0, -t; t, 0] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ = -!![0, -t; t, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have half : cay !![0, -(1 / 2); 1 / 2, 0] =
      (!![3 / 5, 4 / 5; -(4 / 5), 3 / 5] : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [plane]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num
  refine ⟨fun A h => ⟨⟨self_zero h, unit_add h⟩, orthogonal h, det_one h, no_minus_one h⟩,
    fun Q o hQ => ⟨⟨_, ⟨(way_back o hQ).1, (way_back o hQ).2.symm⟩,
      fun A h => determined h.1 hQ h.2⟩, fun A h e => determined h hQ e⟩,
    fun A => ⟨fun h => ⟨A 1 0, ?_⟩, ?_⟩, plane, fun t => ?_, half, ?_⟩
  · -- an antisymmetric matrix has zeros on the diagonal
    have e (i j) : A j i = -A i j := congrFun (congrFun h i) j
    ext i j
    fin_cases i <;> fin_cases j
    · simpa using (by linarith [e 0 0] : A 0 0 = 0)
    · simpa using e 1 0
    · simp
    · simpa using (by linarith [e 1 1] : A 1 1 = 0)
  · rintro ⟨t, rfl⟩; exact anti t
  · refine ⟨(1 / (1 + t ^ 2)) • !![1 - t ^ 2, 2 * t; -(2 * t), 1 - t ^ 2], ?_⟩
    rw [plane]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  · rw [← half]; exact orthogonal (anti _)

end Arche.Lessons.First.L2Spectral.Cayley

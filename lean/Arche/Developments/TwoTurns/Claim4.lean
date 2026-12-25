import Arche.Lessons.Linear.EulerRotation

set_option autoImplicit false

namespace Arche.Developments.TwoTurns.Claim4

open Matrix Arche.Lessons.Linear.EulerRotation

/-!
Certificate for the claim `m4` of `dev.lin.spectral.orthogonal.two-turns`: half turns of space.
The product `⟨v, w⟩` is `v ⬝ᵥ w`, and a vector `u` is a unit vector if `u ⬝ᵥ u = 1`. That every
rotation has an axis is taken from `Arche.Lessons.Linear.EulerRotation`.
-/

/-- The matrix of the half turn about the line of the unit vector `u`: `v ↦ 2 ⟨v, u⟩ u - v`. -/
def H (u : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ := (2 : ℝ) • vecMulVec u u - 1

/-- The formula for the half turn. -/
theorem H_mulVec (u v : Fin 3 → ℝ) : H u *ᵥ v = (2 * (v ⬝ᵥ u)) • u - v := by
  ext i
  simp only [H, sub_mulVec, smul_mulVec, one_mulVec, vecMulVec_mulVec, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
    dotProduct_comm u v]
  ring

/-- Two matrices that do the same with every vector are equal. -/
theorem ext_mulVec {A B : Matrix (Fin 3) (Fin 3) ℝ} (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B :=
  Matrix.mulVec_injective (funext h)

/-- A half turn done twice is the identity. -/
theorem H_mul_self {u : Fin 3 → ℝ} (hu : u ⬝ᵥ u = 1) : H u * H u = 1 := by
  refine ext_mulVec fun v => ?_
  simp only [← mulVec_mulVec, one_mulVec, H_mulVec, sub_dotProduct, smul_dotProduct,
    hu, smul_eq_mul]
  module

/-- The matrix of a half turn is symmetric. -/
theorem H_transpose (u : Fin 3 → ℝ) : (H u)ᵀ = H u := by
  simp [H, transpose_vecMulVec]

/-- A half turn is orthogonal and has the determinant 1. -/
theorem H_mem {u : Fin 3 → ℝ} (hu : u ⬝ᵥ u = 1) : H u ∈ specialOrthogonalGroup (Fin 3) ℝ := by
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · rw [H_transpose, H_mul_self hu]
  · simp only [dotProduct, Fin.sum_univ_three] at hu
    simp [H, det_fin_three, vecMulVec_apply]
    linear_combination 2 * hu

/-- An orthogonal matrix `P` carries the half turn about `x` to the half turn about `P x`. -/
theorem H_conj {P : Matrix (Fin 3) (Fin 3) ℝ} (hP : P ∈ orthogonalGroup (Fin 3) ℝ)
    (x : Fin 3 → ℝ) : H (P *ᵥ x) * P = P * H x := by
  have h := (mem_orthogonalGroup_iff' _ _).1 hP
  have h' : Pᵀ * P = 1 := h
  refine ext_mulVec fun v => ?_
  have e : (P *ᵥ v) ⬝ᵥ (P *ᵥ x) = v ⬝ᵥ x := by
    rw [dotProduct_mulVec, vecMul_mulVec, h', vecMul_one]
  simp only [← mulVec_mulVec, H_mulVec, e, mulVec_sub, mulVec_smul]

/-- An orthogonal matrix keeps the product of a vector with itself. -/
theorem unit_mulVec {P : Matrix (Fin 3) (Fin 3) ℝ} (hP : P ∈ orthogonalGroup (Fin 3) ℝ)
    (x : Fin 3 → ℝ) : (P *ᵥ x) ⬝ᵥ (P *ᵥ x) = x ⬝ᵥ x := by
  have h' : Pᵀ * P = 1 := (mem_orthogonalGroup_iff' _ _).1 hP
  rw [dotProduct_mulVec, vecMul_mulVec, h', vecMul_one]

/-- The turn by `t` about the first axis is made of two half turns. -/
theorem rot_eq (t : ℝ) :
    H ![0, Real.cos (t / 2), Real.sin (t / 2)] * H ![0, 1, 0] = rot t := by
  have h := Real.sin_sq_add_cos_sq (t / 2)
  have hc : Real.cos t = 2 * Real.cos (t / 2) ^ 2 - 1 := by
    rw [← Real.cos_two_mul]; congr 1; ring
  have hs : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
    rw [← Real.sin_two_mul]; congr 1; ring
  ext i j
  rw [rot, hc, hs]
  fin_cases i <;> fin_cases j <;>
    simp [H, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] <;>
    first | ring1 | linear_combination (-2) * h

/-- Every rotation of space is a product of two half turns. -/
theorem exists_half_turns {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A ∈ specialOrthogonalGroup (Fin 3) ℝ) :
    ∃ u w : Fin 3 → ℝ, u ⬝ᵥ u = 1 ∧ w ⬝ᵥ w = 1 ∧ A = H w * H u := by
  obtain ⟨⟨n, hn, hAn⟩, all⟩ := eulerRotation A hA
  obtain ⟨⟨P, hP, hPn⟩, -, -, t, -, -, -, frames⟩ := all n hn hAn
  have hAP : A * P = P * rot t := (frames P hP hPn).1
  have hPo : P ∈ orthogonalGroup (Fin 3) ℝ := (mem_specialOrthogonalGroup_iff.1 hP).1
  have hPP : P * Pᵀ = 1 := (mem_orthogonalGroup_iff _ _).1 hPo
  refine ⟨P *ᵥ ![0, 1, 0], P *ᵥ ![0, Real.cos (t / 2), Real.sin (t / 2)], ?_, ?_, ?_⟩
  · rw [unit_mulVec hPo]; simp [dotProduct, Fin.sum_univ_three]
  · rw [unit_mulVec hPo]
    have h := Real.sin_sq_add_cos_sq (t / 2)
    simp [dotProduct, Fin.sum_univ_three]
    linarith
  · have e : H (P *ᵥ ![0, Real.cos (t / 2), Real.sin (t / 2)]) * H (P *ᵥ ![0, 1, 0]) * P
        = A * P := by
      rw [mul_assoc, H_conj hPo, ← mul_assoc, H_conj hPo, mul_assoc, rot_eq, hAP]
    have := congrArg (· * Pᵀ) e
    simpa only [mul_assoc, hPP, mul_one] using this.symm

/-- The half turns about `u` and `w` commute exactly if the lines are equal or perpendicular. -/
theorem commute_iff {u w : Fin 3 → ℝ} (hu : u ⬝ᵥ u = 1) (hw : w ⬝ᵥ w = 1) :
    H w * H u = H u * H w ↔ w = u ∨ w = -u ∨ u ⬝ᵥ w = 0 := by
  constructor
  · intro h
    have e := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M *ᵥ u) h
    simp only [← mulVec_mulVec, H_mulVec, sub_dotProduct, smul_dotProduct, hu, smul_eq_mul,
      dotProduct_comm w u] at e
    by_cases hc : u ⬝ᵥ w = 0
    · exact Or.inr (Or.inr hc)
    · -- `w` is `⟨u, w⟩ u`
      have e' : w = (u ⬝ᵥ w) • u := by
        ext i
        have ei := congrFun e i
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at ei ⊢
        have : (u ⬝ᵥ w) * (w i - (u ⬝ᵥ w) * u i) = 0 := by linear_combination ei / 4
        exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hc)
      have sq : (u ⬝ᵥ w) * (u ⬝ᵥ w) = 1 := by
        have := hw
        rw [e', smul_dotProduct, dotProduct_smul, hu] at this
        simpa using this
      rcases mul_self_eq_one_iff.1 sq with h1 | h1
      · left; rw [e', h1, one_smul]
      · right; left; rw [e', h1, neg_one_smul]
  · have hneg : H (-u) = H u := by simp [H, vecMulVec_neg, neg_vecMulVec]
    rintro (rfl | rfl | h)
    · rfl
    · rw [hneg]
    · refine ext_mulVec fun v => ?_
      have h' : w ⬝ᵥ u = 0 := by rw [dotProduct_comm, h]
      simp only [← mulVec_mulVec, H_mulVec, sub_dotProduct, smul_dotProduct, h, h',
        smul_eq_mul]
      module

/-- The claim `m4`. -/
theorem certificate :
    -- the half turn about the line of a unit vector `u`
    (∀ u : Fin 3 → ℝ, u ⬝ᵥ u = 1 →
      (∀ v, H u *ᵥ v = (2 * (v ⬝ᵥ u)) • u - v) ∧ H u *ᵥ u = u ∧
      (∀ v, v ⬝ᵥ u = 0 → H u *ᵥ v = -v) ∧ H u ∈ specialOrthogonalGroup (Fin 3) ℝ) ∧
    -- two half turns, first about `u` and then about `w`
    (∀ u w : Fin 3 → ℝ, u ⬝ᵥ u = 1 → w ⬝ᵥ w = 1 →
      (∀ n, n ⬝ᵥ u = 0 → n ⬝ᵥ w = 0 → (H w * H u) *ᵥ n = n) ∧
      (∀ a : ℝ, Real.cos a = u ⬝ᵥ w → (H w * H u).trace = 1 + 2 * Real.cos (2 * a)) ∧
      (H w * H u = H u * H w ↔ w = u ∨ w = -u ∨ u ⬝ᵥ w = 0)) ∧
    -- every orthogonal matrix with determinant 1 is a product of two half turns
    (∀ A ∈ specialOrthogonalGroup (Fin 3) ℝ,
      ∃ u w : Fin 3 → ℝ, u ⬝ᵥ u = 1 ∧ w ⬝ᵥ w = 1 ∧ A = H w * H u) ∧
    -- the half turns about the coordinate axes: the product of two different ones is the third
    (∀ i j k : Fin 3, i ≠ j → k ≠ i → k ≠ j →
      H (Pi.single i 1) * H (Pi.single j 1) = H (Pi.single k 1)) := by
  refine ⟨fun u hu => ⟨H_mulVec u, ?_, ?_, H_mem hu⟩, fun u w hu hw => ⟨?_, ?_, commute_iff hu hw⟩,
    fun A hA => exists_half_turns hA, ?_⟩
  · rw [H_mulVec, hu]; module
  · intro v hv
    rw [H_mulVec, hv]; simp
  · intro n h1 h2
    rw [← mulVec_mulVec, H_mulVec u, h1, H_mulVec w]
    simp [h2]
  · intro a ha
    rw [Real.cos_two_mul, ha]
    simp only [dotProduct, Fin.sum_univ_three] at hu hw ⊢
    simp [H, trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three, vecMulVec_apply,
      Matrix.one_apply]
    linear_combination (-2) * hu - 2 * hw
  · intro i j k hij hki hkj
    ext a b
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hij hki hkj <;>
      fin_cases a <;> fin_cases b <;>
      simp [H, Matrix.mul_apply, Fin.sum_univ_three, vecMulVec_apply, Matrix.one_apply] <;>
      norm_num

end Arche.Developments.TwoTurns.Claim4

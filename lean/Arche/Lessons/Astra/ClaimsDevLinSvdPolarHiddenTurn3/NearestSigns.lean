import Arche.Lessons.Astra.ClaimsDevLinSvdPolarHiddenTurn3.Diagonal

namespace Arche.Lessons.Astra.ClaimsDevLinSvdPolarHiddenTurn3.NearestSigns

open Matrix Arche.Lessons.Astra.ClaimsDevLinSvdPolarHiddenTurn1.Nearest
noncomputable section

abbrev M := Mat (Fin 2)
def errors (A : M) (d : ℝ) : Set ℝ :=
  {x | ∃ Q : M, Qᵀ * Q = 1 ∧ Q.det = d ∧ cost (A - Q) = x}

lemma product (U V : M) (hu : Uᵀ * U = 1) (hv : Vᵀ * V = 1) :
    (U * V)ᵀ * (U * V) = 1 := by
  rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hu, Matrix.one_mul, hv]

lemma changeBasis (X U V : M) (hu : Uᵀ * U = 1) (hv : Vᵀ * V = 1) :
    cost (Uᵀ * X * V) = cost X := by
  have tr (Y : M) : cost Yᵀ = cost Y := by
    unfold cost
    simp only [transpose_apply]
    rw [Finset.sum_comm]
  rw [rotate _ _ hv, ← tr (Uᵀ * X), transpose_mul, transpose_transpose, rotate _ _ hu, tr]

lemma sign_sq (U : M) (hu : Uᵀ * U = 1) : U.det * U.det = 1 := by
  simpa only [det_mul, det_transpose, det_one] using congrArg Matrix.det hu

lemma minimum (A U V : M) (a b t : ℝ)
    (hu : Uᵀ * U = 1) (hv : Vᵀ * V = 1)
    (ha : Uᵀ * A * V = !![a, 0; 0, b])
    (h : b ≤ a) (hb : 0 ≤ b) (ht : t = 1 ∨ t = -1) :
    IsLeast (errors A (U.det * V.det * t)) ((a - 1)^2 + (b - t)^2) := by
  have hvt : (Vᵀ)ᵀ * Vᵀ = 1 := by rw [transpose_transpose]; exact mul_eq_one_comm.mp hv
  have hut : (Uᵀ)ᵀ * Uᵀ = 1 := by rw [transpose_transpose]; exact mul_eq_one_comm.mp hu
  have calcCost (Q : M) : cost (A - Q) = cost ((!![a, 0; 0, b] : M) - Uᵀ * Q * V) := by
    rw [← changeBasis (A - Q) U V hu hv, Matrix.mul_sub, Matrix.sub_mul, ha]
  constructor
  · let T : M := !![1, 0; 0, t]
    have ho : Tᵀ * T = 1 := by
      ext i j
      rcases ht with rfl | rfl <;> fin_cases i <;> fin_cases j <;>
        norm_num [T, Matrix.mul_apply, Fin.sum_univ_two]
    refine ⟨U * T * Vᵀ, product _ _ (product _ _ hu ho) hvt, ?_, ?_⟩
    · rw [det_mul, det_mul, det_transpose, show T.det = t by simp [T, det_fin_two]]
      ring
    · rw [calcCost, ← Matrix.mul_assoc Uᵀ, ← Matrix.mul_assoc Uᵀ, hu,
        Matrix.one_mul, Matrix.mul_assoc T, hv, Matrix.mul_one]
      simp [cost, Fin.sum_univ_two, T]
  · rintro _ ⟨Q,hq,hd,rfl⟩
    rw [calcCost]
    apply Diagonal.bound a b t h hb ht _ (product _ _ (product _ _ hut hq) hv)
    rw [det_mul, det_mul, det_transpose, hd]
    calc
      _ = (U.det * U.det) * (V.det * V.det) * t := by ring
      _ = t := by rw [sign_sq U hu, sign_sq V hv, one_mul, one_mul]

/-- The orthogonal changes of basis exhibit the two ordered singular values.
The first determinant sign agrees with det A whenever det A is nonzero. -/
theorem certificate (A U V : M) (a b : ℝ)
    (hu : Uᵀ * U = 1) (hv : Vᵀ * V = 1)
    (ha : Uᵀ * A * V = !![a, 0; 0, b]) (h : b ≤ a) (hb : 0 ≤ b) :
    ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ (A.det ≠ 0 → 0 < e * A.det) ∧
      IsLeast (errors A e) ((a - 1)^2 + (b - 1)^2) ∧
      IsLeast (errors A (-e)) ((a - 1)^2 + (b + 1)^2) ∧
      (A.det = 0 → (a - 1)^2 + (b - 1)^2 = (a - 1)^2 + (b + 1)^2) := by
  let e := U.det * V.det
  have es : e * e = 1 := by
    unfold e
    rw [mul_mul_mul_comm, sign_sq U hu, sign_sq V hv, one_mul]
  have ep : e = 1 ∨ e = -1 := by
    have z : (e - 1) * (e + 1) = 0 := by nlinarith
    simpa [sub_eq_zero, add_eq_zero_iff_eq_neg] using mul_eq_zero.mp z
  have eq : e * A.det = a * b := by
    have k := congrArg Matrix.det ha
    rw [det_mul, det_mul, det_transpose, det_fin_two (!![a, 0; 0, b] : M)] at k
    simp at k
    unfold e
    linear_combination k
  refine ⟨e, ep, ?_, ?_, ?_, ?_⟩
  · intro hn
    exact lt_of_le_of_ne (eq.symm ▸ mul_nonneg (hb.trans h) hb : 0 ≤ e * A.det)
      (mul_ne_zero (show e ≠ 0 by intro z; rw [z] at es; norm_num at es) hn).symm
  · simpa [e] using minimum A U V a b 1 hu hv ha h hb (Or.inl rfl)
  · simpa [e] using minimum A U V a b (-1) hu hv ha h hb (Or.inr rfl)
  · intro hz
    rw [hz, mul_zero] at eq
    have bz : b = 0 := by nlinarith
    rw [bz]
    ring

end
end Arche.Lessons.Astra.ClaimsDevLinSvdPolarHiddenTurn3.NearestSigns

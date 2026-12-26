import Arche.Lessons.Next.N14Fixed.Eigenvalues

/-! # A population that eats last year's food -/

namespace Arche.Lessons.Next.N14Fixed.LastYearsFood

open Arche.Lessons.Next.N14Fixed.Shared Arche.Lessons.Next.N14Fixed.FittingNorm
open Arche.Lessons.Next.N14Fixed.Eigenvalues

/-- One step: `(x, y)` goes to `(y, a y (1 - x))`. -/
def F (a : ℝ) (z : Fin 2 → ℝ) : Fin 2 → ℝ := ![z 1, a * z 1 * (1 - z 0)]

/-- The matrix of partial derivatives of `F` at `z`. -/
def J (a : ℝ) (z : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -(a * z 1), a * (1 - z 0)]

/-- The positive resting state `(p, p)` with `p = 1 - 1/a`. -/
noncomputable def rest (a : ℝ) : Fin 2 → ℝ := ![1 - 1 / a, 1 - 1 / a]

/-- A real matrix as a continuous linear map of the plane. -/
noncomputable abbrev lin (M : Matrix (Fin 2) (Fin 2) ℝ) : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  LinearMap.toContinuousLinearMap M.mulVecLin

/-- `z` is an eigenvalue of the derivative of `F` at the point `w`. -/
def EigAt (a : ℝ) (w : Fin 2 → ℝ) (z : ℂ) : Prop :=
  Eig (lin (J a w) : (Fin 2 → ℝ) →ₗ[ℝ] _) z

/-- Step 1. -/
theorem fixed_iff {a : ℝ} (ha : 1 < a) (z : Fin 2 → ℝ) : F a z = z ↔ z = 0 ∨ z = rest a := by
  have ha0 : a ≠ 0 := by linarith
  constructor
  · intro h
    have h0 : z 1 = z 0 := by simpa [F] using congrFun h 0
    have h1 : a * z 1 * (1 - z 0) = z 1 := by simpa [F] using congrFun h 1
    rcases eq_or_ne (z 1) 0 with hy | hy
    · left; ext i; fin_cases i
      · exact h0.symm.trans hy
      · exact hy
    · right
      have h2 : 1 - z 0 = 1 / a := by
        rw [eq_div_iff ha0]
        apply mul_left_cancel₀ hy
        linarith
      ext i; fin_cases i
      · change z 0 = 1 - 1 / a; linarith
      · change z 1 = 1 - 1 / a; linarith
  · rintro (rfl | rfl) <;> ext i <;> fin_cases i <;> simp [F, rest]
    field_simp

theorem deriv_F (a : ℝ) (z : Fin 2 → ℝ) : HasFDerivAt (F a) (lin (J a z)) z := by
  rw [hasFDerivAt_pi']
  have hx : HasFDerivAt (fun z : Fin 2 → ℝ => z 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0) z :=
    hasFDerivAt_apply 0 z
  have hy : HasFDerivAt (fun z : Fin 2 → ℝ => z 1)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1) z :=
    hasFDerivAt_apply 1 z
  intro i
  fin_cases i
  · refine hy.congr_fderiv ?_
    ext v
    simp [J, dotProduct, Fin.sum_univ_two]
  · refine ((hy.const_mul a).mul (hx.const_sub 1)).congr_fderiv ?_
    ext v
    simp [J, dotProduct, Fin.sum_univ_two]
    ring

/-- The eigenvalues at `(0, 0)` are `0` and `a`. -/
theorem eig_zero (a : ℝ) (z : ℂ) : EigAt a 0 z ↔ z = 0 ∨ z = a := by
  refine (eig_two _ _).trans ?_
  simp only [J, Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one, Pi.zero_apply]
  push_cast
  rw [show z ^ 2 - (0 + a * (1 - 0)) * z + (0 * (a * (1 - 0)) - 1 * -(a * 0)) = z * (z - a) by ring,
    mul_eq_zero, sub_eq_zero]

/-- Step 3. -/
theorem J_rest {a : ℝ} (ha : 1 < a) : J a (rest a) = !![0, 1; -(a - 1), 1] := by
  have ha0 : a ≠ 0 := by linarith
  have h1 : a * (1 - 1 / a) = a - 1 := by field_simp
  have h2 : a * (1 - (1 - 1 / a)) = 1 := by field_simp; ring
  ext i j
  fin_cases i <;> fin_cases j
  · rfl
  · rfl
  · exact congrArg Neg.neg h1
  · exact h2

theorem eig_rest {a : ℝ} (ha : 1 < a) (z : ℂ) :
    EigAt a (rest a) z ↔ z ^ 2 - z + ((a : ℂ) - 1) = 0 := by
  refine (eig_two _ _).trans ?_
  rw [J_rest ha]
  simp [Matrix.trace_fin_two, Matrix.det_fin_two]

/-- Step 4. -/
theorem real_case {a : ℝ} (ha : 1 < a) (ha' : a ≤ 5 / 4) :
    (∀ z, EigAt a (rest a) z ↔
      z = ((1 + √(5 - 4 * a)) / 2 : ℝ) ∨ z = ((1 - √(5 - 4 * a)) / 2 : ℝ)) ∧
    (0 < (1 + √(5 - 4 * a)) / 2 ∧ (1 + √(5 - 4 * a)) / 2 < 1) ∧
    0 < (1 - √(5 - 4 * a)) / 2 ∧ (1 - √(5 - 4 * a)) / 2 < 1 := by
  have h0 := Real.sqrt_nonneg (5 - 4 * a)
  have h1 : √(5 - 4 * a) < 1 := by rw [Real.sqrt_lt' one_pos]; linarith
  have h2 := Real.sq_sqrt (show 0 ≤ 5 - 4 * a by linarith)
  refine ⟨fun z => ?_, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  rw [eig_rest ha, ← sub_eq_zero (b := (((1 + √(5 - 4 * a)) / 2 : ℝ) : ℂ)),
    ← sub_eq_zero (b := (((1 - √(5 - 4 * a)) / 2 : ℝ) : ℂ)), ← mul_eq_zero]
  have h3 : ((√(5 - 4 * a) : ℝ) : ℂ) ^ 2 = 5 - 4 * a := by exact_mod_cast h2
  refine Eq.congr ?_ rfl
  push_cast
  linear_combination (1 / 4 : ℂ) * h3

/-- Step 5: the zeros are not real, they are conjugate, and their absolute value is `√(a - 1)`. -/
theorem complex_case {a : ℝ} (ha : 5 / 4 < a) {z : ℂ} (hz : EigAt a (rest a) z) :
    z.im ≠ 0 ∧ ‖z‖ = √(a - 1) ∧ ∀ w, EigAt a (rest a) w ↔ w = z ∨ w = starRingEnd ℂ z := by
  have hz' := (eig_rest (by linarith) z).1 hz
  have h1 := congrArg Complex.re hz'
  have h2 := congrArg Complex.im hz'
  simp [pow_two] at h1 h2
  have hi : z.im ≠ 0 := fun h => by
    rw [h] at h1
    nlinarith [sq_nonneg (z.re - 1 / 2)]
  have hr : z.re = 1 / 2 := by
    apply mul_right_cancel₀ hi
    linarith
  -- the sum is `1`, and the product `a - 1` is the square of the absolute value
  have hsum : z + starRingEnd ℂ z = 1 := by
    rw [Complex.add_conj, hr]; norm_num
  have hsq : Complex.normSq z = a - 1 := by
    rw [Complex.normSq_apply]
    rw [hr] at h1 ⊢
    linarith
  have hprod : z * starRingEnd ℂ z = (a : ℂ) - 1 := by
    rw [Complex.mul_conj, hsq]; push_cast; rfl
  refine ⟨hi, by rw [Complex.norm_def, hsq], fun w => ?_⟩
  rw [eig_rest (by linarith), ← sub_eq_zero (b := z), ← sub_eq_zero (b := starRingEnd ℂ z),
    ← mul_eq_zero]
  refine Eq.congr ?_ rfl
  linear_combination w * hsum - hprod

/-- `x.top.fixed.last-years-food.solution`: parts (a), (b), (c), with the eigenvalues. -/
theorem last_years_food {a : ℝ} (ha : 1 < a) :
    ((∀ z, F a z = z ↔ z = 0 ∨ z = rest a) ∧ rest a ≠ 0) ∧
    ¬ Stable (F a) 0 ∧
    HasFDerivAt (F a) (lin !![0, 1; -(a - 1), 1]) (rest a) ∧
    ((∀ z, EigAt a (rest a) z → ‖z‖ < 1) ↔ a < 2) ∧
    ((∃ z, EigAt a (rest a) z ∧ 1 < ‖z‖) ↔ 2 < a) ∧
    (a < 2 → Stable (F a) (rest a) ∧ Attracting (F a) (rest a)) ∧
    (2 < a → ¬ Stable (F a) (rest a)) ∧
    (a = 2 → ∀ z, EigAt a (rest a) z → ‖z‖ = 1) := by
  have hfix := (fixed_iff ha (rest a)).2 (Or.inr rfl)
  have hin (h : a < 2) (z) (hz : EigAt a (rest a) z) : ‖z‖ < 1 := by
    rcases le_or_gt a (5 / 4) with h4 | h4
    · obtain ⟨h1, ⟨h2, h3⟩, h5, h6⟩ := real_case ha h4
      rcases (h1 z).1 hz with rfl | rfl <;> rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos] <;>
        assumption
    · rw [(complex_case h4 hz).2.1, Real.sqrt_lt' one_pos]; linarith
  have hout (h : 2 < a) (z) (hz : EigAt a (rest a) z) : 1 < ‖z‖ := by
    rw [(complex_case (by linarith) hz).2.1, Real.lt_sqrt zero_le_one]; linarith
  have hon (h : a = 2) (z) (hz : EigAt a (rest a) z) : ‖z‖ = 1 := by
    rw [(complex_case (by linarith) hz).2.1, h]; norm_num
  obtain ⟨z, hz⟩ : ∃ z, EigAt a (rest a) z := exists_eig _
  refine ⟨⟨fixed_iff ha, fun h => ?_⟩, ?_, J_rest ha ▸ deriv_F a (rest a),
    ⟨fun h => ?_, hin⟩, ⟨?_, fun h => ⟨z, hz, hout h z hz⟩⟩,
    fun h => asymptotically_stable hfix (deriv_F a _) (hin h),
    fun h => ((eigenvalues hfix (deriv_F a _)).2.1 ⟨z, hz, hout h z hz⟩).1, hon⟩
  · have h1 : 1 - 1 / a = 0 := congrFun h 0
    have h2 : 1 / a < 1 := (div_lt_one (by linarith)).2 ha
    linarith
  · refine ((eigenvalues ((fixed_iff ha 0).2 (Or.inl rfl)) (deriv_F a 0)).2.1
      ⟨a, (eig_zero a a).2 (Or.inr rfl), ?_⟩).1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    exact ha
  · by_contra h2
    rcases (not_lt.1 h2).eq_or_lt with h3 | h3
    · exact absurd (h z hz) (hon h3.symm z hz).not_lt
    · exact absurd (h z hz) (hout h3 z hz).not_gt
  · rintro ⟨w, hw, hw1⟩
    by_contra h2
    rcases (not_lt.1 h2).eq_or_lt with h3 | h3
    · exact absurd hw1 (hon h3 w hw).not_gt
    · exact absurd hw1 (hin h3 w hw).not_gt

/-- The remark: for `a = 2` the eigenvalues are `(1 ± i√3)/2`, and the sixth power of the linear part,
and no smaller one, is the identity. -/
theorem order_six : (∀ z, EigAt 2 (rest 2) z ↔
      z = (1 + Complex.I * √3) / 2 ∨ z = (1 - Complex.I * √3) / 2) ∧
    orderOf (J 2 (rest 2)) = 6 := by
  constructor
  · intro z
    have h3 : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    rw [eig_rest (by norm_num), ← sub_eq_zero (b := (1 + Complex.I * √3) / 2),
      ← sub_eq_zero (b := (1 - Complex.I * √3) / 2), ← mul_eq_zero]
    refine Eq.congr ?_ rfl
    push_cast
    linear_combination (1 / 4 : ℂ) * Complex.I ^ 2 * h3 + (3 / 4 : ℂ) * Complex.I_sq
  · rw [J_rest (by norm_num)]
    have h2 : (!![0, 1; -(2 - 1), 1] : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 = !![-1, 1; -1, 0] := by
      rw [pow_two, Matrix.mul_fin_two]; norm_num
    have h3 : (!![0, 1; -(2 - 1), 1] : Matrix (Fin 2) (Fin 2) ℝ) ^ 3 = !![-1, 0; 0, -1] := by
      rw [pow_succ, h2, Matrix.mul_fin_two]; norm_num
    refine orderOf_eq_of_pow_and_pow_div_prime ?_ fun p hp hd => ?_
    · rw [show 6 = 3 * 2 by rfl, pow_mul, h3, pow_two, Matrix.mul_fin_two, Matrix.one_fin_two]
      norm_num
    · have h6 : p = 2 ∨ p = 3 := by
        have : p ∣ 2 * 3 := hd
        exact (hp.dvd_mul.1 this).imp (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1
          (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1
      rcases h6 with rfl | rfl
      · rw [show 6 / 2 = 3 by rfl, h3]
        intro h
        have := congrFun (congrFun h 0) 0
        norm_num at this
      · rw [show 6 / 3 = 2 by rfl, h2]
        intro h
        have := congrFun (congrFun h 0) 0
        norm_num at this

end Arche.Lessons.Next.N14Fixed.LastYearsFood

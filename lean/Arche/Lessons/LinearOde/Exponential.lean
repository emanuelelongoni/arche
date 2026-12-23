import Mathlib
open Matrix NormedSpace
open scoped Matrix.Norms.Operator
noncomputable section
namespace Arche.Lessons.LinearOde.Exponential
variable {n : ℕ}
abbrev M (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

/-- ana.ode.exponential.proof. Absolute convergence after each coordinate projection. -/
theorem absolute (A : M n) (i j : Fin n) :
    Summable (fun k : ℕ => ‖(k.factorial : ℝ)⁻¹ • (A^k) i j‖) := by
  have : Nonempty (Fin n) := ⟨i⟩
  have major := norm_expSeries_summable' (𝕂 := ℝ) ‖A‖
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) major
  rw [norm_smul, norm_smul, norm_pow, Real.norm_of_nonneg (norm_nonneg A)]
  exact mul_le_mul_of_nonneg_left ((Matrix.norm_apply_le_linfty_opNorm (A^k) i j).trans
    (norm_pow_le A k)) (norm_nonneg _)

section
variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

/-- ana.ode.exponential.proof (a). Differentiate the series on the line through A. -/
theorem differentiate (A : R) (t : ℝ) :
    HasDerivAt (fun s : ℝ => exp (s • A)) (exp (t • A) * A) t ∧
    exp (t • A) * A = A * exp (t • A) := by
  let L := ContinuousLinearMap.toSpanSingleton ℝ A
  let p := (expSeries ℝ R).compContinuousLinearMap L
  have rad : p.radius = ⊤ := by
    have e := (expSeries ℝ R).div_le_radius_compContinuousLinearMap L
    rw [expSeries_radius_eq_top, ENNReal.top_div_of_ne_top (show ‖L‖ₑ ≠ ⊤ from eNorm_ne_top)] at e
    exact top_unique e
  have fn : p.sum = fun s : ℝ => exp (s • A) := by
    funext s
    exact (expSeries_hasSum_exp (𝕂 := ℝ) (s • A)).tsum_eq
  have coeff (k : ℕ) : p.coeff k = (k.factorial : ℝ)⁻¹ • A^k := by
    change expSeries ℝ R k (fun _ => (1 : ℝ) • A) = _
    rw [one_smul, expSeries_apply_eq]
  have der := p.hasDerivAt_sum (x := t) (by rw [rad]; exact eNorm_lt_top)
  rw [fn] at der
  have terms (k : ℕ) :
      t ^ k • (k + 1) • p.coeff (k + 1) =
      ((k.factorial : ℝ)⁻¹ • (t • A)^k) * A := by
    rw [coeff, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul _ _ (A ^ (k+1)), Nat.factorial_succ,
      Nat.cast_mul, _root_.mul_inv_rev, mul_left_comm, mul_inv_cancel₀ (by positivity : ((k+1 : ℕ) : ℝ) ≠ 0),
      mul_one, pow_succ, smul_pow, smul_mul_assoc, smul_mul_assoc, smul_comm]
  simp_rw [terms] at der
  rw [((exp_series_hasSum_exp' (𝕂 := ℝ) (t • A)).mul_right A).tsum_eq] at der
  exact ⟨der, ((Commute.refl A).smul_left t).exp_left.eq⟩

private lemma product (A B : R) (h : Commute A B) (t : ℝ) :
    exp (t • (A+B)) * exp (t • (-A)) * exp (t • (-B)) = 1 := by
  let F (s : ℝ) := exp (s • (A+B)) * exp (s • (-A)) * exp (s • (-B))
  have zero (s : ℝ) : HasDerivAt F 0 s := by
    have leftD (X : R) : HasDerivAt (fun u : ℝ => exp (u • X)) (X * exp (s • X)) s := by
      rw [← (differentiate X s).2]
      exact (differentiate X s).1
    have d := (((differentiate (A+B) s).1.fun_mul (leftD (-A))).fun_mul (leftD (-B)))
    have c := (h.neg_left.smul_left s).exp_left.eq
    simp only [mul_add, add_mul, neg_mul, mul_neg, ← mul_assoc] at d
    rw [mul_assoc _ (exp (s • -A)) B, c, ← mul_assoc] at d
    convert d using 1
    abel
  have e := is_const_of_deriv_eq_zero (fun s => (zero s).differentiableAt)
    (fun s => (zero s).deriv) t 0
  simpa [F] using e

/-- ana.ode.exponential.proof (c). Set the second summand to zero. -/
theorem inversePair (A : R) : exp A * exp (-A) = 1 ∧ exp (-A) * exp A = 1 := by
  constructor
  · simpa using product A 0 (Commute.zero_right A) 1
  · simpa using product (-A) 0 (Commute.zero_right _) 1

/-- ana.ode.exponential.proof (c). Cancel the two inverse factors in order. -/
theorem addition (A B : R) (h : Commute A B) : exp (A+B) = exp A * exp B := by
  have e := product A B h 1
  simp only [one_smul] at e
  have r := congrArg (fun z => z * exp B * exp A) e
  simp only [mul_assoc, one_mul] at r
  rw [h.exp_left.exp_right.eq]
  simpa only [← mul_assoc, mul_assoc _ (exp (-B)) (exp B), (inversePair B).2,
    mul_one, mul_assoc _ (exp (-A)) (exp A), (inversePair A).2] using r
end

abbrev V (d : ℕ) := Fin d → ℂ

private def action : M n →L[ℝ] V n →L[ℝ] V n :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp (Matrix.mulVecBilin ℝ ℝ)).toContinuousLinearMap

private lemma vectorD {T : ℝ → M n} {U : M n} {v : ℝ → V n} {w : V n}
    {t : ℝ} {J : Set ℝ} (h : HasDerivAt T U t) (k : HasDerivWithinAt v w J t) :
    HasDerivWithinAt (fun s => T s *ᵥ v s) (U *ᵥ v t + T t *ᵥ w) J t :=
  (action.hasFDerivAt.comp_hasDerivAt t h).hasDerivWithinAt.clm_apply k

/-- ana.ode.exponential.proof (b). Existence and uniqueness by the moving inverse. -/
theorem initialValue (A : M n) (a : ℝ) (v : V n) :
    let x := fun t : ℝ => exp ((t-a) • A) *ᵥ v
    x a = v ∧ (∀ t, HasDerivAt x (A *ᵥ x t) t) ∧
    ∀ y : ℝ → V n, y a = v → (∀ t, HasDerivAt y (A *ᵥ y t) t) → y = x := by
  intro x
  refine ⟨by simp [x], ?_, ?_⟩
  · intro t
    have d := (differentiate A (t-a)).1.scomp t ((hasDerivAt_id' t).sub_const a)
    rw [one_smul, (differentiate A (t-a)).2] at d
    have e := vectorD (J := Set.univ) d (hasDerivAt_const t v).hasDerivWithinAt
    rw [mulVec_zero, add_zero, hasDerivWithinAt_univ] at e
    unfold x
    rw [mulVec_mulVec]
    exact e
  · intro y hy dy
    let z := fun t : ℝ => exp (-((t-a) • A)) *ᵥ y t
    have dz (t : ℝ) : HasDerivAt z 0 t := by
      have d := (differentiate A (-(t-a))).1.scomp t ((hasDerivAt_id' t).sub_const a).neg
      simp only [Function.comp_def, Pi.neg_apply, neg_smul, one_smul] at d
      have e := vectorD (J := Set.univ) d (dy t).hasDerivWithinAt
      rw [neg_mulVec, mulVec_mulVec, neg_add_cancel, hasDerivWithinAt_univ] at e
      exact e
    funext t
    have c := is_const_of_deriv_eq_zero (fun s => (dz s).differentiableAt)
      (fun s => (dz s).deriv) t a
    have val : z t = v := c.trans (by simp [z,hy])
    change y t = exp ((t-a) • A) *ᵥ v
    rw [← val]
    unfold z
    have cancel : exp ((t-a) • A) * exp (-((t-a) • A)) = 1 := (inversePair _).1
    rw [mulVec_mulVec, cancel, one_mulVec]

/-- ana.ode.exponential.proof (d). Conjugate each power and pass to the sum. -/
theorem similarity (A : M n) (S : (M n)ˣ) :
    exp (S.val * A * S.inv) = S.val * exp A * S.inv := by
  have pow (k : ℕ) : (S.val * A * S.inv)^k = S.val * A^k * S.inv := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih, pow_succ]
      simp only [mul_assoc, ← mul_assoc S.inv S.val, S.inv_val, one_mul]
  have e := ((exp_series_hasSum_exp' (𝕂 := ℝ) A).mul_left S.val).mul_right S.inv
  apply HasSum.unique (exp_series_hasSum_exp' (𝕂 := ℝ) _)
  simp_rw [pow]
  simp_rw [mul_smul_comm, smul_mul_assoc] at e
  exact e
/-- ana.ode.exponential.proof. Entrywise convergence and parts (a) through (d). -/
theorem exponential (A : M n) :
    (∀ i j, Summable (fun k : ℕ => ‖(k.factorial : ℝ)⁻¹ • (A^k) i j‖)) ∧
    (∀ t : ℝ, HasDerivAt (fun s : ℝ => exp (s • A)) (exp (t • A) * A) t ∧
      exp (t • A) * A = A * exp (t • A)) ∧
    (∀ (a : ℝ) (v : V n), let x := fun t : ℝ => exp ((t-a) • A) *ᵥ v
      x a = v ∧ (∀ t, HasDerivAt x (A *ᵥ x t) t) ∧
      ∀ y : ℝ → V n, y a = v → (∀ t, HasDerivAt y (A *ᵥ y t) t) → y = x) ∧
    (∀ B : M n, Commute A B → exp (A+B) = exp A * exp B) ∧
    (exp A * exp (-A) = 1 ∧ exp (-A) * exp A = 1) ∧
    ∀ S : (M n)ˣ, exp (S.val * A * S.inv) = S.val * exp A * S.inv :=
  ⟨absolute A, differentiate A, initialValue A, addition A, inversePair A, similarity A⟩
end Arche.Lessons.LinearOde.Exponential

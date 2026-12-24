import Mathlib
open Matrix NormedSpace
open scoped Matrix.Norms.Operator
noncomputable section
namespace Arche.Lessons.LinearOde.DeterminantFlow
variable {n : ℕ}
abbrev M (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

private lemma initial (A : M n) :
    HasDerivAt (fun h : ℝ => (exp (h • A)).det) A.trace 0 := by
  classical
  have first : HasDerivAt (fun h : ℝ => exp (h • A)) A 0 := by
    have h := hasDerivAt_exp_smul_const A (0 : ℝ)
    rw [zero_smul, exp_zero, one_mul] at h
    exact h
  have entry (i j : Fin n) :
      HasDerivAt (fun h : ℝ => exp (h • A) i j) (A i j) 0 :=
    (entryLinearMap ℝ ℂ i j).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 first
  let term (σ : Equiv.Perm (Fin n)) (h : ℝ) :=
    Equiv.Perm.sign σ • ∏ i, exp (h • A) (σ i) i
  have each (σ : Equiv.Perm (Fin n)) :
      HasDerivAt (term σ) (if σ = 1 then A.trace else 0) 0 := by
    have d := HasDerivAt.fun_finsetProd (u := Finset.univ)
      (f := fun i (h : ℝ) => exp (h • A) (σ i) i) (f' := fun i => A (σ i) i)
      (fun i _ => entry (σ i) i)
    by_cases h : σ = 1
    · subst σ
      simpa [term, trace, diag_apply] using d
    · rw [ite_eq_right h]
      have off (i : Fin n) : ∃ j, j ≠ i ∧ σ j ≠ j := by
        by_contra! fix
        apply h
        apply Equiv.ext
        intro j
        change σ j = j
        by_cases hj : j = i
        · subst j
          by_contra hi
          exact hi (σ.injective (fix (σ i) hi))
        · exact fix j hj
      have z (i : Fin n) :
          (∏ j ∈ Finset.univ.erase i, exp ((0 : ℝ) • A) (σ j) j) = 0 := by
        obtain ⟨j,hj,hσ⟩ := off i
        exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩)
          (by simp [hσ])
      simp_rw [z] at d
      simp only [zero_smul, Finset.sum_const_zero] at d
      have e := d.const_smul (Equiv.Perm.sign σ)
      rw [smul_zero] at e
      exact e
  have r := HasDerivAt.fun_sum (u := Finset.univ) (A := term)
    (A' := fun σ => if σ = 1 then A.trace else 0) (fun σ _ => each σ)
  simpa [Matrix.det_apply,term] using r

/-- ana.ode.determinant.proof-by-a-differential-equation. The determinant flow. -/
theorem flow (A : M n) (t : ℝ) :
    (exp (t • A)).det = exp (t • A.trace) := by
  let d (s : ℝ) := (exp (s • A)).det
  have law (s h : ℝ) : d (s+h) = d s * d h := by
    unfold d
    rw [add_smul, Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left s).smul_right h), det_mul]
  have ode (s : ℝ) : HasDerivAt d (d s * A.trace) s := by
    have e := ((initial A).const_mul (d s)).scomp_of_eq s
      ((hasDerivAt_id' s).sub_const s) (sub_self s).symm
    change HasDerivAt (fun x => d s * d (x-s)) ((1 : ℝ) • (d s * A.trace)) s at e
    simpa only [one_smul, ← law, add_sub_cancel] using e
  let F (s : ℝ) := d s * exp (s • (-A.trace))
  have zero (s : ℝ) : HasDerivAt F 0 s := by
    have e := (ode s).fun_mul (hasDerivAt_exp_smul_const' (-A.trace) s)
    rw [neg_mul, mul_neg, ← mul_assoc, add_neg_cancel] at e
    exact e
  have c := is_const_of_deriv_eq_zero (fun s => (zero s).differentiableAt)
    (fun s => (zero s).deriv) t 0
  have eq : d t * exp (-(t • A.trace)) = 1 := by simpa [F,d] using c
  have r := congrArg (· * exp (t • A.trace)) eq
  rwa [mul_assoc, ← NormedSpace.exp_add, neg_add_cancel, exp_zero, mul_one, one_mul] at r

/-- ana.ode.determinant.proof-by-a-differential-equation at time one. -/
theorem determinant (A : M n) : (exp A).det = exp A.trace := by
  simpa using flow A 1
end Arche.Lessons.LinearOde.DeterminantFlow

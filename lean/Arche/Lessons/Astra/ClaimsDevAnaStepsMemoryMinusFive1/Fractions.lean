import Mathlib

open PowerSeries
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaStepsMemoryMinusFive1.Fractions

variable {K : Type*} [Field K]

private lemma geometric (a : K) (n : ℕ) :
    coeff n ((1 - C a * X : K⟦X⟧)⁻¹) = a^n := by
  induction n with
  | zero => simp [coeff_zero_eq_constantCoeff_apply]
  | succ n ih =>
    have h := congrArg (coeff (n+1)) (PowerSeries.mul_inv_cancel (1 - C a * X) (by simp))
    rw [sub_mul, one_mul, mul_assoc, map_sub, coeff_C_mul, coeff_succ_X_mul, coeff_one,
      ite_eq_right (Nat.succ_ne_zero _), sub_eq_zero, ih, ← pow_succ'] at h
    exact h

/-- All denominators have nonzero constant coefficient, so these inverses
are taken in the formal power series ring itself. -/
theorem partial_fractions (h6 : (6:K) ≠ 0) :
    (X : K⟦X⟧) * (1 + 4*X - 5*X^2)⁻¹ =
      C (1/6 : K) * ((1-X)⁻¹ - (1+5*X)⁻¹) ∧
    ∀ n : ℕ, coeff n ((X : K⟦X⟧) * (1 + 4*X - 5*X^2)⁻¹) = (1-(-5:K)^n)/6 := by
  have e : (X : K⟦X⟧) * (1 + 4*X - 5*X^2)⁻¹ =
      C (1/6 : K) * ((1-X)⁻¹ - (1+5*X)⁻¹) := by
    symm
    apply (PowerSeries.eq_mul_inv_iff_mul_eq (by simp)).mpr
    have d : (1 + 4*X - 5*X^2 : K⟦X⟧) = (1-X)*(1+5*X) := by ring
    have s : C (1/6:K) * 6 = (1 : K⟦X⟧) := by
      simpa only [map_mul, map_ofNat, map_one] using
        congrArg (C : K →+* K⟦X⟧) (div_mul_cancel₀ (1:K) h6)
    rw [d, mul_assoc, sub_mul, ← mul_assoc, PowerSeries.inv_mul_cancel _ (by simp), one_mul,
      mul_comm (1-X : K⟦X⟧) (1+5*X), ← mul_assoc,
      PowerSeries.inv_mul_cancel _ (by simp), one_mul,
      show (1+5*X) - (1-X : K⟦X⟧) = 6*X by ring, ← mul_assoc, s, one_mul]
  refine ⟨e, fun n => ?_⟩
  have a : coeff n ((1 - X : K⟦X⟧)⁻¹) = 1 := by simpa using geometric (1:K) n
  have b : coeff n ((1 + 5*X : K⟦X⟧)⁻¹) = (-5:K)^n := by
    simpa [map_ofNat, sub_neg_eq_add] using geometric (-5:K) n
  rw [e, coeff_C_mul, map_sub, a, b]
  ring

end Arche.Lessons.Astra.ClaimsDevAnaStepsMemoryMinusFive1.Fractions

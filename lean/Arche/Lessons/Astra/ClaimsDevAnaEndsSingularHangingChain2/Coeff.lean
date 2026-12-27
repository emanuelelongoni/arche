import Mathlib

open PowerSeries
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaEndsSingularHangingChain2.Coeff

variable {K : Type*} [Field K] [CharZero K]

/-- The formal series B(λX) of the hanging chain. -/
def chain (lam : K) : PowerSeries K :=
  PowerSeries.mk fun n => (-lam)^n / (n.factorial : K)^2

theorem certificate (u : PowerSeries K) (initial : coeff 0 u = 1)
    (eq : derivative (X * derivative u) = u) :
    (∀ n : ℕ, coeff n (derivative (X * derivative u)) =
      ((n : K)+1)^2 * coeff (n+1) u) ∧
    (∀ n : ℕ, coeff (n+1) u = coeff n u / ((n : K)+1)^2) ∧
    (∀ n : ℕ, coeff n u = 1 / (n.factorial : K)^2) ∧
    u = chain (-1) ∧ coeff 1 u = 1 ∧ coeff 2 u = 1/4 ∧ coeff 3 u = 1/36 := by
  have step (n : ℕ) : coeff n (derivative (X * derivative u)) =
      ((n : K)+1)^2 * coeff (n+1) u := by
    rw [coeff_derivative,coeff_succ_X_mul,coeff_derivative]
    ring
  have recurs (n : ℕ) : coeff (n+1) u = coeff n u / ((n : K)+1)^2 := by
    have h : (n : K)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    apply (eq_div_iff (pow_ne_zero 2 h)).mpr
    rw [mul_comm,← step,eq]
  have form (n : ℕ) : coeff n u = 1 / (n.factorial : K)^2 := by
    induction n with
    | zero => simpa using initial
    | succ n ih =>
      rw [recurs,ih,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
        mul_pow, mul_comm (((n:K)+1)^2)]
      simp [div_eq_mul_inv,mul_comm]
  refine ⟨step,recurs,form,?_,?_,?_,?_⟩
  · ext n
    simp [form,chain]
  all_goals norm_num [form,Nat.factorial]

end Arche.Lessons.Astra.ClaimsDevAnaEndsSingularHangingChain2.Coeff

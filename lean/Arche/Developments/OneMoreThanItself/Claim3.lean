import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Derivative

set_option autoImplicit false

namespace Arche.Developments.OneMoreThanItself.Claim3

open Polynomial

/-!
Certificate for the claim `m3` of `dev.lin.annihilate.equation.one-more-than-itself`, stated in the
section "No equation at all". The variable `t` is Mathlib's `X`, and `aeval T f` is `f(T)`.
-/

/-- Multiplication by the variable on the polynomials over a field. -/
noncomputable def mulT (K : Type*) [Field K] : Module.End K K[X] := LinearMap.mulLeft K X

/-- `f(T)` is multiplication by `f`. -/
theorem aeval_mulT (K : Type*) [Field K] (f g : K[X]) : aeval (mulT K) f g = f * g := by
  have h : aeval (Algebra.lmul K K[X] X) f = Algebra.lmul K K[X] f := by
    rw [aeval_algHom_apply, aeval_X_left_apply]
  exact congrArg (fun S : Module.End K K[X] => S g) h

/-- The derivative on the rational polynomials. -/
noncomputable def D : Module.End ℚ ℚ[X] := derivative

/-- The constant term of `f(D) x^k` is `k!` times the coefficient of `t^k` in `f`. -/
theorem coeff_aeval_D (f : ℚ[X]) (k : ℕ) :
    (aeval D f (X ^ k)).coeff 0 = f.coeff k * (k.factorial : ℚ) := by
  have h : ∀ i : ℕ, ((D ^ i) (X ^ k : ℚ[X])).coeff 0 = if i = k then (k.factorial : ℚ) else 0 := by
    intro i
    rw [pow_apply_eq_iterate]
    change (derivative^[i] (X ^ k : ℚ[X])).coeff 0 = _
    rw [coeff_iterate_derivative, coeff_X_pow, zero_add]
    split_ifs with hi
    · rw [hi, Nat.descFactorial_self, nsmul_eq_mul, mul_one]
    · rw [smul_zero]
  rw [aeval_eq_sum_range, LinearMap.sum_apply, finsetSum_coeff]
  simp only [LinearMap.smul_apply, AddMonoidAlgebra.coeff_smul_apply, h, smul_eq_mul, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq']
  split_ifs with hk
  · rfl
  · rw [coeff_eq_zero_of_natDegree_lt (by simpa using hk), zero_mul]

/-- On the polynomials `K[t]` over a field let `T g = t g`. Then `f(T) = 0` only for `f = 0`. For
the derivative `D` on the rational polynomials each polynomial `v` of degree at most `d` satisfies
`D^(d+1) v = 0`, and `f(D) = 0` only for `f = 0`. -/
theorem certificate :
    (∀ (K : Type*) [Field K], (∀ g : K[X], mulT K g = X * g) ∧
      ∀ f : K[X], aeval (mulT K) f = 0 ↔ f = 0) ∧
    (∀ v : ℚ[X], D v = derivative v) ∧
    (∀ (d : ℕ) (v : ℚ[X]), v.degree ≤ d → (D ^ (d + 1)) v = 0) ∧
    ∀ f : ℚ[X], aeval D f = 0 ↔ f = 0 := by
  refine ⟨fun K _ => ⟨fun g => rfl, fun f => ⟨fun h => ?_, fun h => by rw [h, map_zero]⟩⟩,
    fun v => rfl, fun d v hv => ?_, fun f => ⟨fun h => ?_, fun h => by rw [h, map_zero]⟩⟩
  · have h1 := aeval_mulT K f 1
    rw [h, mul_one, LinearMap.zero_apply] at h1
    exact h1.symm
  · rw [pow_apply_eq_iterate]
    exact iterate_derivative_eq_zero (Nat.lt_succ_of_le (natDegree_le_of_degree_le hv))
  · ext k
    have h1 := coeff_aeval_D f k
    rw [h, LinearMap.zero_apply, coeff_zero] at h1
    rw [coeff_zero]
    exact (mul_eq_zero.1 h1.symm).resolve_right (Nat.cast_ne_zero.2 k.factorial_ne_zero)

end Arche.Developments.OneMoreThanItself.Claim3

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.PrincipalIdealDomain

set_option autoImplicit false

namespace Arche.Developments.RootsCoincide.Claim2

open Polynomial

/-!
Certificate for the claim `m2` of `dev.fld.embeddings.perfect.roots-coincide`, stated in the section
"A derivative without limits".

A root `r` of `f` is multiple if `(X - r)²` divides `f`. `aeval x f` is the value of `f` at an element
`x` of an extension.
-/

/-- The claim `m2`, for every field `K`. -/
theorem certificate (K : Type*) [Field K] :
    -- the derivative is the one of the page: its coefficient at `X^n` is `(n + 1) c_{n + 1}`
    (∀ (f : K[X]) (n : ℕ), (derivative f).coeff n = (n + 1) • f.coeff (n + 1)) ∧
    -- it respects sums, and the product rule holds
    (∀ f g : K[X], derivative (f + g) = derivative f + derivative g) ∧
    (∀ f g : K[X], derivative (f * g) = derivative f * g + f * derivative g) ∧
    -- if `f = (X - r) h`, then `f'(r) = h(r)`
    (∀ (f h : K[X]) (r : K), f = (X - C r) * h → (derivative f).eval r = h.eval r) ∧
    -- a root `r` of `f ≠ 0` is multiple exactly if `f'(r) = 0`
    (∀ (f : K[X]) (r : K), f ≠ 0 → f.eval r = 0 →
      ((X - C r) ^ 2 ∣ f ↔ (derivative f).eval r = 0)) ∧
    -- if `u f + v f' = 1`, then `f` and `f'` have no common root in any extension of `K`
    (∀ f u v : K[X], u * f + v * derivative f = 1 →
      ∀ (E : Type*) [Field E] [Algebra K E], ¬ ∃ x : E, aeval x f = 0 ∧ aeval x (derivative f) = 0) ∧
    -- such `u` and `v` exist if all common factors of `f` and `f'` over `K` are constant
    (∀ f : K[X], (∀ d : K[X], d ∣ f → d ∣ derivative f → ∃ c : K, d = C c) →
      ∃ u v : K[X], u * f + v * derivative f = 1) := by
  have value (f h : K[X]) (r : K) (e : f = (X - C r) * h) :
      (derivative f).eval r = h.eval r := by
    subst e
    simp [derivative_mul]
  refine ⟨fun f n => ?_, fun _ _ => derivative_add, fun _ _ => derivative_mul, value,
    fun f r _ hr => ?_, ?_, fun f hd => ?_⟩
  · rw [coeff_derivative, nsmul_eq_mul, mul_comm]
    push_cast
    rfl
  · -- `f = (X - r) h`, and `r` is multiple exactly if it is a root of `h`
    obtain ⟨h, e⟩ := dvd_iff_isRoot.mpr hr
    rw [value f h r e, e, pow_two, mul_dvd_mul_iff_left (X_sub_C_ne_zero r), dvd_iff_isRoot]
    rfl
  · rintro f u v e E _ _ ⟨x, h1, h2⟩
    have := congrArg (aeval x) e
    simp [h1, h2] at this
  · -- the constants are not all common factors of `0` and `0`, so `f ≠ 0`
    have hf : f ≠ 0 := by
      rintro rfl
      obtain ⟨c, hc⟩ := hd X (dvd_zero _) (by simp)
      exact X_ne_C c hc
    have : IsCoprime f (derivative f) := by
      refine isCoprime_of_dvd _ _ (fun h => hf h.1) fun d hu _ h1 h2 => ?_
      obtain ⟨c, rfl⟩ := hd d h1 h2
      refine hu (isUnit_C.mpr (IsUnit.mk0 c ?_))
      rintro rfl
      exact hf (zero_dvd_iff.mp (by simpa using h1))
    exact this

end Arche.Developments.RootsCoincide.Claim2

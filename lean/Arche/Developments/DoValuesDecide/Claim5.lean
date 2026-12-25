import Arche.Lessons.First.W6Polynomials.Values
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.DoValuesDecide.Claim5

/-!
Certificate for the claim `m5` of `dev.ring.free.values.do-values-decide`, stated in the section "All the values, on a clock with a prime number of hours".
`toFunction F` sends a polynomial to its function; functions are added and multiplied value by value.
-/

open Polynomial
open Arche.Lessons.First.W6Polynomials.Values (toFunction toFunction_apply of_finite_field vanish_iff)

/-- The claim `m5`. -/
theorem certificate :
    (∀ (F : Type*) [Field F] [Fintype F],
      (∀ (p : F[X]) (a : F), toFunction F p a = p.eval a) ∧ Function.Surjective (toFunction F) ∧
      RingHom.ker (toFunction F) = Ideal.span {X ^ Fintype.card F - X} ∧
      ∀ p : F[X], p ∈ RingHom.ker (toFunction F) ↔ ∃ u : F[X], p = (X ^ Fintype.card F - X) * u) ∧
    (X * (X - 1) * (X - 2) * (X - 3) * (X - 4) : (ZMod 5)[X]) = X ^ 5 - X ∧
    (X * (X - 1) * (X - 2) * (X - 3) * (X - 4) : ℝ[X]) ≠ X ^ 5 - X := by
  refine ⟨fun F _ _ => ?_, ?_, fun h => ?_⟩
  · have k : ∀ p : F[X], p ∈ RingHom.ker (toFunction F) ↔ (X ^ Fintype.card F - X) ∣ p := fun p => by
      rw [RingHom.mem_ker, ← vanish_iff]
      exact funext_iff
    exact ⟨fun _ _ => rfl, fun h => (of_finite_field h).imp fun _ hp => funext hp,
      Ideal.ext fun p => by rw [k, Ideal.mem_span_singleton], k⟩
  · have h5 : (5 : (ZMod 5)[X]) = 0 := by
      rw [← map_ofNat C 5, show (OfNat.ofNat 5 : ZMod 5) = 0 by decide, C_0]
    linear_combination (-2 * X ^ 4 + 7 * X ^ 3 - 10 * X ^ 2 + 5 * X) * h5
  · have := congrArg (eval (-1)) h
    simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_one, eval_ofNat] at this
    norm_num at this

end Arche.Developments.DoValuesDecide.Claim5

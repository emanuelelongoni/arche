import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.WhatIsAValue.Claim5

/-!
Certificate for the claim `m5` of `dev.ring.points.first.what-is-a-value`, stated in "Different maps, the same point".
-/

open Polynomial Complex
open scoped ComplexConjugate

/-- The value at the conjugate is the conjugate of the value. -/
theorem value_conj (f : ℝ[X]) (z : ℂ) : aeval (conj z) f = conj (aeval z f) :=
  (aeval_algHom_apply conjAe.toAlgHom z f)

/-- A ring homomorphism from the integers to a field in which no positive integer is `0` has the kernel `{0}`. -/
theorem ker_int {K : Type*} [Field K] [CharZero K] (φ : ℤ →+* K) : RingHom.ker φ = ⊥ := by
  rw [← RingHom.injective_iff_ker_eq_bot]
  exact φ.injective_int

/-- The claim `m5`. -/
theorem certificate :
    (∀ (f : ℝ[X]) (z : ℂ), aeval (conj z) f = conj (aeval z f)) ∧
    (aeval I (X ^ 3 + X + 1 : ℝ[X]) = 1 ∧ aeval (-I) (X ^ 3 + X + 1 : ℝ[X]) = 1) ∧
    (aeval I (X + 2 : ℝ[X]) = 2 + I ∧ aeval (-I) (X + 2 : ℝ[X]) = 2 - I) ∧
    ((aeval I : ℝ[X] →ₐ[ℝ] ℂ).toRingHom ≠ (aeval (-I) : ℝ[X] →ₐ[ℝ] ℂ).toRingHom ∧
      RingHom.ker (aeval I : ℝ[X] →ₐ[ℝ] ℂ).toRingHom = RingHom.ker (aeval (-I) : ℝ[X] →ₐ[ℝ] ℂ).toRingHom) ∧
    (∀ φ : ℤ →+* ℚ, RingHom.ker φ = ⊥) ∧ (∀ φ : ℤ →+* ℝ, RingHom.ker φ = ⊥) ∧
    ∀ φ : ℤ →+* ℂ, RingHom.ker φ = ⊥ := by
  have h3 : I ^ 3 = -I := by rw [pow_succ, I_sq]; ring
  refine ⟨value_conj, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨fun h => ?_, ?_⟩, ker_int, ker_int, ker_int⟩
  · simp [h3]
  · simp only [map_add, map_pow, aeval_X, map_one, Odd.neg_pow (by decide : Odd 3), h3]; ring
  · simp only [map_add, aeval_X, map_ofNat]; ring
  · simp only [map_add, aeval_X, map_ofNat]; ring
  · have := congrArg Complex.im (RingHom.congr_fun h X)
    simp at this
    norm_num at this
  · ext f
    have := value_conj f I
    rw [conj_I] at this
    change aeval I f = 0 ↔ aeval (-I) f = 0
    rw [this, map_eq_zero (starRingEnd ℂ)]

end Arche.Developments.WhatIsAValue.Claim5

import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NoncommRing

set_option autoImplicit false

namespace Arche.Developments.OneMoreThanItself.Claim4

/-!
Certificate for the claim `m4` of `dev.lin.annihilate.equation.one-more-than-itself`, stated in the
problem "Adding two projections". A projection is an operator `P` with `P * P = P`.
-/

/-- Let `P` and `Q` be projections on a vector space, of any dimension, over a field in which `2` is
not `0`. Then `P + Q` is a projection if and only if `P Q = 0` and `Q P = 0`. Over the field with
two elements, on every space of dimension `1`, the choice `P = Q = 1` gives projections whose sum is
a projection, but `P Q` is not `0`. -/
theorem certificate :
    (∀ (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (P Q : Module.End K V),
      (2 : K) ≠ 0 → P * P = P → Q * Q = Q →
        ((P + Q) * (P + Q) = P + Q ↔ P * Q = 0 ∧ Q * P = 0)) ∧
    ∀ (V : Type*) [AddCommGroup V] [Module (ZMod 2) V], Module.finrank (ZMod 2) V = 1 →
      ∀ P Q : Module.End (ZMod 2) V, P = 1 → Q = 1 →
        P * P = P ∧ Q * Q = Q ∧ (P + Q) * (P + Q) = P + Q ∧ P * Q ≠ 0 := by
  refine ⟨fun K V _ _ _ P Q h2 hP hQ => ⟨fun h => ?_, fun ⟨h1, h3⟩ => ?_⟩, ?_⟩
  · have h0 : P * Q + Q * P = 0 := by
      have e : (P + Q) * (P + Q) = P + Q + (P * Q + Q * P) := by
        rw [add_mul, mul_add, mul_add, hP, hQ]
        abel
      rw [e] at h
      exact add_eq_left.1 h
    have hl : P * Q + P * Q * P = 0 := by
      have := congrArg (P * ·) h0
      simpa only [mul_add, ← mul_assoc, hP, mul_zero] using this
    have hr : P * Q * P + Q * P = 0 := by
      have := congrArg (· * P) h0
      simpa only [add_mul, mul_assoc, hP, zero_mul] using this
    have he : P * Q = Q * P := by
      rw [eq_neg_of_add_eq_zero_left hl, eq_neg_of_add_eq_zero_right hr]
    have hz : (2 : K) • (P * Q) = 0 := by
      rw [two_smul]
      nth_rewrite 2 [he]
      exact h0
    have hPQ := (smul_eq_zero.1 hz).resolve_left h2
    exact ⟨hPQ, he ▸ hPQ⟩
  · rw [add_mul, mul_add, mul_add, hP, hQ, h1, h3, add_zero, zero_add]
  · rintro V _ _ hV P Q rfl rfl
    have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ZMod 2) (by omega)
    have h0 : (1 : Module.End (ZMod 2) V) + 1 = 0 := by
      rw [← two_smul (ZMod 2) (1 : Module.End (ZMod 2) V), show (2 : ZMod 2) = 0 from rfl,
        zero_smul]
    refine ⟨mul_one 1, mul_one 1, by rw [h0, mul_zero], ?_⟩
    rw [mul_one]
    exact one_ne_zero

end Arche.Developments.OneMoreThanItself.Claim4

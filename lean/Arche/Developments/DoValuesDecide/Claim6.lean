import Arche.Lessons.First.W6Polynomials.Values
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.DoValuesDecide.Claim6

/-!
Certificate for the claim `m6` of `dev.ring.free.values.do-values-decide`, stated in the section "Where every function has a polynomial".
On an infinite field the function that is `1` at `0` and `0` elsewhere is not given by a polynomial.
-/

open Polynomial
open Arche.Lessons.First.W6Polynomials

/-- The difference of two values is a multiple of the difference of the places. -/
theorem dvd {R : Type*} [CommRing R] (p : R[X]) (a b : R) : b - a ∣ p.eval b - p.eval a :=
  sub_dvd_eval_sub b a p

/-- The difference between the values at `a` and at `0` is a multiple of `a`. -/
theorem dvd_zero {R : Type*} [CommRing R] (p : R[X]) (a : R) : a ∣ p.eval a - p.eval 0 := by
  simpa using dvd p 0 a

/-- The claim `m6`. -/
theorem certificate :
    (∀ (R : Type*) [CommRing R] (p : R[X]) (a : R), ∃ b, p.eval a - p.eval 0 = a * b) ∧
    (¬ ∃ p : (ZMod 4)[X], p.eval 0 = 1 ∧ p.eval 2 = 0) ∧
    (∀ (R : Type*) [CommRing R], (1 : R) ≠ 0 →
      (∃ p : R[X], p.eval 0 = 1 ∧ ∀ a, a ≠ 0 → p.eval a = 0) → IsField R ∧ Finite R) ∧
    ∀ (F : Type*) [Field F] [Infinite F],
      ∃ h : F → F, ¬ ∃ p : F[X], ∀ a, p.eval a = h a := by
  refine ⟨fun _ _ => dvd_zero, ?_, fun R _ h1 ⟨p, h0, h⟩ => ?_, fun F _ _ => ?_⟩
  · rintro ⟨p, h0, h2⟩
    obtain ⟨k, hk⟩ := dvd_zero p 2
    rw [h0, h2] at hk
    revert k
    decide
  · have : Nontrivial R := ⟨1, 0, h1⟩
    have hF : IsField R := ⟨exists_pair_ne R, mul_comm, fun ha => Values.inverse h0 h ha⟩
    have := hF.isDomain
    exact ⟨hF, Values.finite h0 h⟩
  · classical
    refine ⟨fun a => if a = 0 then 1 else 0, fun ⟨p, hp⟩ => ?_⟩
    have := Values.finite (p := p) (by simp [hp]) fun a ha => by simp [hp, ha]
    exact not_finite F

end Arche.Developments.DoValuesDecide.Claim6

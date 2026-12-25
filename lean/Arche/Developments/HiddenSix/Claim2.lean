import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.HiddenSix.Claim2

/-!
Certificate for the claim `m2` of `dev.ring.content.descend.hidden-six`, stated in the section
"What all coefficients have in common".
-/

open Polynomial

/-- An integer polynomial is primitive exactly when no prime number divides all its coefficients. -/
theorem primitive_iff (f : ℤ[X]) :
    f.IsPrimitive ↔ ∀ p : ℕ, p.Prime → ¬ ∀ n, (p : ℤ) ∣ f.coeff n := by
  constructor
  · intro hf p hp h
    exact (Nat.prime_iff_prime_int.1 hp).not_isUnit (hf p ((C_dvd_iff_dvd_coeff _ _).2 h))
  · intro h r hr
    by_contra hu
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (fun e => hu (Int.isUnit_iff_natAbs_eq.2 e))
    exact h p hp fun n =>
      (Int.natCast_dvd.2 hd).trans ((C_dvd_iff_dvd_coeff _ _).1 hr n)

/-- Every rational polynomial other than `0` is a rational number times a primitive one. -/
theorem extract {h : ℚ[X]} (h0 : h ≠ 0) :
    ∃ c : ℚ, c ≠ 0 ∧ ∃ k : ℤ[X], k.IsPrimitive ∧ h = C c * k.map (algebraMap ℤ ℚ) := by
  obtain ⟨b, hb, e⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) h
  set F := IsLocalization.integerNormalization (nonZeroDivisors ℤ) h
  have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero hb
  have e1 : F.map (algebraMap ℤ ℚ) = C (b : ℚ) * h := by
    rw [e, C_mul']
    ext n
    simp
  have hF : F ≠ 0 := by
    intro z
    rw [z, Polynomial.map_zero] at e1
    exact mul_ne_zero (C_ne_zero.2 hb0) h0 e1.symm
  have hc : (F.content : ℚ) ≠ 0 := by exact_mod_cast mt content_eq_zero_iff.1 hF
  refine ⟨F.content / b, div_ne_zero hc hb0, F.primPart, F.isPrimitive_primPart, ?_⟩
  have e2 : F.map (algebraMap ℤ ℚ) =
      C (F.content : ℚ) * F.primPart.map (algebraMap ℤ ℚ) := by
    conv_lhs => rw [F.eq_C_content_mul_primPart]
    simp
  have e3 : h = C (b : ℚ)⁻¹ * (C (b : ℚ) * h) := by
    rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hb0, C_1, one_mul]
  rw [e3, ← e1, e2, ← mul_assoc, ← C_mul, div_eq_inv_mul]

/-- Every polynomial with rational coefficients other than `0` is a rational number, not `0`, times a
primitive polynomial with integer coefficients. The second part says what primitive means: only units
divide all coefficients, or equally, no prime number does. -/
theorem certificate :
    (∀ h : ℚ[X], h ≠ 0 → ∃ c : ℚ, c ≠ 0 ∧ ∃ k : ℤ[X], k.IsPrimitive ∧
      h = C c * k.map (algebraMap ℤ ℚ)) ∧
    ∀ k : ℤ[X], (k.IsPrimitive ↔ ∀ d : ℤ, (∀ n, d ∣ k.coeff n) → IsUnit d) ∧
      (k.IsPrimitive ↔ ∀ p : ℕ, p.Prime → ¬ ∀ n, (p : ℤ) ∣ k.coeff n) :=
  ⟨fun _ => extract, fun k => ⟨forall_congr' fun d => by rw [C_dvd_iff_dvd_coeff],
    primitive_iff k⟩⟩

end Arche.Developments.HiddenSix.Claim2

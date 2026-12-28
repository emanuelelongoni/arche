import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.HiddenSix.Claim4

/-!
Certificate for the claim `m4` of `dev.ring.content.descend.hidden-six`, stated in the section
"Fractions do not hide behind a primitive factor".
-/

open Polynomial

/-- All coefficients of the rational polynomial `h` are whole numbers. -/
def Whole (h : ℚ[X]) : Prop := ∀ n, ∃ z : ℤ, h.coeff n = z

/-- A rational polynomial has whole coefficients exactly when it comes from an integer polynomial. -/
theorem whole_iff (h : ℚ[X]) : Whole h ↔ h ∈ lifts (algebraMap ℤ ℚ) := by
  rw [lifts_iff_coeff_lifts]
  exact forall_congr' fun n => ⟨fun ⟨z, e⟩ => ⟨z, e.symm⟩, fun ⟨z, e⟩ => ⟨z, e.symm⟩⟩

/-- A primitive factor hides no fractions. -/
theorem descend {g : ℤ[X]} (hg : g.IsPrimitive) {h : ℚ[X]}
    (w : Whole (g.map (algebraMap ℤ ℚ) * h)) : Whole h := by
  rw [whole_iff] at w ⊢
  exact hg.map_mul_mem_lifts_iff.1 w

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

/-- First part: if `f` and `g` have integer coefficients, `g` is primitive and `f = g h` with `h`
rational, then `h` has whole coefficients. Second part: if `f`, not `0`, has whole coefficients and
`f = g h` with rational `g` and `h`, there is a rational number `c`, not `0`, such that `g / c` and
`c h` have whole coefficients. Their product is again `f`. -/
theorem certificate :
    (∀ (f g : ℤ[X]) (h : ℚ[X]), g.IsPrimitive →
      f.map (algebraMap ℤ ℚ) = g.map (algebraMap ℤ ℚ) * h → Whole h) ∧
    ∀ f g h : ℚ[X], f ≠ 0 → Whole f → f = g * h →
      ∃ c : ℚ, c ≠ 0 ∧ Whole (C c⁻¹ * g) ∧ Whole (C c * h) ∧ (C c⁻¹ * g) * (C c * h) = f := by
  constructor
  · intro f g h hg e
    exact descend hg (by rw [← e, whole_iff]; exact ⟨f, rfl⟩)
  · rintro f g h hf w rfl
    obtain ⟨c, hc, k, hk, e⟩ := extract (left_ne_zero_of_mul hf)
    have cc : (C c⁻¹ * C c : ℚ[X]) = 1 := by rw [← C_mul, inv_mul_cancel₀ hc, C_1]
    have e1 : C c⁻¹ * g = k.map (algebraMap ℤ ℚ) := by rw [e, ← mul_assoc, cc, one_mul]
    have e2 : (C c⁻¹ * g) * (C c * h) = g * h := by linear_combination g * h * cc
    refine ⟨c, hc, ?_, descend hk ?_, e2⟩
    · rw [e1, whole_iff]
      exact ⟨k, rfl⟩
    · rw [← e1, e2]
      exact w

end Arche.Developments.HiddenSix.Claim4

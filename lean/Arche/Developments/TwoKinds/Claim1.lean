import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.TwoKinds.Claim1

/-!
Certificate for the claim `m1` of `dev.ring.content.inheritance.two-kinds`.

`f.coeff 0` is the constant coefficient of the polynomial `f`.
-/

open Polynomial

/-- `p` is one of the polynomials `2f + Xg`. -/
def IsCombination (p : ℤ[X]) : Prop := ∃ f g : ℤ[X], p = 2 * f + X * g

/-- The combinations are the polynomials with even constant coefficient. -/
theorem isCombination_iff (p : ℤ[X]) : IsCombination p ↔ Even (p.coeff 0) := by
  constructor
  · rintro ⟨f, g, rfl⟩
    rw [coeff_add, coeff_X_mul_zero, add_zero, mul_coeff_zero, coeff_ofNat_zero]
    exact even_two_mul _
  · rintro ⟨c, hc⟩
    refine ⟨C c, p.divX, ?_⟩
    conv_lhs => rw [← X_mul_divX_add p, hc]
    rw [C_add]
    ring

/-- Only `1` and `-1` divide both `2` and `X`. -/
theorem common_divisor (d : ℤ[X]) : d ∣ 2 ∧ d ∣ X ↔ d = 1 ∨ d = -1 := by
  constructor
  · rintro ⟨h2, hX⟩
    have h0 : d.natDegree = 0 := by
      have := natDegree_le_of_dvd h2 two_ne_zero
      simpa using this
    obtain ⟨c, rfl⟩ := natDegree_eq_zero.1 h0
    have h1 : c ∣ 1 := by simpa using (C_dvd_iff_dvd_coeff _ _).1 hX 1
    rcases Int.isUnit_iff.1 (isUnit_of_dvd_one h1) with rfl | rfl <;> simp
  · rintro (rfl | rfl)
    · exact ⟨one_dvd _, one_dvd _⟩
    · exact ⟨neg_dvd.2 (one_dvd _), neg_dvd.2 (one_dvd _)⟩

/-- The claim `m1`. -/
theorem certificate :
    -- only `1` and `-1` divide both `2` and `X`
    (∀ d : ℤ[X], d ∣ 2 ∧ d ∣ X ↔ d = 1 ∨ d = -1) ∧
    -- `1` is not of the form `2f + Xg`
    (¬ ∃ f g : ℤ[X], 1 = 2 * f + X * g) ∧
    -- the polynomials `2f + Xg` form an ideal, the one with the generators `2` and `X`
    (∀ p : ℤ[X], p ∈ Ideal.span {2, X} ↔ ∃ f g : ℤ[X], p = 2 * f + X * g) ∧
    -- they are the polynomials with even constant coefficient
    (∀ p : ℤ[X], (∃ f g : ℤ[X], p = 2 * f + X * g) ↔ Even (p.coeff 0)) ∧
    -- they are not the multiples of a single polynomial
    ¬ ∃ d : ℤ[X], ∀ p : ℤ[X], (∃ f g : ℤ[X], p = 2 * f + X * g) ↔ d ∣ p := by
  have h1 : ¬ IsCombination 1 := by
    rw [isCombination_iff, coeff_one, ite_eq_left rfl]
    decide
  refine ⟨common_divisor, h1, fun p => ?_, isCombination_iff, ?_⟩
  · rw [Ideal.mem_span_pair]
    exact ⟨fun ⟨f, g, h⟩ => ⟨f, g, by rw [← h]; ring⟩, fun ⟨f, g, h⟩ => ⟨f, g, by rw [h]; ring⟩⟩
  · rintro ⟨d, hd⟩
    have h : d = 1 ∨ d = -1 := (common_divisor d).1
      ⟨(hd 2).1 ⟨1, 0, by ring⟩, (hd X).1 ⟨0, 1, by ring⟩⟩
    refine h1 ((hd 1).2 ?_)
    rcases h with rfl | rfl
    · exact one_dvd _
    · exact neg_dvd.2 (one_dvd _)

end Arche.Developments.TwoKinds.Claim1

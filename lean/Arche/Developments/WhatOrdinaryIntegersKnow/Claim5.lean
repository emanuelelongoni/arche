import Arche.Developments.WhatOrdinaryIntegersKnow.Claim1
import Mathlib.Analysis.Complex.Polynomial.Basic

set_option autoImplicit false

namespace Arche.Developments.WhatOrdinaryIntegersKnow.Claim5

/-!
Certificate for the claim `m5` of `dev.nt.whole.norm.what-ordinary-integers-know`, stated in the
section "What it does not know".

"Algebraic integer" is `IsIntegral ℤ`: a root of a monic polynomial with integer coefficients.
-/

open Complex Polynomial

/-- `X³ + X/2 + 1` has no rational root. -/
theorem no_root (x : ℚ) : x ^ 3 + 0 * x ^ 2 + 1 / 2 * x + 1 ≠ 0 := by
  intro h
  -- `y = 2x` satisfies `y³ + 2y + 8 = 0`, so it is an integer
  have hy : (2 * x) ^ 3 + 2 * (2 * x) + 8 = 0 := by linear_combination 8 * h
  have whole : IsIntegral ℤ (2 * x) := by
    refine ⟨X ^ 3 + C 2 * X + C 8, by monicity!, ?_⟩
    simpa using hy
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp whole
  rw [← hn, eq_intCast] at hy
  have hz : n ^ 3 + 2 * n + 8 = 0 := by exact_mod_cast hy
  have h1 : n < 0 := by
    by_contra hc
    have : 0 ≤ n := by omega
    have : 0 ≤ n ^ 3 := by positivity
    omega
  have h2 : -2 < n := by
    by_contra hc
    have : n ≤ -2 := by omega
    nlinarith [sq_nonneg n, sq_nonneg (n - 2)]
  obtain rfl : n = -1 := by omega
  norm_num at hz

/-- The claim `m5`. -/
theorem certificate :
    ((3 + 4 * I) / 5 = (2 + I) / (2 - I) ∧
      ¬ IsIntegral ℤ ((3 + 4 * I) / 5) ∧
      (3 + 4 * I) / 5 * ((3 - 4 * I) / 5) = 1 ∧
      (3 + 4 * I) / 5 + (3 - 4 * I) / 5 = 6 / 5) ∧
    -- neither of `2 + i`, `2 - i` is the other times some `a + bi` with integers `a` and `b`
    (¬ ∃ a b : ℤ, 2 + I = (2 - I) * (a + b * I)) ∧
    (¬ ∃ a b : ℤ, 2 - I = (2 + I) * (a + b * I)) ∧
    -- the cubic polynomial
    Irreducible (X ^ 3 + C (1 / 2) * X + 1 : ℚ[X]) ∧
    ∀ z : ℂ, z ^ 3 + z / 2 + 1 = 0 → ¬ IsIntegral ℤ z := by
  have eq : (X ^ 3 + C (1 / 2) * X + 1 : ℚ[X]) = X ^ 3 + C 0 * X ^ 2 + C (1 / 2) * X + C 1 := by
    simp
  have rootOf (z : ℂ) (hz : z ^ 3 + z / 2 + 1 = 0) :
      aeval z (X ^ 3 + C 0 * X ^ 2 + C (1 / 2) * X + C 1 : ℚ[X]) = 0 := by
    simp
    linear_combination hz
  have sum : (3 + 4 * I) / 5 + (3 - 4 * I) / 5 = 6 / 5 := by ring
  have ne : 2 - I ≠ 0 := fun h => by simpa using congrArg im h
  refine ⟨⟨?_, fun h => ?_, by linear_combination (-16 / 25) * I_sq, sum⟩, ?_, ?_, ?_, ?_⟩
  · rw [eq_div_iff ne]
    linear_combination (-4 / 5) * I_sq
  · -- the conjugate would be an algebraic integer too, and so would the sum `6/5`
    have h' : IsIntegral ℤ ((3 - 4 * I) / 5) := by
      have := h.map (starRingEnd ℂ).toIntAlgHom
      have e : (starRingEnd ℂ).toIntAlgHom ((3 + 4 * I) / 5) = (3 - 4 * I) / 5 := by
        change (starRingEnd ℂ) ((3 + 4 * I) / 5) = _
        rw [map_div₀, map_add, map_mul, map_ofNat, map_ofNat, map_ofNat, conj_I]
        ring
      rwa [e] at this
    have s := h.add h'
    rw [sum, show (6 / 5 : ℂ) = algebraMap ℚ ℂ (6 / 5) by simp,
      isIntegral_algebraMap_iff] at s
    obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp s
    have h5 : (5 * n : ℚ) = 6 := by
      have : (n : ℚ) = 6 / 5 := hn
      rw [this]
      norm_num
    have : 5 * n = 6 := by exact_mod_cast h5
    omega
  · rintro ⟨a, b, h⟩
    have hr := congrArg re h
    have hi := congrArg im h
    simp at hr hi
    have hr' : 2 = 2 * a + b :=
      Int.cast_injective (α := ℝ) (by push_cast; linarith)
    have hi' : 1 = 2 * b + -a :=
      Int.cast_injective (α := ℝ) (by push_cast; linarith)
    omega
  · rintro ⟨a, b, h⟩
    have hr := congrArg re h
    have hi := congrArg im h
    simp at hr hi
    have hr' : 2 = 2 * a - b :=
      Int.cast_injective (α := ℝ) (by push_cast; linarith)
    have hi' : -1 = 2 * b + a :=
      Int.cast_injective (α := ℝ) (by push_cast; linarith)
    omega
  · -- irreducible: a polynomial of degree 3 without a rational root
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ
      (X ^ 3 + C 0 * X ^ 2 + C (1 / 2) * X + C 1 : ℚ[X]) (by
        have : (X ^ 3 + C 0 * X ^ 2 + C (1 / 2) * X + C 1 : ℚ[X]).degree = 3 := by compute_degree!
        rw [this]
        norm_num)
    rw [eq]
    exact (Claim1.minpoly_cubic 0 (1 / 2) 1 z no_root hz).1
  · intro z hz whole
    obtain ⟨n, hn⟩ := Claim1.coeff_integer whole 1
    rw [(Claim1.minpoly_cubic 0 (1 / 2) 1 z no_root (rootOf z hz)).2] at hn
    simp [coeff_one] at hn
    have h2 : (2 * n : ℚ) = 1 := by rw [← hn]; norm_num
    have : 2 * n = 1 := by exact_mod_cast h2
    omega

end Arche.Developments.WhatOrdinaryIntegersKnow.Claim5

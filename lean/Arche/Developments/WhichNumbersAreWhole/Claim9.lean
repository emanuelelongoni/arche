import Mathlib.Algebra.Polynomial.SpecificDegree
import Arche.Lessons.Characters.Integers

set_option autoImplicit false

namespace Arche.Developments.WhichNumbersAreWhole.Claim9

/-!
Certificate for the claim `m9` of `dev.nt.whole.powers.which-numbers-are-whole`, stated in the
problem "When all roots stay on the circle".

`IsIntegral ℤ α` says that `α` is a root of a polynomial with integer coefficients and leading
coefficient 1. `minpoly ℚ α` is the minimal polynomial of `α` over the rational numbers. The first
part is Mathlib's form of Kronecker's theorem, applied to the field `ℚ(α)`.
-/

open Polynomial IntermediateField

/-- If all roots of the minimal polynomial of a whole number have the absolute value 1, a power of
the number is 1. -/
theorem kronecker {α : ℂ} (ha : IsIntegral ℤ α)
    (h : ∀ z : ℂ, aeval z (minpoly ℚ α) = 0 → ‖z‖ = 1) : ∃ k : ℕ, 1 ≤ k ∧ α ^ k = 1 := by
  have haq : IsIntegral ℚ α := ha.tower_top
  have : FiniteDimensional ℚ ℚ⟮α⟯ := adjoin.finiteDimensional haq
  have : NumberField ℚ⟮α⟯ := ⟨⟩
  have hg : IsIntegral ℤ (AdjoinSimple.gen ℚ α) := by
    refine (isIntegral_algHom_iff (ℚ⟮α⟯.val.restrictScalars ℤ) Subtype.val_injective).1 ?_
    simpa using ha
  obtain ⟨k, hk, hp⟩ := NumberField.Embeddings.pow_eq_one_of_norm_eq_one ℚ⟮α⟯ ℂ hg fun φ => by
    apply h
    have h1 := aeval_algHom_apply φ.toRatAlgHom (AdjoinSimple.gen ℚ α) (minpoly ℚ α)
    have h2 : aeval (AdjoinSimple.gen ℚ α) (minpoly ℚ α) = 0 := by
      rw [← minpoly_gen ℚ α]
      exact minpoly.aeval _ _
    rw [h2, map_zero] at h1
    exact h1
  exact ⟨k, hk, by simpa using congrArg (algebraMap ℚ⟮α⟯ ℂ) hp⟩

/-- The number `(3 + 4i)/5`. -/
noncomputable def w : ℂ := (3 + 4 * Complex.I) / 5

/-- Its minimal polynomial. -/
theorem minpoly_w : minpoly ℚ w = X ^ 2 - C (6 / 5) * X + 1 := by
  have hm : (X ^ 2 - C (6 / 5) * X + 1 : ℚ[X]).Monic := by monicity!
  have hd : (X ^ 2 - C (6 / 5) * X + 1 : ℚ[X]).natDegree = 2 := by compute_degree!
  refine (minpoly.eq_of_irreducible_of_monic ?_ ?_ hm).symm
  · rw [hm.irreducible_iff_roots_eq_zero_of_degree_le_three hd.ge (by omega)]
    refine Multiset.eq_zero_of_forall_notMem fun q hq => ?_
    have h := (mem_roots'.1 hq).2
    simp only [IsRoot.def, eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C, eval_one] at h
    nlinarith [sq_nonneg (q - 3 / 5)]
  · simp only [map_add, map_sub, map_pow, aeval_X, map_mul, aeval_C, map_one, eq_ratCast, w]
    push_cast
    linear_combination (16 / 25 : ℂ) * Complex.I_sq

/-- The roots of this polynomial are `(3 + 4i)/5` and `(3 - 4i)/5`. -/
theorem roots_w (z : ℂ) :
    aeval z (minpoly ℚ w) = 0 ↔ z = (3 + 4 * Complex.I) / 5 ∨ z = (3 - 4 * Complex.I) / 5 := by
  rw [minpoly_w, ← sub_eq_zero (b := (3 + 4 * Complex.I) / 5),
    ← sub_eq_zero (b := (3 - 4 * Complex.I) / 5), ← mul_eq_zero]
  simp only [map_add, map_sub, map_pow, aeval_X, map_mul, aeval_C, map_one, eq_ratCast]
  push_cast
  have h : z ^ 2 - 6 / 5 * z + 1 =
      (z - (3 + 4 * Complex.I) / 5) * (z - (3 - 4 * Complex.I) / 5) := by
    linear_combination (16 / 25 : ℂ) * Complex.I_sq
  rw [h]

theorem norm_w {z : ℂ} (hz : aeval z (minpoly ℚ w) = 0) : ‖z‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm]
  rcases (roots_w z).1 hz with rfl | rfl <;> norm_num [Complex.normSq_apply]

/-- `(3 + 4i)/5` is not whole: the sum of it and its conjugate is `6/5`. -/
theorem not_whole : ¬ IsIntegral ℤ w := by
  intro h
  have hc : IsIntegral ℤ (starRingEnd ℂ w) := h.map (Complex.conjAe.toAlgHom.restrictScalars ℤ)
  have hs : IsIntegral ℤ ((6 / 5 : ℚ) : ℂ) := by
    convert h.add hc using 1
    simp only [w, map_div₀, map_add, map_mul, Complex.conj_I, map_ofNat]
    push_cast
    ring
  obtain ⟨m, hm⟩ := Arche.Lessons.Characters.Integers.integers.2.2 _ hs
  have h2 : (5 * m : ℚ) = 6 := by rw [hm]; norm_num
  have h3 : 5 * m = 6 := by exact_mod_cast h2
  omega

/-- The claim `m9`. -/
theorem certificate :
    -- a whole number for which all complex roots of the minimal polynomial have the absolute value 1
    -- has a power with an exponent `k ≥ 1` that is 1
    (∀ α : ℂ, IsIntegral ℤ α → (∀ z : ℂ, aeval z (minpoly ℚ α) = 0 → ‖z‖ = 1) →
      ∃ k : ℕ, 1 ≤ k ∧ α ^ k = 1) ∧
    -- the minimal polynomial of `(3 + 4i)/5` is `X² - (6/5) X + 1`
    minpoly ℚ ((3 + 4 * Complex.I) / 5) = X ^ 2 - C (6 / 5) * X + 1 ∧
    -- its roots are `(3 + 4i)/5` and `(3 - 4i)/5`, and they have the absolute value 1
    (∀ z : ℂ, aeval z (X ^ 2 - C (6 / 5) * X + 1 : ℚ[X]) = 0 ↔
      z = (3 + 4 * Complex.I) / 5 ∨ z = (3 - 4 * Complex.I) / 5) ∧
    (∀ z : ℂ, aeval z (X ^ 2 - C (6 / 5) * X + 1 : ℚ[X]) = 0 → ‖z‖ = 1) ∧
    -- the number is not whole
    ¬ IsIntegral ℤ ((3 + 4 * Complex.I) / 5) ∧
    -- and no power of it with an exponent `k ≥ 1` is 1
    (∀ k : ℕ, 1 ≤ k → ((3 + 4 * Complex.I) / 5) ^ k ≠ 1) := by
  refine ⟨fun α => kronecker, minpoly_w, ?_, ?_, not_whole, fun k hk h => not_whole ?_⟩
  · rw [← minpoly_w]; exact roots_w
  · rw [← minpoly_w]; exact fun z => norm_w
  · exact ⟨X ^ k - C 1, monic_X_pow_sub_C 1 (by omega), by simp [w, h]⟩

end Arche.Developments.WhichNumbersAreWhole.Claim9

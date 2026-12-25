import Arche.Lessons.First.W7Extensions.FourNumbers
import Arche.Lessons.First.W7Extensions.MinimalPolynomial
import Mathlib.Algebra.Polynomial.SpecificDegree

set_option autoImplicit false

namespace Arche.Developments.OneEquationOrNone.Claim5

/-!
Certificate for the claim `m5` of `dev.fld.extensions.one-element.one-equation-or-none`, stated in
the section "Four ways to be the shortest". That the polynomial of degree 4 is irreducible is
proved as in the reading, by the degree of the field that `√2 + √3` generates.
-/

open Polynomial Module IntermediateField
open Arche.Lessons.First.W7Extensions

/-- The claim `m5`. `ℚ⟮s⟯` is the smallest field that contains `ℚ` and `s`. -/
theorem certificate :
    -- the calculations with `s = √2 + √3`
    (∀ s : ℝ, s = √2 + √3 →
      s ^ 2 = 5 + 2 * √6 ∧ (s ^ 2 - 5) ^ 2 = 24 ∧ s ^ 4 - 10 * s ^ 2 + 1 = 0 ∧
      s ^ 3 = 11 * √2 + 9 * √3 ∧ √2 = (s ^ 3 - 9 * s) / 2 ∧
      -- the field `ℚ(s)` consists of the numbers `w + x√2 + y√3 + z√6`
      ∀ r : ℝ, r ∈ ℚ⟮s⟯ ↔ ∃ w x y z : ℚ, r = w + x * √2 + y * √3 + z * √6) ∧
    -- `X⁴ - 10X² + 1` is irreducible over `ℚ`
    Irreducible (X ^ 4 - 10 * X ^ 2 + 1 : ℚ[X]) ∧
    -- `(X² - 2)(X² - 3)` has no rational root
    (∀ q : ℚ, ((X ^ 2 - 2) * (X ^ 2 - 3) : ℚ[X]).eval q ≠ 0) ∧
    -- over every field, a polynomial of degree 2 or 3 without a root is irreducible
    (∀ (K : Type*) [Field K] (f : K[X]), f.natDegree = 2 ∨ f.natDegree = 3 →
      (∀ x : K, f.eval x ≠ 0) → Irreducible f) := by
  have sq2 := FourNumbers.sq2
  have sq3 := FourNumbers.sq3
  have r6 := FourNumbers.root6
  have e2 : (√2 + √3 : ℝ) ^ 2 = 5 + 2 * √6 := by
    rw [r6]
    linear_combination sq2 + sq3
  have e4 : (√2 + √3 : ℝ) ^ 4 - 10 * (√2 + √3) ^ 2 + 1 = 0 := by
    have : √(6 : ℝ) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    linear_combination ((√2 + √3) ^ 2 - 5 + 2 * √6) * e2 + 4 * this
  have e3 : (√2 + √3 : ℝ) ^ 3 = 11 * √2 + 9 * √3 := by
    linear_combination (√2 + 3 * √3) * sq2 + (3 * √2 + √3) * sq3
  have half : (√2 : ℝ) = ((√2 + √3) ^ 3 - 9 * (√2 + √3)) / 2 := by
    rw [e3]
    ring
  -- `√2` and `√3` lie in `ℚ(s)`, so this field is `ℚ(√2, √3)`
  have ms : (√2 + √3 : ℝ) ∈ ℚ⟮(√2 + √3 : ℝ)⟯ := mem_adjoin_simple_self ℚ _
  have m2 : (√2 : ℝ) ∈ ℚ⟮(√2 + √3 : ℝ)⟯ := by
    have : ((√2 + √3) ^ 3 - 9 * (√2 + √3)) / 2 ∈ ℚ⟮(√2 + √3 : ℝ)⟯ :=
      div_mem (sub_mem (pow_mem ms 3) (mul_mem (ofNat_mem _ 9) ms)) (ofNat_mem _ 2)
    rwa [← half] at this
  have m3 : (√3 : ℝ) ∈ ℚ⟮(√2 + √3 : ℝ)⟯ := by
    have := sub_mem ms m2
    rwa [add_sub_cancel_left] at this
  have same : ℚ⟮(√2 + √3 : ℝ)⟯ = FourNumbers.L := by
    apply le_antisymm
    · rw [adjoin_simple_le_iff]
      exact add_mem (subset_adjoin ℚ _ (by simp)) (subset_adjoin ℚ _ (by simp))
    · rw [adjoin_le_iff]
      rintro _ (rfl | rfl)
      · exact m2
      · exact m3
  have mem (r : ℝ) :
      r ∈ ℚ⟮(√2 + √3 : ℝ)⟯ ↔ ∃ w x y z : ℚ, r = w + x * √2 + y * √3 + z * √6 := by
    rw [same]
    constructor
    · intro hr
      obtain ⟨b, h0, h1, h2, h3⟩ := FourNumbers.basis
      have := congrArg Subtype.val (b.sum_repr ⟨r, hr⟩)
      simp only [Fin.sum_univ_four, IntermediateField.coe_add, IntermediateField.coe_smul, h0, h1,
        h2, h3] at this
      simp only [Rat.smul_def, mul_one] at this
      exact ⟨_, _, _, _, this.symm⟩
    · rintro ⟨w, x, y, z, rfl⟩
      rw [← same, r6]
      have rat (q : ℚ) : (q : ℝ) ∈ ℚ⟮(√2 + √3 : ℝ)⟯ :=
        IntermediateField.algebraMap_mem _ q
      exact add_mem (add_mem (add_mem (rat w) (mul_mem (rat x) m2)) (mul_mem (rat y) m3))
        (mul_mem (rat z) (mul_mem m2 m3))
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro s rfl
    exact ⟨e2, by linear_combination e4, e4, e3, half, mem⟩
  · -- the fourth test: the degree is that of the field
    have deg : (X ^ 4 - 10 * X ^ 2 + 1 : ℚ[X]).natDegree = 4 := by compute_degree!
    have monic : (X ^ 4 - 10 * X ^ 2 + 1 : ℚ[X]).Monic := by monicity!
    have root : aeval (√2 + √3 : ℝ) (X ^ 4 - 10 * X ^ 2 + 1 : ℚ[X]) = 0 := by
      simpa [map_ofNat (aeval (R := ℚ) (√2 + √3 : ℝ)) 10] using e4
    refine ((MinimalPolynomial.minimal_polynomial _ _ monic root).1.out 3 4).mpr ?_
    rw [deg, same]
    exact FourNumbers.four_numbers.2.2.2.2.1.symm
  · intro q hq
    simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_ofNat, mul_eq_zero, sub_eq_zero] at hq
    rcases hq with h | h
    · exact FourNumbers.ns2 ⟨q, by rw [← h, sq]⟩
    · exact FourNumbers.ns3 ⟨q, by rw [← h, sq]⟩
  · intro K _ f hf h
    exact irreducible_of_degree_le_three_of_not_isRoot
      (by rcases hf with e | e <;> rw [e] <;> decide) h

end Arche.Developments.OneEquationOrNone.Claim5

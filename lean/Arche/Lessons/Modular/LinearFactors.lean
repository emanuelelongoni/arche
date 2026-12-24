import Mathlib

open Polynomial Finset
namespace Arche.Lessons.Modular.LinearFactors

noncomputable def factors (R : Type) [CommRing R] (n : ℕ) : R[X] :=
  ∏ i ∈ range n, (X - C ((i + 1 : ℕ) : R))

variable (p : ℕ) [hp : Fact p.Prime]

/-- Step 1. Both leading terms are exactly X^(p-1). -/
private lemma cancellation (hn : p - 1 ≠ 0) :
    ((X ^ (p-1) - 1 : (ZMod p)[X]) - factors (ZMod p) (p-1)).natDegree < p-1 := by
  apply IsMonicOfDegree.natDegree_sub_lt hn
  · exact ⟨by simpa using (natDegree_X_pow_sub_C (n := p-1) (1 : ZMod p)),
      by simpa using monic_X_pow_sub_C (1 : ZMod p) hn⟩
  · unfold factors
    constructor
    · rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
      simp only [natDegree_X_sub_C, sum_const, card_range, smul_eq_mul, mul_one]
    · exact monic_prod_X_sub_C (fun i : ℕ => ((i+1 : ℕ) : ZMod p)) _

/-- Step 2. A unit's representative selects the factor that vanishes. -/
private lemma vanishes (u : (ZMod p)ˣ) :
    eval (u : ZMod p) (X ^ (p-1) - 1 - factors (ZMod p) (p-1)) = 0 := by
  have ha := ZMod.val_lt (u : ZMod p)
  have hb : (u : ZMod p).val ≠ 0 := by
    intro h
    apply u.ne_zero
    rw [← ZMod.natCast_zmod_val (u : ZMod p), h, Nat.cast_zero]
  have hz : eval (u : ZMod p) (factors (ZMod p) (p-1)) = 0 := by
    unfold factors
    rw [eval_prod]
    apply prod_eq_zero (mem_range.mpr (show (u : ZMod p).val - 1 < p-1 by omega))
    rw [Nat.sub_add_cancel (by omega), ZMod.natCast_zmod_val]
    simp
  rw [eval_sub, hz, eval_sub, eval_pow, eval_X, ZMod.pow_card_sub_one_eq_one u.ne_zero]
  simp

/-- nt.modular.linear-factors.proof, both the field identity and integer divisibility. -/
theorem linearFactors :
    (X ^ (p-1) - 1 : (ZMod p)[X]) = factors (ZMod p) (p-1) ∧
    ∀ i : ℕ, 1 ≤ i → i ≤ p-2 → (p : ℤ) ∣ (factors ℤ (p-1)).coeff i := by
  have hp2 := hp.out.two_le
  have bound := cancellation p (by omega)
  have roots := vanishes p
  -- Step 3. Count distinct values of the injective coercion.
  have h : (X ^ (p-1) - 1 : (ZMod p)[X]) = factors (ZMod p) (p-1) := by
    apply sub_eq_zero.mp
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ Units.val_injective roots
    simpa only [ZMod.card_units] using bound
  refine ⟨h, ?_⟩
  -- Step 4. Reduction commutes with the product and coefficient extraction.
  intro i hi hj
  have red : (factors ℤ (p-1)).map (Int.castRingHom (ZMod p)) =
      factors (ZMod p) (p-1) := by
    unfold factors
    rw [Polynomial.map_prod]
    simp
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  change Int.castRingHom (ZMod p) _ = _
  rw [← coeff_map, red, ← h, coeff_sub, coeff_X_pow, coeff_one]
  simp [show i ≠ p-1 by omega, show i ≠ 0 by omega]

/-- grp.foundations.wilson-theorem.proof-constant-term-of-a-polynomial -/
theorem wilson : (Nat.factorial (p-1) : ZMod p) = -1 := by
  have hp2 := hp.out.two_le
  have hn : p-1 ≠ 0 := by omega
  have constant : (-1 : ZMod p)^(p-1) * (Nat.factorial (p-1) : ZMod p) = -1 := by
    have h := congrArg (eval (0 : ZMod p)) (linearFactors p).1.symm
    rw [factors, eval_prod, eval_sub, eval_pow, eval_X, zero_pow hn, eval_one, zero_sub] at h
    rw [Nat.factorial_eq_prod_range_add_one, Nat.cast_prod]
    simpa only [eval_sub, eval_X, eval_C, zero_sub, prod_neg, card_range] using h
  have sign : (-1 : ZMod p)^(p-1) = 1 := by
    by_cases h : p = 2
    · subst p
      decide +revert
    exact (hp.out.even_sub_one h).neg_one_pow
  rwa [sign, one_mul] at constant

end Arche.Lessons.Modular.LinearFactors

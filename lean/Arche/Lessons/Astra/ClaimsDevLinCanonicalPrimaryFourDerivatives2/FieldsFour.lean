import Mathlib

set_option autoImplicit false
noncomputable section

namespace Arche.Lessons.Astra.ClaimsDevLinCanonicalPrimaryFourDerivatives2.FieldsFour

open Polynomial UniqueFactorizationMonoid
open scoped Classical

/-- Count the monic irreducible factors only once each, as in primary decomposition. -/
def pieces (K : Type) [Field K] : ℕ :=
  (normalizedFactors ((X : K[X]) ^ 4 - 1)).toFinset.card

variable {K : Type} [Field K]

private def lin (a : K) := X - C a

private lemma lin_inj : Function.Injective (lin (K := K)) := by
  intro a b h
  exact C_injective (sub_right_injective h)

private lemma two (a b : K) :
    normalizedFactors (lin a * lin b) = {lin a, lin b} := by
  unfold lin
  rw [normalizedFactors_mul (monic_X_sub_C a).ne_zero (monic_X_sub_C b).ne_zero,
    normalizedFactors_irreducible (irreducible_X_sub_C a),
    normalizedFactors_irreducible (irreducible_X_sub_C b),
    (monic_X_sub_C a).normalize_eq_self, (monic_X_sub_C b).normalize_eq_self]
  rfl

private lemma initial :
    normalizedFactors ((X : K[X]) ^ 4 - 1) =
      {lin (1 : K), lin (-1 : K)} + normalizedFactors (X^2 + C (1 : K)) := by
  have h : (X : K[X])^4 - 1 = lin (1 : K) * lin (-1 : K) * (X^2 + C (1 : K)) := by
    simp [lin]; ring
  erw [h, normalizedFactors_mul (mul_ne_zero (monic_X_sub_C (1 : K)).ne_zero
    (monic_X_sub_C (-1 : K)).ne_zero) (monic_X_pow_add_C (1 : K) (by decide : 2 ≠ 0)).ne_zero,
    two]

private lemma four (a : K) (ha : a^2 = -1) :
    normalizedFactors ((X : K[X]) ^ 4 - 1) =
      {lin (1 : K), lin (-1 : K), lin a, lin (-a)} := by
  have h : X^2 + C (1 : K) = lin a * lin (-a) := by
    unfold lin
    rw [map_neg, sub_neg_eq_add, mul_comm (X - C a), ← sq_sub_sq, ← map_pow, ha, map_neg, sub_neg_eq_add]
  rw [initial, h, two]
  rfl

private lemma split (a : K) (ha : a^2 = -1) (hne : (1 : K) ≠ -1) : pieces K = 4 := by
  have h₁ : (1 : K) ≠ a := by rintro rfl; exact hne (by simpa using ha)
  have h₂ : (-1 : K) ≠ a := by rintro rfl; exact hne (by simpa using ha)
  have h₃ : a ≠ -a := by
    intro e
    apply hne
    calc
      (1 : K) = -a^2 := by rw [ha, neg_neg]
      _ = a * (-a) := by ring
      _ = -1 := by rw [← e, ← sq, ha]
  unfold pieces
  rw [four a ha, Multiset.toFinset_card_of_nodup]
  · simp
  · simp [lin_inj.eq_iff, hne, h₁, h₂, h₃, show (1 : K) ≠ -a from
      fun e => h₂ (by simpa using congrArg Neg.neg e)]

private lemma three (hi : Irreducible (X^2 + C (1 : K))) (hne : (1 : K) ≠ -1) :
    pieces K = 3 := by
  have hm := monic_X_pow_add_C (1 : K) (by decide : 2 ≠ 0)
  have hdeg (a : K) : lin a ≠ X^2 + C (1 : K) := by
    intro e
    have := congrArg natDegree e
    simp [lin] at this
  unfold pieces
  rw [initial, normalizedFactors_irreducible hi, hm.normalize_eq_self]
  change ({lin (1 : K), lin (-1 : K), X^2 + C (1 : K)} : Multiset K[X]).toFinset.card = 3
  rw [Multiset.toFinset_card_of_nodup]
  · simp
  · simp [lin_inj.eq_iff, hne]
    simpa using And.intro (hdeg 1) (hdeg (-1))

private lemma rational : pieces ℚ = 3 := by
  have hm := monic_X_pow_add_C (1 : ℚ) (by decide : 2 ≠ 0)
  have hi : Irreducible (X^2 + C (1 : ℚ)) := by
    rw [irreducible_iff_roots_eq_zero_of_degree_le_three
      (by simp) (by simp),
      roots_eq_zero_iff_not_isRoot hm.ne_zero]
    intro x h
    simp [IsRoot] at h
    nlinarith [sq_nonneg x]
  exact three hi (by norm_num)

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem over_which_field :
    pieces ℚ = 3 ∧ pieces ℂ = 4 ∧ pieces (ZMod 5) = 4 ∧ pieces (ZMod 2) = 1 := by
  refine ⟨rational, split Complex.I Complex.I_sq (by norm_num),
    split (2 : ZMod 5) (by decide) (by decide), ?_⟩
  unfold pieces
  rw [four (1 : ZMod 2) (by decide), show (-1 : ZMod 2) = 1 by decide]
  simp

end Arche.Lessons.Astra.ClaimsDevLinCanonicalPrimaryFourDerivatives2.FieldsFour

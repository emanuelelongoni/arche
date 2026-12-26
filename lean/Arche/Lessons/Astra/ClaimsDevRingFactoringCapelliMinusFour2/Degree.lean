import Arche.Lessons.Next.N1Factoring.OneEdge
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.Minpoly.Field

namespace Arche.Lessons.Astra.ClaimsDevRingFactoringCapelliMinusFour2.Degree

open Polynomial Arche.Lessons.Next.N1Factoring.Weights
open Arche.Lessons.Next.N1Factoring.OneEdge

/-- The displayed polynomial is minimal, and no nonzero polynomial of lower degree vanishes. -/
def Least (x : ℝ) (n : ℕ) (a : ℚ) : Prop :=
  minpoly ℚ x = X ^ n - C a ∧
  IsLeast {d : ℕ | ∃ g : ℚ[X], g ≠ 0 ∧ g.natDegree = d ∧ aeval x g = 0} n

private theorem primePower (p k n : ℕ) (hp : p.Prime) (hn : 1 ≤ n) (hg : k.Coprime n) :
    Irreducible (X ^ n - C ((p : ℚ) ^ k)) := by
  let : Fact p.Prime := ⟨hp⟩
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have ha := neg_ne_zero.mpr (pow_ne_zero k hp0)
  rw [sub_eq_add_neg, ← map_neg]
  apply binomial (padic p) n hn _ ha
  rw [padic_ord p ha, padicValRat.neg, padicValRat.pow, padicValRat.self hp.one_lt, mul_one]
  exact hg

private theorem least {x : ℝ} {a : ℚ} {n : ℕ} (hn : n ≠ 0)
    (hr : x ^ n = a) (hi : Irreducible (X ^ n - C a)) : Least x n a := by
  have hr' : aeval x (X ^ n - C a : ℚ[X]) = 0 := by simp [hr]
  have hm := monic_X_pow_sub_C a hn
  have he := (minpoly.eq_of_irreducible_of_monic hi hr' hm).symm
  refine ⟨he, ⟨_, hm.ne_zero, natDegree_X_pow_sub_C _, hr'⟩, ?_⟩
  rintro _ ⟨g, hg, rfl, hroot⟩
  have h := natDegree_le_of_dvd (minpoly.dvd ℚ x hroot) hg
  rwa [he, natDegree_X_pow_sub_C] at h

noncomputable def root (a : ℝ) (n : ℕ) := a ^ (n⁻¹ : ℝ)

private theorem eqn (a : ℝ) (n : ℕ) (ha : 0 ≤ a) (hn : n ≠ 0) : root a n ^ n = a :=
  Real.rpow_inv_natCast_pow ha hn

theorem degree :
    Least (root 2 9) 9 2 ∧ Least (root 9 4) 2 3 ∧
    Least (root 4 5) 5 4 ∧ Least (root 25 6) 3 5 := by
  have h₄ := eqn 9 4 (by norm_num) (by decide)
  have h₆ := eqn 25 6 (by norm_num) (by decide)
  have h₆' : 0 ≤ root 25 6 := Real.rpow_nonneg (by norm_num) _
  refine ⟨least (by decide) ?_ ?_, least (by decide) ?_ ?_,
    least (by decide) ?_ ?_, least (by decide) ?_ ?_⟩
  · norm_num
    exact eqn 2 9 (by norm_num) (by decide)
  · simpa using primePower 2 1 9 Nat.prime_two (by decide) (by decide)
  · norm_num
    nlinarith [sq_nonneg (root 9 4)]
  · simpa using primePower 3 1 2 Nat.prime_three (by decide) (by decide)
  · norm_num
    exact eqn 4 5 (by norm_num) (by decide)
  · convert primePower 2 2 5 Nat.prime_two (by decide) (by decide) using 1
    norm_num
  · norm_num
    nlinarith [pow_nonneg h₆' 3]
  · simpa using primePower 5 1 3 (by decide) (by decide) (by decide)

end Arche.Lessons.Astra.ClaimsDevRingFactoringCapelliMinusFour2.Degree

import Arche.Lessons.Next.N1Factoring.OneEdge
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.Polynomial.RationalRoot

namespace Arche.Lessons.Astra.ClaimsDevRingFactoringOneEdgeATiltedLine2.Truth

open Polynomial Arche.Lessons.Next.N1Factoring.Weights
open Arche.Lessons.Next.N1Factoring.OneEdge

noncomputable def cubic : ℚ[X] := X ^ 3 + X + 1

private theorem irr : Irreducible cubic := by
  have hd : cubic.natDegree = 3 := by unfold cubic; compute_degree!
  refine irreducible_of_degree_le_three_of_not_isRoot (by rw [hd]; decide) fun x hx => ?_
  have h : x ^ 3 + x + 1 = 0 := by simpa [IsRoot, cubic] using hx
  have hi : IsIntegral ℤ x := by
    refine ⟨X ^ 3 + X + 1, by monicity!, ?_⟩
    rw [← aeval_def]
    simpa using h
  obtain ⟨n, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  have hn : n ^ 3 + n + 1 = 0 := by
    simp only [eq_intCast] at h
    exact_mod_cast h
  have hu : IsUnit n := IsUnit.of_mul_eq_one (-(n ^ 2 + 1)) (by linear_combination -hn)
  rcases Int.isUnit_iff.mp hu with rfl | rfl <;> norm_num at hn

/-- The cubic refutes both converses. For every prime all the plotted heights are
zero, and the point (1,0) lies strictly between (0,0) and (3,0). -/
theorem truth :
    (Irreducible cubic ∧ cubic.natDegree = 3 ∧ cubic.coeff 0 = 1 ∧
      cubic.coeff 1 = 1 ∧ cubic.coeff 3 = 1 ∧
      (∀ p : ℕ, p.Prime →
        (∀ i, cubic.coeff i ≠ 0 → padicValRat p (cubic.coeff i) = 0) ∧
        Int.gcd (padicValRat p (cubic.coeff 0) - padicValRat p (cubic.coeff 3)) 3 = 3) ∧
      ¬ ∃ g : ℚ[X], g ∣ cubic ∧ 0 < g.natDegree ∧ g.natDegree < cubic.natDegree) ∧
    (∀ f : ℚ[X], Irreducible (f.comp (X + 1)) ↔ Irreducible f) ∧
    (∀ n : ℕ, 1 ≤ n → Irreducible (X ^ n - C 2 : ℚ[X]) ∧
      (X ^ n - C 2 : ℚ[X]).natDegree = n ∧ (X ^ n - C 2 : ℚ[X]).coeff 0 ≠ 0) := by
  have h₀ : cubic.coeff 0 = 1 := by simp [cubic]
  have h₃ : cubic.coeff 3 = 1 := by simp [cubic, coeff_X, coeff_one]
  refine ⟨⟨irr, by unfold cubic; compute_degree!, h₀, by simp [cubic, coeff_one], h₃, ?_, ?_⟩, ?_, ?_⟩
  · intro p hp
    let : Fact p.Prime := ⟨hp⟩
    constructor
    · intro i hi
      have he : cubic.coeff i = 1 := by
        by_cases a : i = 0
        · exact a ▸ h₀
        by_cases b : i = 1
        · subst i; simp [cubic, coeff_one]
        by_cases c : i = 3
        · exact c ▸ h₃
        simp [cubic, coeff_X, coeff_one, a, b, c] at hi
      rw [he, padicValRat.one]
    · rw [h₀, h₃, sub_self]
      decide
  · rintro ⟨g, ⟨k, hk⟩, hg, hl⟩
    rcases irr.isUnit_or_isUnit hk with h | h
    · exact hg.ne' (natDegree_eq_zero_of_isUnit h)
    · have hne := irr.ne_zero
      rw [hk] at hne hl
      rw [natDegree_mul (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne),
        natDegree_eq_zero_of_isUnit h, add_zero] at hl
      exact lt_irrefl _ hl
  · intro f
    rw [← C_1, ← taylor_apply]
    exact MulEquiv.irreducible_iff (taylorEquiv (1 : ℚ)).toMulEquiv
  · intro n hn
    refine ⟨?_, natDegree_X_pow_sub_C _, ?_⟩
    · rw [sub_eq_add_neg, ← map_neg]
      apply binomial (padic 2) n hn _ (by norm_num)
      rw [padic_ord 2 (by norm_num), padicValRat.neg,
        show (2 : ℚ) = (↑(2 : ℕ) : ℚ) by norm_num, padicValRat.self (by decide)]
      simp
    · rw [coeff_sub, coeff_X_pow, coeff_C_zero, ite_eq_right (by omega)]
      norm_num

end Arche.Lessons.Astra.ClaimsDevRingFactoringOneEdgeATiltedLine2.Truth

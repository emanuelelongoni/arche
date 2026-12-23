import Mathlib
import Arche.Lessons.FiniteChance.Expectation

noncomputable section
namespace Arche.Lessons.FiniteChance.Deviations
open Finset Arche.Lessons.FiniteChance.Space

open Arche.Lessons.FiniteChance.Expectation
variable {Ω : Type} [Fintype Ω] (p : Law Ω)

/-- prob.finite.markov-chebyshev.proof (a), keeping the tail. -/
theorem markov (X : Ω → ℝ) (hx : ∀ i, 0 ≤ X i) {a : ℝ} (ha : 0 < a) :
    P p (fun i => a ≤ X i) ≤ E p X / a := by
  rw [le_div_iff₀ ha, mul_comm]
  unfold P
  rw [← scale]
  apply mono
  intro i
  split
  · simpa
  · simpa using hx i

/-- prob.finite.markov-chebyshev.proof (b), squaring deviations. -/
theorem chebyshev (X : Ω → ℝ) {a : ℝ} (ha : 0 < a) :
    P p (fun i => a ≤ |X i - E p X|) ≤ variance p X / a^2 := by
  refine le_trans (eventMono p ?_) (markov p (fun i => (X i - E p X)^2)
    (fun _ => sq_nonneg _) (pow_pos ha 2))
  intro i hi
  simpa using pow_le_pow_left₀ ha.le hi 2

/-- prob.finite.markov-chebyshev.proof (c), using only pairwise independence. -/
theorem weakLaw {n : ℕ} (hn : 0 < n) (X : Fin n → Ω → ℝ)
    (h : Pairwise fun i j => indep p (X i) (X j))
    {μ σ ε : ℝ} (hm : ∀ i, E p (X i) = μ) (hv : ∀ i, variance p (X i) ≤ σ^2)
    (he : 0 < ε) :
    P p (fun w => ε ≤ |(∑ i, X i w) / n - μ|) ≤ σ^2 / (n * ε^2) := by
  have hn' : 0 < (n : ℝ) := by positivity
  let S := fun w => ∑ i, X i w
  let M := fun w => S w / n
  have mean : E p M = μ := by
    simp only [M, div_eq_inv_mul, scale, S, sums p univ X, hm]
    simp [hn.ne']
  have v : variance p M = ((n:ℝ)⁻¹)^2 * variance p S := by
    unfold variance
    rw [← scale]
    simp only [M, div_eq_inv_mul, scale, ← mul_sub, mul_pow]
  have bound : variance p M ≤ σ^2 / n := by
    rw [v, show variance p S = _ from addVariance p X h]
    have b := sum_le_sum (s := univ) (fun i _ => hv i)
    refine (mul_le_mul_of_nonneg_left b (sq_nonneg _)).trans_eq ?_
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
  have c := chebyshev p M he
  rw [mean] at c
  exact c.trans ((div_le_div_of_nonneg_right bound (sq_nonneg _)).trans_eq
    (by ring))
/-- prob.finite.markov-chebyshev.proof, the two tails and the sample mean. -/
theorem bounds (X : Ω → ℝ) (a : ℝ) {n : ℕ} (Z : Fin n → Ω → ℝ) (μ σ ε : ℝ) :
    ((∀ i, 0 ≤ X i) → 0 < a → P p (fun i => a ≤ X i) ≤ E p X / a) ∧
    (0 < a → P p (fun i => a ≤ |X i - E p X|) ≤ variance p X / a^2) ∧
    (0 < n → (Pairwise fun i j => indep p (Z i) (Z j)) →
      (∀ i, E p (Z i) = μ) → (∀ i, variance p (Z i) ≤ σ^2) → 0 < ε →
      P p (fun w => ε ≤ |(∑ i, Z i w) / n - μ|) ≤ σ^2 / (n * ε^2)) :=
  ⟨fun h => markov p X h, chebyshev p X, fun hn h hm hv he => weakLaw p hn Z h hm hv he⟩

end Arche.Lessons.FiniteChance.Deviations

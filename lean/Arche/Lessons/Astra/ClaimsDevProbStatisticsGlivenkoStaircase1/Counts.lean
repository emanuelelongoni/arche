import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.NatCard

namespace Arche.Lessons.Astra.ClaimsDevProbStatisticsGlivenkoStaircase1.Counts

/-- An unordered sample is a multiset of observations. Its multiplicity function gives
the counts, so the stars and bars formula applies, including the empty sample. -/
theorem m4 :
    (∀ (α : Type*) [Fintype α] (n : ℕ), Fintype.card α = n →
      Nat.card {k : α → ℕ // ∑ i, k i = n} = Nat.choose (2 * n - 1) n) ∧
    Nat.choose 19 10 = 92378 ∧ Nat.choose 59 30 = 59132290782430712 := by
  refine ⟨?_, ?_, ?_⟩
  · intro α _ n h
    classical
    rw [← Nat.card_congr (Sym.equivNatSumOfFintype α n),
      Sym.natCard_sym_eq_choose, Nat.card_eq_fintype_card, h, two_mul]
  · rw [Nat.choose_eq_factorial_div_factorial (by decide)]
    decide
  · rw [Nat.choose_eq_factorial_div_factorial (by decide)]
    decide

end Arche.Lessons.Astra.ClaimsDevProbStatisticsGlivenkoStaircase1.Counts

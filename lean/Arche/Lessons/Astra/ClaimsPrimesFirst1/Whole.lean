import Arche.Lessons.Primes.Bertrand
namespace Arche.Lessons.Astra.ClaimsPrimesFirst1.Whole
open Set
noncomputable section
theorem certificate (n : ℕ) (hn : 2 ≤ n) :
    ¬ (harmonic n).isInt ∧ ¬ ∃ z : ℤ, (n.factorial : ℤ) = z^2 := by
  refine ⟨harmonic_not_int hn, fun h => ?_⟩
  have := (Arche.Lessons.Primes.Bertrand.factorialSquare n).1.mp h
  omega
end
end Arche.Lessons.Astra.ClaimsPrimesFirst1.Whole

import TauCeti.NumberTheory.LSeries.BoundaryConvergence.DirichletEulerProduct

namespace Arche.Lessons.Astra.TreatisesLoopsWavesPrimes.Primes

open Filter Finset
open scoped Topology

/-- Identify the value defined by ordinary ordered partial sums with the limit
of products taken in increasing prime order, without absolute convergence. -/
theorem ordered_product {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (hχ : χ ≠ 1) {l : ℂ}
    (hl : Tendsto (fun K : ℕ => ∑ n ∈ Icc 1 K, χ n / (n : ℂ)) atTop (𝓝 l)) :
    Tendsto (fun B : ℕ => ∏ p ∈ Nat.primesLE B, (1 - χ p / (p : ℂ))⁻¹) atTop (𝓝 l) := by
  rw [tendsto_nhds_unique hl (χ.tendsto_sum_Icc_div_LFunction_one hχ)]
  exact χ.tendsto_prod_primesLE_inv_LFunction_one hχ

end Arche.Lessons.Astra.TreatisesLoopsWavesPrimes.Primes

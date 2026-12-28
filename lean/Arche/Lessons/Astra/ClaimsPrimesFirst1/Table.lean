import Arche.Lessons.ElementaryPrimes.MultiplicationTable

namespace Arche.Lessons.Astra.ClaimsPrimesFirst1.Table

open Finset Filter Topology

theorem certificate :
    Tendsto (fun N : ℕ =>
      (((Icc 1 N ×ˢ Icc 1 N).image fun p : ℕ × ℕ => p.1 * p.2).card : ℝ) / (N:ℝ)^2)
      atTop (𝓝 0) :=
  Arche.Lessons.ElementaryPrimes.MultiplicationTable.multiplication_table.2

end Arche.Lessons.Astra.ClaimsPrimesFirst1.Table

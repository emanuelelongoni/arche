import Arche.Lessons.Rings.GaussianSplitting

namespace Arche.Lessons.Astra.TreatisesNew.Gaussian

/-- Grids, "Circles" and "The primes of the plane". Compare squared lengths,
so the inequality holds in the integers even for a zero remainder. -/
theorem circlesAndPrimes :
    (∀ α β : GaussianInt, α ≠ 0 → ∃ κ ρ : GaussianInt,
      β = κ * α + ρ ∧ ρ.re ^ 2 + ρ.im ^ 2 < α.re ^ 2 + α.im ^ 2) ∧
    (∀ I : Ideal GaussianInt, ∃ α : GaussianInt,
      I = Ideal.span {α} ∧ (I : Set GaussianInt) = {β | ∃ κ, β = κ * α}) ∧
    (∀ p : ℕ, p.Prime → p % 4 = 1 →
      ¬ Prime (p : GaussianInt) ∧ ∃ x y : ℕ, x ^ 2 + y ^ 2 = p) := by
  refine ⟨?_, ?_, ?_⟩
  · intro α β hα
    -- Round both coordinates of β / α in the square lattice.
    obtain ⟨κ, ρ, h, hρ⟩ := QuadraticNorm.divideSmall (by decide : 0 < 1)
      (by decide) α β hα
    exact ⟨κ, ρ, h, by simpa [QuadraticNorm.N] using hρ⟩
  · -- The shortest nonzero member generates, and zero generates the zero ideal.
    exact (Arche.Lessons.Rings.Euclid.generator GaussianInt).2
      ⟨QuadraticNorm.delta 1, QuadraticNorm.holds (by decide : 0 < 1) (by decide)⟩
  · intro p hp h
    -- The half-factorial gives a root of -1. Use the two conjugate factors,
    -- then take the norm of a nonunit proper factor of p.
    have hs := Gauss.rootSplit hp (Gauss.half hp h)
    exact ⟨hs, by_contra fun hn => hs ((Gauss.split hp).mpr hn)⟩

end Arche.Lessons.Astra.TreatisesNew.Gaussian

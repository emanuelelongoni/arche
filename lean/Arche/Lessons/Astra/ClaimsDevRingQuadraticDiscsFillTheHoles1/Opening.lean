import Arche.Lessons.Astra.ClaimsDevRingQuadraticDiscsFillTheHoles1.Algebra
import Arche.Lessons.Astra.ClaimsDevRingQuadraticDiscsFillTheHoles1.Cover
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevRingQuadraticDiscsFillTheHoles1.Opening
theorem certificate : Algebra.Claim ∧
    ∀ z : ℂ, (∃ a b : ℤ, dist z (a + b * (Real.sqrt 3 : ℂ) * Complex.I) < 1) ↔
      ¬ ∃ a b : ℤ, z = a + 1/2 + (b + 1/2) * (Real.sqrt 3 : ℂ) * Complex.I :=
  ⟨Algebra.algebra, Cover.cover⟩
end Arche.Lessons.Astra.ClaimsDevRingQuadraticDiscsFillTheHoles1.Opening

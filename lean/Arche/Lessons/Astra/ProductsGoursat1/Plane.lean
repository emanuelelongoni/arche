import Arche.Lessons.Products.Goursat

namespace Arche.Lessons.Astra.ProductsGoursat1.Plane

open Arche.Lessons.Products.Goursat

def Claim (p : ℕ) : Prop :=
  Nat.card {H : Subgroup (GoursatPrimeC p × GoursatPrimeC p) // Nat.card H = p} = p + 1 ∧
  Nat.card (Subgroup (GoursatPrimeC p × GoursatPrimeC p)) = p + 3

/-- Count each nonidentity element with its unique subgroup of order p. -/
theorem by_generators (p : ℕ) [Fact p.Prime] : Claim p :=
  ⟨primePlaneOrderPByGenerators p, primePlaneAllSubgroupsByGeneratorCounting p⟩

/-- The Goursat size formula separates the two axes and the automorphism graphs. -/
theorem by_graphs (p : ℕ) [Fact p.Prime] : Claim p :=
  ⟨primePlaneOrderPByAxesAndGraphs p, primePlaneAllSubgroupsByAxesAndGraphs p⟩

end Arche.Lessons.Astra.ProductsGoursat1.Plane

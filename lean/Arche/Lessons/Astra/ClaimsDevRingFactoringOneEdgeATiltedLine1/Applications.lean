import Arche.Lessons.Next.N1Factoring.OneEdge

open Filter Topology Set
namespace Arche.Lessons.Astra.ClaimsDevRingFactoringOneEdgeATiltedLine1.Applications

open Polynomial Arche.Lessons.Next.N1Factoring Arche.Lessons.Next.N1Factoring.Weights

theorem m1 :
    (X^4 + 4 : ℚ[X]) = (X^2 - 2*X + 2)*(X^2 + 2*X + 2) ∧
    ∀ n : ℕ, Odd n → Irreducible (X^n + 4 : ℚ[X]) :=
  ⟨by ring, OneEdge.example_four⟩

theorem m2 (p : ℕ) [Fact p.Prime] (f : ℤ[X]) (hn : 1 ≤ f.natDegree)
    (htop : ¬ (p : ℤ) ∣ f.coeff f.natDegree)
    (hlow : ∀ i < f.natDegree, (p : ℤ) ∣ f.coeff i)
    (h0 : ¬ (p : ℤ)^2 ∣ f.coeff 0) : Irreducible (f.map (Int.castRingHom ℚ)) :=
  OneEdge.eisenstein p f hn htop hlow h0

theorem m7 (K : Type*) [Field K] (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Irreducible (X^n - C (X^m) : K[X][X]) ↔ Nat.Coprime m n :=
  OneEdge.bivariate K m n hm hn

end Arche.Lessons.Astra.ClaimsDevRingFactoringOneEdgeATiltedLine1.Applications

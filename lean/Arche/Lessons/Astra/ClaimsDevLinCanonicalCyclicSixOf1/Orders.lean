import Arche.Lessons.Astra.ClaimsDevLinCanonicalCyclicSixOf1.Orbit
import Arche.Lessons.Astra.ClaimsDevLinCanonicalCyclicSixOf1.Seven

namespace Arche.Lessons.Astra.ClaimsDevLinCanonicalCyclicSixOf1.Orders
open Matrix Seven
open Arche.Lessons.Next.LinCanonical.FieldOfTwo

theorem certificate :
    (∀ A : G, (A.val ∈ cls [s,s,s] → orderOf A = 1) ∧
      (A.val ∈ cls [s,s^2] → orderOf A = 2) ∧
      (A.val ∈ cls [f₄] → orderOf A = 4) ∧
      (A.val ∈ cls [f₃] → orderOf A = 3) ∧
      (A.val ∈ cls [f₁] → orderOf A = 7) ∧
      (A.val ∈ cls [f₂] → orderOf A = 7)) ∧
    (Nat.card {A : G // orderOf A = 7} = 48 ∧
      Nat.card {H : Subgroup G // Nat.card H = 7} = 8) ∧
    (∀ A : G, orderOf A = 7 → Fintype.card Orbit.Nonzero = 7 ∧
      (Orbit.act A).IsCycle ∧ (Orbit.act A).supportFinset = Finset.univ ∧
      ∀ v : Orbit.Nonzero, (Orbit.act A v).val = A.val *ᵥ v.val) :=
  ⟨orders, counts, Orbit.single_cycle⟩

end Arche.Lessons.Astra.ClaimsDevLinCanonicalCyclicSixOf1.Orders

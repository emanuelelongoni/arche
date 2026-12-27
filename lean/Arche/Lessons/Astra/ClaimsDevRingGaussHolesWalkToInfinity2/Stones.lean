import Arche.Lessons.Rings.GaussianAxes

namespace Arche.Lessons.Astra.ClaimsDevRingGaussHolesWalkToInfinity2.Stones
open Arche.Gauss

theorem which_are_gaussian_primes :
    (Prime (5+2*i) ∧ Prime (7:G) ∧ ¬ Prime (13:G) ∧ ¬ Prime (7+4*i) ∧
      Prime (11*i) ∧ Prime (8+3*i)) ∧
    (N (5+2*i) = 29 ∧ Nat.Prime 29 ∧ N (8+3*i) = 73 ∧ Nat.Prime 73 ∧
      N (7+4*i) = 65 ∧ ¬ Nat.Prime 65) ∧
    (Nat.Prime 7 ∧ 7%4 = 3 ∧ Nat.Prime 11 ∧ 11%4 = 3 ∧ IsUnit i ∧
      Nat.Prime 13 ∧ 13%4 = 1 ∧ (13:G) = (3+2*i)*(3-2*i)) := by
  have a : Nat.Prime 29 := by decide
  have b : Nat.Prime 73 := by decide
  have c : ¬ Nat.Prime 65 := by decide
  have p : Nat.Prime 7 ∧ 7%4 = 3 := by decide
  have q : Nat.Prime 11 ∧ 11%4 = 3 := by decide
  have u : IsUnit i := unit.mp rfl
  refine ⟨⟨normPrime a,?_,?_,?_,?_,normPrime b⟩,⟨rfl,a,rfl,b,rfl,c⟩,
    p.1,p.2,q.1,q.2,u,by decide,rfl,rfl⟩
  · simpa using (castPrime 7).mpr p
  · have e := mt (castPrime 13).mp (by decide)
    simpa using e
  · rw [offAxis (by unfold Axis; decide)]
    exact c
  · rw [mul_comm,unitPrime _ _ u]
    simpa using (castPrime 11).mpr q

end Arche.Lessons.Astra.ClaimsDevRingGaussHolesWalkToInfinity2.Stones

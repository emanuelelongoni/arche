import Arche.Lessons.Rings.GaussianAxes

namespace Arche.Lessons.Astra.ClaimsDevRingGaussHolesWalkToInfinity1.Lake
open Arche.Gauss

def congruences (w : G) : Prop := 1+i ∣ w ∧ 2+i ∣ w+1 ∧ 3 ∣ w+i

lemma composite (x y : G) (h : N x ≠ 1) (k : N y ≠ 1) : ¬ Prime (x*y) :=
  fun p => (p.irreducible.isUnit_or_isUnit rfl).elim (fun u => h (unit.mpr u))
    (fun u => k (unit.mpr u))

theorem second :
    let w := -3-i
    let v := 8*i
    congruences w ∧ ¬ Prime w ∧ Prime (w+1) ∧ Prime (w+i) ∧
    congruences v ∧ ¬ Prime v ∧ ¬ Prime (v+1) ∧ ¬ Prime (v+i) := by
  refine ⟨⟨⟨⟨-2,1⟩,rfl⟩,⟨-1,rfl⟩,⟨-1,rfl⟩⟩,?_,?_,?_,
    ⟨⟨⟨4,4⟩,rfl⟩,⟨⟨2,3⟩,rfl⟩,⟨⟨0,3⟩,rfl⟩⟩,?_,?_,?_⟩
  · exact composite (1+i) ⟨-2,1⟩ (by decide) (by decide)
  · exact normPrime (by decide : Nat.Prime 5)
  · have h : Prime (3:G) := (castPrime 3).mpr (by decide)
    exact (unitPrime (-1) 3 (by simp)).mpr h
  · exact composite (1+i) ⟨4,4⟩ (by decide) (by decide)
  · exact composite (2+i) ⟨2,3⟩ (by decide) (by decide)
  · exact composite 3 ⟨0,3⟩ (by decide) (by decide)

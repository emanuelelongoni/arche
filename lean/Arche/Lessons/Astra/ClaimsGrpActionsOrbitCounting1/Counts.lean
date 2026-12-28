import Mathlib

namespace Arche.Lessons.Astra.ClaimsGrpActionsOrbitCounting1.Counts
noncomputable section
open MulAction Finset
variable (G X : Type*) [Group G] [Fintype G] [Fintype X] [MulAction G X]

theorem twoOrbits (size : 3 ≤ Fintype.card X)
    (h : Nat.card (Quotient (orbitRel G X)) = 2) :
    ∃ g : G, Nat.card (fixedBy X g) < 2 := by
  classical
  by_contra! bad
  have avg := sum_card_fixedBy_eq_card_orbits_mul_card_group G X
  simp only [Nat.card_eq_fintype_card] at h bad ⊢
  have strict : (∑ _g : G, 2) < ∑ g : G, Fintype.card (fixedBy X g) := by
    apply sum_lt_sum (fun g _ => bad g)
    refine ⟨1,mem_univ _,?_⟩
    simpa [fixedBy] using (show 2 < Fintype.card X from size)
  rw [avg,h] at strict
  simp [mul_comm] at strict


theorem pairs (size : Fintype.card G = 12) (points : Fintype.card X = 7)
    (x y : X) (hx : Nat.card (orbit G x) = 3) (hy : Nat.card (orbit G y) = 4) :
    Nat.card {p : G × X // p.1 • p.2 = p.2} = 24 ∧ Nat.card (stabilizer G x) = 4 := by
  classical
  let A := (orbit G x).toFinset
  let B := (orbit G y).toFinset
  have ha : A.card = 3 := by simpa [A,Nat.card_eq_fintype_card] using hx
  have hb : B.card = 4 := by simpa [B,Nat.card_eq_fintype_card] using hy
  have dis : Disjoint A B := by
    apply disjoint_left.mpr
    intro z za zb
    have e := (orbit_eq_iff.mpr (Set.mem_toFinset.mp za)).symm.trans
      (orbit_eq_iff.mpr (Set.mem_toFinset.mp zb))
    rw [e] at hx
    omega
  have full : A ∪ B = univ := (card_eq_iff_eq_univ _).mp (by rw [card_union_of_disjoint dis,ha,hb,points])
  have os (z : X) : Nat.card (orbit G z) * Nat.card (stabilizer G z) = 12 := by
    simpa [Nat.card_eq_fintype_card,size] using card_orbit_mul_card_stabilizer_eq_card_group G z
  have sa (z : X) (hz : z ∈ A) : Fintype.card (stabilizer G z) = 4 := by
    have h := os z
    rw [orbit_eq_iff.mpr (Set.mem_toFinset.mp hz),hx,Nat.card_eq_fintype_card] at h
    omega
  have sb (z : X) (hz : z ∈ B) : Fintype.card (stabilizer G z) = 3 := by
    have h := os z
    rw [orbit_eq_iff.mpr (Set.mem_toFinset.mp hz),hy,Nat.card_eq_fintype_card] at h
    omega
  constructor
  · let e : {p : G × X // p.1 • p.2 = p.2} ≃ Σ z : X, stabilizer G z :=
      ((Equiv.prodComm G X).subtypeEquiv (q := fun p => p.2 • p.1 = p.1) (fun _ => Iff.rfl)).trans
        (Equiv.subtypeProdEquivSigmaSubtype fun z g => g ∈ stabilizer G z)
    rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_sigma,← full,sum_union dis,
      sum_congr rfl sa,sum_congr rfl sb]
    simp [ha,hb]
  · have := os x
    rw [hx] at this
    omega
end
end Arche.Lessons.Astra.ClaimsGrpActionsOrbitCounting1.Counts

import Arche.Lessons.Astra.ExtensionsAllSylowCyclic1.Solvable

namespace Arche.Lessons.Astra.ExtensionsAllSylowCyclic1.Derived

open Subgroup

/-- In the internal product choose one generator in each primary component.
A power which kills their product must kill each projected generator. -/
lemma abelian (A : Type*) [CommGroup A] [Finite A] [IsZGroup A] : IsCyclic A := by
  classical
  let e := Sylow.directProductOfNormal (G := A) (fun _ => inferInstance)
  have gen (p : (Nat.card A).primeFactors) (P : Sylow p A) :
      ∃ x : P, orderOf x = Nat.card P :=
    isCyclic_iff_exists_orderOf_eq_natCard.mp
      (IsZGroup.isZGroup p (Nat.prime_of_mem_primeFactors p.property) P)
  choose x hx using gen
  apply isCyclic_of_orderOf_eq_card (e x)
  apply dvd_antisymm (orderOf_dvd_natCard _)
  rw [← Nat.factorization_prime_le_iff_dvd Nat.card_pos.ne' (orderOf_pos (e x)).ne']
  intro p hp
  rw [← hp.pow_dvd_iff_le_factorization (orderOf_pos (e x)).ne']
  by_cases pd : p ∣ Nat.card A
  · let i : (Nat.card A).primeFactors :=
      ⟨p,Nat.mem_primeFactors.mpr ⟨hp,pd,Nat.card_pos.ne'⟩⟩
    have : Fact p.Prime := ⟨hp⟩
    let P : Sylow p A := default
    rw [← P.card_eq_multiplicity, ← hx i P]
    apply orderOf_dvd_of_pow_eq_one
    have pow : x ^ orderOf (e x) = 1 :=
      e.injective (by rw [map_pow,pow_orderOf_eq_one,map_one])
    exact congrFun (congrFun pow i) P
  · simp [Nat.factorization_eq_zero_of_not_dvd pd]

lemma quotient (G : Type*) [Group G] [Finite G] [IsZGroup G] :
    IsCyclic (G ⧸ commutator G) := by
  have : IsZGroup (Group.Abelianization G) := Solvable.quotient G (commutator G)
  exact abelian (Group.Abelianization G)

lemma central (G : Type*) [Group G] [Finite G]
    (h : IsCyclic (commutator (commutator G))) :
    commutator (commutator G) ≤ center (commutator G) := by
  let D := commutator G
  have cyc : IsCyclic (⁅D,D⁆ : Subgroup G) := by
    have e := Subgroup.equivMapOfInjective (commutator D) _ D.subtype_injective
    rw [Subgroup.map_subtype_commutator] at e
    exact isCyclic_of_surjective e e.surjective
  let C := (⁅D,D⁆ : Subgroup G)
  let _ := (cyc.mulAutMulEquiv _).toMonoidHom.commGroupOfInjective
    (cyc.mulAutMulEquiv _).injective
  have ck := Group.Abelianization.commutator_le_ker
    (MulAut.conjNormal : G →* MulAut C)
  intro x hx
  apply mem_center_iff.mpr
  intro y
  have xc : x.val ∈ C := by
    have t := Subgroup.mem_map_of_mem D.subtype hx
    rw [Subgroup.map_subtype_commutator] at t
    exact t
  have hy := MonoidHom.mem_ker.mp (ck y.property)
  have e := congrArg (fun σ : MulAut C => (σ ⟨x.val,xc⟩).val) hy
  change y.val * x.val * y.val⁻¹ = x.val at e
  exact Subtype.ext (mul_inv_eq_iff_eq_mul.mp e)

lemma derived (G : Type*) [Group G] [Finite G] [IsZGroup G] :
    IsCyclic (commutator G) := by
  cases subsingleton_or_nontrivial G with
  | inl h => exact isCyclic_of_subsingleton
  | inr h =>
    have solv := Solvable.by_order G
    have lt : Nat.card (commutator G) < Nat.card G := by
      simpa using Subgroup.card_lt_of_lt (Group.IsSolvable.commutator_lt_top_of_nontrivial G)
    have z := Solvable.subgroup G (commutator G)
    have ih := @derived (commutator G) _ _ z
    have cent := central G ih
    rw [← Group.Abelianization.ker_of (commutator G)] at cent
    have : IsCyclic (Group.Abelianization (commutator G)) := quotient (commutator G)
    let _ := commGroupOfCyclicCenterQuotient Group.Abelianization.of cent
    exact abelian (commutator G)
termination_by Nat.card G

theorem certificate (G : Type*) [Group G] [Finite G] [IsZGroup G] :
    IsCyclic (G ⧸ commutator G) ∧ IsCyclic (commutator G) :=
  ⟨quotient G, derived G⟩

end Arche.Lessons.Astra.ExtensionsAllSylowCyclic1.Derived

import Arche.Lessons.Products.SemidirectIsomorphismCriterion

namespace Arche.Lessons.Astra.ProductsSemidirectIsomorphismCriterion1.Cyclic

open Subgroup
open Arche.Lessons.Products.SemidirectIsomorphismCriterion
open Arche.Lessons.Homomorphisms.AutOfCyclic

variable {N H : Type*} [Group N] [Group H] (φ ψ : H →* MulAut N)

lemma conjugate (h : equivalentActions φ ψ) :
    ∃ α : MulAut N, φ.range.map (MulAut.conj α).toMonoidHom = ψ.range := by
  obtain ⟨α,β,h⟩ := h
  have eq : (MulAut.conj α).toMonoidHom.comp φ = ψ.comp β.toMonoidHom := by
    refine MonoidHom.ext fun k => MulEquiv.ext fun n => ?_
    change α (φ k (α.symm n)) = ψ (β k) n
    rw [h,α.apply_symm_apply]
  refine ⟨α,?_⟩
  rw [MonoidHom.map_range,eq,← MonoidHom.map_range,
    MonoidHom.range_eq_top.mpr β.surjective,Subgroup.map_top]

/-- Retain the specified conjugator and the lifted unit exponent in
the resulting isomorphism, including its values on all normal forms. -/
theorem finite_change [Finite H] (x : H) (gen : zpowers x = ⊤)
    (α : MulAut N) (images : φ.range.map (MulAut.conj α).toMonoidHom = ψ.range) :
    equivalentActions φ ψ ∧
    ∃ k : ℤ, k.gcd (Nat.card H) = 1 ∧ ψ x ^ k = α * φ x * α⁻¹ ∧
      ∃ e : (N ⋊[φ] H) ≃* (N ⋊[ψ] H), ∀ (n : N) (j : ℤ),
        e ⟨n,x^j⟩ = ⟨α n,x^(k*j)⟩ := by
  let : IsCyclic H := ⟨⟨x,(eq_top_iff' _).mp gen⟩⟩
  let : CommGroup H := IsCyclic.commGroup
  have same : zpowers (MulAut.conj α (φ x)) = zpowers (ψ x) := by
    rw [criterionCyclicActionRange φ x gen,criterionCyclicActionRange ψ x gen,
      MonoidHom.map_zpowers] at images
    exact images
  obtain ⟨r,hr⟩ := mem_zpowers_iff.mp
    (show MulAut.conj α (φ x) ∈ zpowers (ψ x) by rw [← same]; exact mem_zpowers _)
  have cop : r.gcd (orderOf (ψ x)) = 1 := by
    apply mem_zpowers_zpow_iff.mp
    rw [hr,same]
    exact mem_zpowers _
  have hx := orderOf_pos x
  obtain ⟨k,hk,hunit⟩ := criterionLiftUnitByAddingPrimeProduct _ _ hx.ne' r cop
  have key : ψ x ^ k = MulAut.conj α (φ x) :=
    (zpow_eq_zpow_iff_modEq.mpr hk.symm).trans hr
  let β := MulEquiv.ofBijective (cyclicPowerHom H k)
    ((powerHomBijectiveIffByBezout x gen k hx).mpr hunit)
  have comp (y : H) : ψ (β y) = MulAut.conj α (φ y) := by
    obtain ⟨j,rfl⟩ := mem_zpowers_iff.mp ((eq_top_iff' _).mp gen y)
    rw [map_zpow,map_zpow,map_zpow,map_zpow]
    change ψ (x^k) ^ j = _
    rw [map_zpow,key]
  have ok (y : H) (n : N) : α (φ y n) = ψ (β y) (α n) := by
    rw [comp]
    change _ = α (φ y (α.symm (α n)))
    rw [α.symm_apply_apply]
  refine ⟨⟨α,β,ok⟩,k,?_,key,criterionIsoByFormula φ ψ α β ok,fun n j => ?_⟩
  · rw [← orderOf_eq_card_of_zpowers_eq_top gen]
    exact hunit
  · refine SemidirectProduct.ext rfl ?_
    change β (x^j) = x^(k*j)
    rw [map_zpow,zpow_mul]
    rfl

theorem infinite_change [Infinite H] (x : H) (gen : zpowers x = ⊤) :
    equivalentActions φ ψ ↔ ∃ α : MulAut N,
      ψ x = MulAut.conj α (φ x) ∨ ψ x = MulAut.conj α ((φ x)⁻¹) := by
  let : IsCyclic H := ⟨⟨x,(eq_top_iff' _).mp gen⟩⟩
  let : CommGroup H := IsCyclic.commGroup
  exact criterionInfiniteCyclicEquivalenceIff φ ψ x gen
    ((orderOf_eq_card_of_zpowers_eq_top gen).trans Nat.card_eq_zero_of_infinite)

theorem certificate :
    (equivalentActions φ ψ →
      ∃ α : MulAut N, φ.range.map (MulAut.conj α).toMonoidHom = ψ.range) ∧
    (∀ x : H, zpowers x = ⊤ → Finite H → ∀ α : MulAut N,
      φ.range.map (MulAut.conj α).toMonoidHom = ψ.range →
      equivalentActions φ ψ ∧
      ∃ k : ℤ, k.gcd (Nat.card H) = 1 ∧ ψ x ^ k = α * φ x * α⁻¹ ∧
        ∃ e : (N ⋊[φ] H) ≃* (N ⋊[ψ] H), ∀ (n : N) (j : ℤ),
          e ⟨n,x^j⟩ = ⟨α n,x^(k*j)⟩) ∧
    (∀ x : H, zpowers x = ⊤ → Infinite H →
      (equivalentActions φ ψ ↔ ∃ α : MulAut N,
        ψ x = MulAut.conj α (φ x) ∨ ψ x = MulAut.conj α ((φ x)⁻¹))) :=
  ⟨conjugate φ ψ,fun x gen _ => finite_change φ ψ x gen,
    fun x gen _ => infinite_change φ ψ x gen⟩

end Arche.Lessons.Astra.ProductsSemidirectIsomorphismCriterion1.Cyclic

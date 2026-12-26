import Mathlib

namespace Arche.Lessons.Astra.ExtensionsBurnsideNormalComplement1.Sign

open Subgroup Equiv.Perm

universe u

variable {G : Type u} [Group G]

/-- Every cycle of left multiplication has length equal to the order:
a return anywhere forces the corresponding power to be the identity. -/
lemma cycles [Fintype G] [DecidableEq G] (x : G) :
    let σ := MulAction.toPermHom G G x
    σ.cycleType = Multiset.replicate σ.cycleType.card (orderOf x) := by
  let L := MulAction.toPermHom G G
  have inj : Function.Injective L := by
    intro g h e
    simpa [L] using DFunLike.congr_fun e (1 : G)
  refine Multiset.eq_replicate.mpr ⟨rfl,?_⟩
  intro n hn
  refine Nat.dvd_antisymm ((dvd_of_mem_cycleType hn).trans
    (orderOf_injective L inj x).dvd) ?_
  obtain ⟨c,d,h,dis,cyc,rfl⟩ := mem_cycleType_iff.mp hn
  obtain ⟨z,hz⟩ : ∃ z, c z ≠ z := by
    by_contra! hfix
    exact cyc.ne_one (Equiv.Perm.ext hfix)
  have ret : (L x ^ orderOf c) z = z := by
    rw [show L x = c*d from h,dis.commute.mul_pow,pow_orderOf_eq_one,one_mul]
    exact pow_apply_eq_self_of_apply_eq_self ((dis z).resolve_left hz) _
  rw [← map_pow] at ret
  rw [← cyc.orderOf]
  apply orderOf_dvd_of_pow_eq_one
  exact mul_right_cancel (show x ^ orderOf c * z = 1 * z from ret.trans (one_mul z).symm)

lemma negative [Fintype G] [DecidableEq G] (x : G) (he : Even (orderOf x))
    (ho : Odd (Nat.card G / orderOf x)) : sign (MulAction.toPermHom G G x) = -1 := by
  let σ := MulAction.toPermHom G G x
  have emp : IsEmpty (Function.fixedPoints σ) := by
    refine ⟨fun z => ?_⟩
    have e : x = 1 := mul_right_cancel (show x*z.val = 1*z.val from
      (show x*z.val = z.val from z.property).trans (one_mul _).symm)
    simp [e] at he
  rw [sign_of_cycleType_eq_replicate (orderOf_pos x) (cycles x),
    ite_eq_right (Nat.not_odd_iff_even.mpr he),Fintype.card_eq_zero_iff.mpr emp,Nat.sub_zero,
    ← Nat.card_eq_fintype_card,ho.neg_one_pow]

lemma halve [Finite G] (x : G) (he : Even (orderOf x))
    (ho : Odd (Nat.card G / orderOf x)) :
    ∃ H : Subgroup G, H.Normal ∧ H.index = 2 := by
  classical
  let := Fintype.ofFinite G
  let ε : G →* ℤˣ := sign.comp (MulAction.toPermHom G G)
  have onto : Function.Surjective ε := by
    intro v
    rcases Int.units_eq_one_or v with rfl|rfl
    · exact ⟨1,map_one ε⟩
    · exact ⟨x,negative x he ho⟩
  refine ⟨ε.ker,inferInstance,?_⟩
  rw [Subgroup.index,Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective ε onto).toEquiv,
    Nat.card_eq_fintype_card,Fintype.card_units_int]

#check Nat.not_odd_iff_even
#check orderOf_eq_one_iff
#check SemiconjBy.orderOf_eq
#check orderOf_submonoid
#check orderOf_subgroup
#check Nat.Coprime.coprime_dvd_left
#check Nat.Coprime.coprime_dvd_right
#check Nat.eq_one_of_dvd_coprimes
#check Subgroup.mem_normalizer_iff
#check Subgroup.mem_centralizer_iff
#check IsCyclic.commGroup
#check Subgroup.IsComplement'.QuotientMulEquiv
#check Subgroup.isComplement'_of_coprime
#check Subgroup.IsComplement'.disjoint
#check QuotientGroup.eq_one_iff
#check orderOf_map_dvd
#check Nat.mul_right_cancel
end Arche.Lessons.Astra.ExtensionsBurnsideNormalComplement1.Sign

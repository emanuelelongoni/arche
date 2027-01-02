import Mathlib
import Arche.Lessons.Catalogue.Sylow.SharedS03

namespace Arche.Lessons.Astra.ClassificationOrders4pAndPSquaredQ2.Sylows

open Arche.Lessons.Catalogue.Sylow.SharedS03
open Subgroup

variable {p : ℕ} [hp' : Fact p.Prime] {G : Type*} [Group G] [Finite G]

/-- Encode conjugation by its exponent on a generator. -/
lemma twist (a : G) (ha : orderOf a = p) (hN : (zpowers a).Normal) :
    ∃ χ : G →* (ZMod p)ˣ, (∀ g, g*a*g⁻¹ = a ^ (χ g).val.val) ∧
      ∀ g, χ g = 1 ↔ Commute g a := by
  have ex (g : G) : ∃ t : ℕ, (MulAut.conj g) a = a^t := by
    obtain ⟨k,e⟩ := mem_powers_iff_mem_zpowers.mpr (hN.conj_mem a (mem_zpowers _) g)
    exact ⟨k,e.symm⟩
  choose t ht using ex
  have test (g : G) (n : ℕ) : (t g : ZMod p) = n ↔ (MulAut.conj g) a = a^n := by
    rw [ZMod.natCast_eq_natCast_iff,ht,pow_eq_pow_iff_modEq,ha]
  let r : G →* ZMod p :=
    { toFun := fun g => t g
      map_one' := by simpa using (test 1 1).mpr (by simp)
      map_mul' := by
        intro g h
        rw [← Nat.cast_mul,test,map_mul,MulAut.mul_apply,ht,map_pow,ht,pow_mul] }
  refine ⟨r.toHomUnits,fun g => ?_,fun g => ?_⟩
  · exact (test g (r g).val).mp (ZMod.natCast_zmod_val _).symm
  · have h := test g 1
    rw [Nat.cast_one,pow_one,MulAut.conj_apply,mul_inv_eq_iff_eq_mul] at h
    exact ⟨fun eq => h.mp (congrArg Units.val eq),fun e => Units.ext (h.mpr e)⟩

theorem setup (hp : 5 ≤ p) (hc : Nat.card G = 4*p) :
    (∃! N : Subgroup G, Nat.card N = p) ∧
    (∀ N : Subgroup G, Nat.card N = p → N.Normal) ∧
    ∃ (a : G) (Q : Subgroup G) (χ : G →* (ZMod p)ˣ),
      orderOf a = p ∧ Nat.card Q = 4 ∧
      (∀ g : G, g*a*g⁻¹ = a ^ (χ g).val.val) ∧
      (∀ g : G, χ g = 1 ↔ Commute g a) ∧
      (∀ g : G, ∃ (i : ℕ) (q : Q), g = a^i * q.val) := by
  have nd : ¬p ∣ 4 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have co := hp'.out.coprime_iff_not_dvd.mpr nd
  let P : Sylow p G := Classical.arbitrary _
  obtain ⟨cp,_,dvd,con⟩ := sylow_data (show Nat.card G = p^1 * 4 by rw [hc,pow_one,mul_comm]) nd P
  rw [pow_one] at cp
  have num := eq_one_of_lt hp'.out con (lt_of_le_of_lt (Nat.le_of_dvd (by decide) dvd) (by omega))
  have np := normal_of_count num P
  have : Unique (Sylow p G) := Sylow.unique_of_normal P np
  have uniq (N : Subgroup G) (hN : Nat.card N = p) : N = P.toSubgroup := by
    have i : N.index = 4 := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < Nat.card N from Nat.card_pos)
      rw [N.card_mul_index,hN,hc,mul_comm]
    have isp : IsPGroup p N := IsPGroup.iff_card.mpr ⟨1,by rw [pow_one,hN]⟩
    let R := isp.toSylow (by rw [i]; exact nd)
    exact congrArg Sylow.toSubgroup (Subsingleton.elim R P)
  have normal (N : Subgroup G) (hN : Nat.card N = p) : N.Normal := uniq N hN ▸ np
  refine ⟨⟨P.toSubgroup,cp,uniq⟩,normal,?_⟩
  obtain ⟨a,ha⟩ := exists_prime_orderOf_dvd_card' (G := G) p (by rw [hc]; exact dvd_mul_left _ _)
  have ca : Nat.card (zpowers a) = p := (Nat.card_zpowers _).trans ha
  have na := normal _ ca
  obtain ⟨χ,law,ker⟩ := twist a ha na
  let Q : Sylow 2 G := Classical.arbitrary _
  have nod : ¬2 ∣ p := fun h => absurd ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp'.out).mp h) (by omega)
  have cq : Nat.card (Q : Subgroup G) = 4 :=
    (sylow_data (show Nat.card G = 2^2*p by rw [hc]; norm_num) nod Q).1
  have pair := Subgroup.isComplement'_of_coprime (H := zpowers a) (K := Q.toSubgroup) (by rw [ca,cq,hc,mul_comm]) (by rw [ca,cq]; exact co)
  refine ⟨a,Q.toSubgroup,χ,ha,cq,law,ker,fun g => ?_⟩
  obtain ⟨⟨x,q⟩,e⟩ := pair.2 g
  obtain ⟨i,hi⟩ := mem_powers_iff_mem_zpowers.mpr x.property
  change a ^ i = x.val at hi
  exact ⟨i,q,by rw [hi]; exact e.symm⟩

end Arche.Lessons.Astra.ClassificationOrders4pAndPSquaredQ2.Sylows

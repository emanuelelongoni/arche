import Arche.Lessons.Astra.ClassificationOrders4pAndPSquaredQ1.Faithful
import Arche.Lessons.Astra.ClassificationOrderCompleteness1.Dihedral

namespace Arche.Lessons.Astra.ClassificationOrders4pAndPSquaredQ2.IndexTwo

open Arche.Lessons.Astra.ClassificationOrders4pAndPSquaredQ1
open Arche.Lessons.Astra.ClassificationOrderCompleteness1
open Subgroup

theorem two {p : ℕ} [pp : Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hp : 5 ≤ p) (hc : Nat.card G = 4*p) (a : G) (ha : orderOf a = p)
    (χ : G →* (ZMod p)ˣ) (tw : ∀ g : G, g*a*g⁻¹ = a ^ (χ g).val.val)
    (ker : ∀ g : G, χ g = 1 ↔ Commute g a) (h : Nat.card χ.range = 2) :
    Nonempty (G ≃* DihedralGroup (2*p)) ∨ Nonempty (G ≃* QuaternionGroup p) := by
  classical
  have odd : p ≠ 2 := by omega
  have size : Nat.card χ.ker = 2*p := by
    have card := Subgroup.card_ker_mul_card_range χ
    rw [hc,h] at card
    omega
  obtain ⟨w,hw⟩ := exists_prime_orderOf_dvd_card' (G := χ.ker) 2 (by rw [size]; simp)
  let z := w.val
  have hz : orderOf z = 2 := (Subgroup.orderOf_mk _ _).symm.trans hw
  obtain ⟨z2,nz⟩ := orderOf_eq_prime_iff.mp hz
  have za : Commute z a := (ker z).mp w.property
  let c := a*z
  have oc : orderOf c = 2*p := by
    rw [show c = a*z from rfl,za.symm.orderOf_mul_eq_mul_orderOf_of_coprime,ha,hz,Nat.mul_comm]
    rw [ha,hz]
    exact (Nat.coprime_primes pp.out Nat.prime_two).mpr odd
  have gen : zpowers c = χ.ker := by
    apply eq_of_le_of_card_ge
    · exact zpowers_le.mpr (χ.ker.mul_mem ((ker a).mpr (Commute.refl _)) w.property)
    · rw [Nat.card_zpowers,oc,size]
  -- In this cyclic kernel the only nonidentity square root of one is c^p.
  have unique (x : G) (hx : x ∈ χ.ker) (sx : x^2 = 1) (nx : x ≠ 1) : x = c^p := by
    rw [← gen,mem_zpowers_iff_mem_range_orderOf,Finset.mem_image] at hx
    obtain ⟨k,hk,rfl⟩ := hx
    rw [Finset.mem_range,oc] at hk
    rw [← pow_mul,Nat.mul_comm] at sx
    have dvd := orderOf_dvd_of_pow_eq_one sx
    rw [oc] at dvd
    obtain ⟨l,hl⟩ := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) dvd
    have one : l = 1 := by
      have nz' : l ≠ 0 := by intro e; simp [hl,e] at nx
      have lt : l < 2 := by
        apply Nat.lt_of_mul_lt_mul_left (a := p)
        rw [← hl,Nat.mul_comm p]
        exact hk
      omega
    rw [hl,one,mul_one]
  have zp : z = c^p := unique z w.property z2 nz
  have central (g : G) : g*z*g⁻¹ = z := by
    have eq : MulAut.conj g z = c^p := by
      refine unique _ ((inferInstance : χ.ker.Normal).conj_mem z w.property g) ?_ ?_
      · rw [← map_pow,z2,map_one]
      · exact (map_ne_one_iff _ (MulAut.conj g).injective).mpr nz
    exact eq.trans zp.symm
  obtain ⟨u,hu⟩ := exists_prime_orderOf_dvd_card' (G := χ.range) 2 (by rw [h])
  have ou : orderOf u.val = 2 := (Subgroup.orderOf_mk _ _).symm.trans hu
  obtain ⟨g,hg⟩ := u.property
  have hu : orderOf (χ g) = 2 := by rw [hg,ou]
  obtain ⟨sqg,ne⟩ := orderOf_eq_prime_iff.mp hu
  have neg : (χ g).val = -1 := by
    have h2 : (χ g).val^2 = 1 := by rw [← Units.val_pow_eq_pow_val,sqg]; rfl
    exact (sq_eq_one_iff.mp h2).resolve_left (fun e => ne (Units.ext e))
  have inv : g*a*g⁻¹ = a⁻¹ := by
    rw [tw,← mul_eq_one_iff_eq_inv,← pow_succ]
    apply orderOf_dvd_iff_pow_eq_one.mp
    rw [ha,← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_one,ZMod.natCast_zmod_val,neg,neg_add_cancel]
  have flip : MulAut.conj g c = c⁻¹ := by
    have az : MulAut.conj g z = z := central g
    have aa : MulAut.conj g a = a⁻¹ := inv
    have zi : z = z⁻¹ := mul_eq_one_iff_eq_inv.mp (by rw [← sq,z2])
    unfold c
    rw [map_mul,aa,az,mul_inv_rev,← zi,za.inv_right.eq]
  have gmem : g^2 ∈ χ.ker := by rw [MonoidHom.mem_ker,map_pow,sqg]
  have sq : (g^2)^2 = 1 := by
    have invAll (x : G) (hx : x ∈ χ.ker) : MulAut.conj g x = x⁻¹ := by
      rw [← gen] at hx
      obtain ⟨i,rfl⟩ := mem_zpowers_iff.mp hx
      rw [map_zpow,flip,inv_zpow]
    have fixed : MulAut.conj g (g^2) = g^2 := by
      rw [map_pow,MulAut.conj_apply,mul_inv_cancel_right]
    rw [_root_.sq]
    exact mul_eq_one_iff_eq_inv.mpr (fixed.symm.trans (invAll _ gmem))
  by_cases e : g^2 = 1
  · have og := orderOf_eq_prime e (show g ≠ 1 by intro eq; simp [eq] at ne)
    obtain ⟨f,_⟩ := (Dihedral.recognise (by omega : 3 ≤ 2*p) (by omega : Nat.card G = 2*(2*p))
      oc og flip).2
    exact .inl ⟨f⟩
  · have gz := (unique _ gmem sq e).trans zp.symm
    have og : orderOf g = 4 := by
      apply orderOf_eq_prime_pow (p := 2) (n := 1)
      · simpa [gz] using nz
      · rw [pow_succ,pow_one,pow_mul,sq]
    have dis : Disjoint (zpowers a) (zpowers g) := by
      apply disjoint_of_coprime_natCard
      rw [Nat.card_zpowers,Nat.card_zpowers,ha,og]
      exact ((Nat.coprime_primes pp.out Nat.prime_two).mpr odd).pow_right 2
    have d : Faithful.Pair p a g (-1) := ⟨hc,ha,og,by simpa using inv⟩
    exact .inr ((Faithful.exhibit odd d).2.1 (by simp))

end Arche.Lessons.Astra.ClassificationOrders4pAndPSquaredQ2.IndexTwo

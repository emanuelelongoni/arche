import Arche.Lessons.Astra.PgroupsCyclicMaximalSubgroup1.Odd
import Mathlib
import Arche.Lessons.GroupProofs.Homomorphisms.UnitsModuloPowersOfTwo

namespace Arche.Lessons.Astra.PgroupsCyclicMaximalSubgroup1.Binomial
open Arche.Lessons.GroupProofs.Homomorphisms.UnitsModuloPowersOfTwo

lemma expansion {p d : ℕ} (hp : p.Prime) (hd : 1 ≤ d) (big : d + 2 ≤ d*p) (j : ℕ) :
    ∃ t : ℕ, (1+p^d)^(p^j) = 1+p^(j+d)*(1+p*t) := by
  induction j with
  | zero => exact ⟨0,by simp⟩
  | succ j ih =>
    obtain ⟨t,ht⟩ := ih
    have aux : p*(p^(j+d))*p ∣ (p^(j+d))^p := by
      rw [← pow_succ',← pow_succ,← pow_mul,add_mul]
      exact pow_dvd_pow _ (by have := Nat.mul_le_mul_left j hp.one_lt.le; omega)
    obtain ⟨k,hk⟩ := ZMod.exists_one_add_mul_pow_prime_eq (R := ℕ)
      (u := p^(j+d)) (v := p) hp (dvd_pow_self p (by omega)) (by simpa using aux) (1+p*t)
    refine ⟨t+k,?_⟩
    rw [pow_succ p j,pow_mul,ht,hk,Nat.cast_id]
    ring

lemma oddKey {p : ℕ} (hp : p.Prime) (hne : p ≠ 2) (j : ℕ) :
    (1+p)^(p^j) ≡ 1+p^(j+1) [MOD p^(j+2)] := by
  obtain ⟨t,h⟩ := expansion (d := 1) hp le_rfl (by have := hp.two_le; omega) j
  rw [pow_one] at h
  rw [h,show 1+p^(j+1)*(1+p*t) = 1+p^(j+1)+p^(j+2)*t by ring,
    Nat.add_modulus_mul_modEq_iff]

lemma twoKey (j : ℕ) : 5^(2^j) ≡ 1+2^(j+2) [MOD 2^(j+3)] := by
  obtain ⟨t,h⟩ := expansion (d := 2) Nat.prime_two (by decide) (by decide) j
  rw [show 5^(2^j) = 1+2^(j+2)*(1+2*t) from h,
    show 1+2^(j+2)*(1+2*t) = 1+2^(j+2)+2^(j+3)*t by ring,
    Nat.add_modulus_mul_modEq_iff]

lemma five (m : ℕ) (hm : 3 ≤ m) : orderOf (5 : ZMod (2^m)) = 2^(m-2) := by
  obtain ⟨k,rfl⟩ : ∃ k, m = k+3 := ⟨m-3,by omega⟩
  change orderOf (5 : ZMod (2^(k+3))) = 2^(k+1)
  apply orderOf_eq_prime_pow
  · have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (twoKey k)
    push_cast at h
    rw [h,add_eq_left,show (2 : ZMod (2^(k+3)))^(k+2) = ((2^(k+2) : ℕ) : ZMod (2^(k+3))) by norm_cast,
      ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by positivity) (Nat.pow_lt_pow_right (by decide) (by omega))
  · have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr
      ((twoKey (k+1)).of_dvd (show 2^(k+3) ∣ 2^(k+1+3) from pow_dvd_pow _ (by omega)))
    have z : (2 : ZMod (2^(k+3)))^(k+3) = 0 := by exact_mod_cast ZMod.natCast_self (2^(k+3))
    push_cast at h
    rw [h,z,add_zero]

lemma size (p m : ℕ) (hp : p.Prime) (hm : 1 ≤ m) :
    Nat.card (ZMod (p^m))ˣ = p^(m-1)*(p-1) ∧
    ∀ a : ℕ, IsUnit (a : ZMod (p^m)) ↔ ¬ p ∣ a := by
  have : NeZero p := ⟨hp.ne_zero⟩
  exact ⟨by rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient,Nat.totient_prime_pow hp hm],
    fun _ => ZMod.isUnit_natCast_iff_not_dvd_pow hp hm⟩

lemma involutions (m : ℕ) (hm : 3 ≤ m) (x : ZMod (2^m)) :
    orderOf x = 2 ↔ x = -1 ∨ x = 2^(m-1)+1 ∨ x = 2^(m-1)-1 := by
  obtain ⟨_,_,roots,diff,_⟩ := units_mod_power_of_two.2 m hm
  have ne := (List.nodup_cons.mp diff).1
  constructor
  · intro h
    rcases (roots x).mp (by simpa only [h] using pow_orderOf_eq_one x) with rfl|e
    · simp at h
    · exact e
  · intro h
    apply orderOf_eq_prime ((roots x).mpr (.inr h))
    rintro rfl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ne
    exact ne h

theorem certificate :
    (type_of% size) ∧ (type_of% (@oddKey)) ∧ (type_of% twoKey) ∧
    (∀ p m : ℕ, ∀ [Fact p.Prime], p ≠ 2 → ∀ hm : 1 ≤ m, Odd.Result p hm) ∧
    (type_of% five) ∧ (type_of% units_mod_power_of_two) ∧ (type_of% involutions) :=
  ⟨size,@oddKey,twoKey,fun _ _ hp hn hm => Odd.certificate hm (oddKey hp.out hn),
    five,units_mod_power_of_two,involutions⟩

end Arche.Lessons.Astra.PgroupsCyclicMaximalSubgroup1.Binomial

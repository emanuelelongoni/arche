import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.ProductsCrt1.OrderPCount

/-- In `ℤ/m`, for a divisor `p` of `m`, the residues with `p x = 0` are the multiples of `m / p`. -/
theorem killed_eq_multiples (m p : ℕ) (hm : 1 ≤ m) (hp : p ∣ m) :
    {x : ZMod m | p • x = 0} = AddSubgroup.zmultiples ((m / p : ℕ) : ZMod m) := by
  obtain ⟨d, rfl⟩ := hp
  have p0 : 0 < p := Nat.pos_of_mul_pos_right hm
  rw [Nat.mul_div_cancel_left d p0]
  ext x
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
  change p • (k : ZMod (p * d)) = 0 ↔ (k : ZMod (p * d)) ∈ AddSubgroup.zmultiples _
  have e : p • (k : ZMod (p * d)) = (((p : ℤ) * k : ℤ) : ZMod (p * d)) := by simp
  rw [e, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_mul,
    mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr p0.ne'), AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c, by simp [mul_comm]⟩
  · rintro ⟨c, hc⟩
    have h : ((c * d : ℤ) : ZMod (p * d)) = (k : ZMod (p * d)) := by
      rw [← hc]; simp
    have h2 := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h
    rw [Nat.cast_mul] at h2
    have h3 := dvd_add ((dvd_mul_left (d : ℤ) p).trans h2) (dvd_mul_left (d : ℤ) c)
    rwa [sub_add_cancel] at h3

/-- So exactly `p` residues modulo `m` satisfy `p x = 0`. -/
theorem card_killed (m p : ℕ) (hm : 1 ≤ m) (hp : p ∣ m) :
    Nat.card {x : ZMod m | p • x = 0} = p := by
  rw [killed_eq_multiples m p hm hp]
  change Nat.card (AddSubgroup.zmultiples ((m / p : ℕ) : ZMod m)) = p
  rw [Nat.card_zmultiples, ZMod.addOrderOf_coe _ (Nat.one_le_iff_ne_zero.mp hm),
    Nat.gcd_eq_right (Nat.div_dvd_of_dvd hp), Nat.div_div_self hp (Nat.one_le_iff_ne_zero.mp hm)]

/-- The product has exactly `p ^ 2 - 1` elements of order `p`. -/
theorem card_order_p (m n p : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (hp : p.Prime) (pm : p ∣ m)
    (pn : p ∣ n) : Nat.card {x : ZMod m × ZMod n | addOrderOf x = p} = p ^ 2 - 1 := by
  have : NeZero m := ⟨Nat.one_le_iff_ne_zero.mp hm⟩
  have : NeZero n := ⟨Nat.one_le_iff_ne_zero.mp hn⟩
  have : Fact p.Prime := ⟨hp⟩
  have killed : {x : ZMod m × ZMod n | p • x = 0} =
      {x : ZMod m | p • x = 0} ×ˢ {y : ZMod n | p • y = 0} := by
    ext x
    exact Prod.ext_iff
  have order : {x : ZMod m × ZMod n | addOrderOf x = p} =
      {x : ZMod m × ZMod n | p • x = 0} \ {0} := by
    ext x
    exact addOrderOf_eq_prime_iff
  rw [order, Nat.card_coe_set_eq, Set.ncard_sdiff_singleton_of_mem (smul_zero p), killed,
    Set.ncard_prod, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, card_killed m p hm pm,
    card_killed n p hn pn, sq]

/-- Certifies `grp.products.crt.proof-count-elements-of-order-p`: if the positive integers `m` and `n`
have a common prime divisor `p`, then `ℤ/m × ℤ/n` is not cyclic. -/
theorem not_cyclic_by_count (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (h : ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p ∣ n) : ¬ IsAddCyclic (ZMod m × ZMod n) := by
  obtain ⟨p, hp, pm, pn⟩ := h
  intro cyc
  have : NeZero m := ⟨Nat.one_le_iff_ne_zero.mp hm⟩
  have : NeZero n := ⟨Nat.one_le_iff_ne_zero.mp hn⟩
  have count : Nat.card {x : ZMod m × ZMod n | addOrderOf x = p} = p - 1 := by
    rw [← Nat.totient_prime hp, Nat.card_eq_fintype_card, Fintype.card_subtype]
    apply IsAddCyclic.card_addOrderOf_eq_totient
    rw [Fintype.card_prod, ZMod.card]
    exact pm.trans (dvd_mul_right _ _)
  rw [card_order_p m n p hm hn hp pm pn] at count
  have h2 := hp.two_le
  have : p < p ^ 2 := by nlinarith
  omega

end Arche.Lessons.GroupProofs.ProductsCrt1.OrderPCount

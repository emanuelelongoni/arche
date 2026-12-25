import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic

/-!
# Commuting elements of coprime finite orders

Three proofs about `ab` when `ab = ba` and the orders `m = |a|`, `n = |b|` are finite and coprime. In
Mathlib an element of infinite order has `orderOf` equal to `0`, so finiteness is the hypothesis
that `m` and `n` are positive. The group itself may be infinite.
-/

namespace Arche.Lessons.GroupProofs.Foundations.CoprimeOrders

open Subgroup

variable {G : Type*} [Group G]

/-- The claim of `grp.foundations.commuting-coprime-product-order`. -/
def ProductOrder (G : Type*) [Group G] : Prop :=
  ∀ (a b : G) (m n : ℕ), a * b = b * a → 0 < m → 0 < n → orderOf a = m → orderOf b = n →
    Nat.gcd m n = 1 → orderOf (a * b) = m * n

/-- `(ab)^(mn) = e`, so the order of `ab` divides `mn`. -/
theorem order_dvd_product {a b : G} (h : a * b = b * a) :
    orderOf (a * b) ∣ orderOf a * orderOf b := by
  apply orderOf_dvd_of_pow_eq_one
  rw [(show Commute a b from h).mul_pow, pow_mul, pow_orderOf_eq_one, one_pow, one_mul,
    mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]

/-- An element that is a power of `a` and a power of `b` has order dividing both orders, so it is
the identity when these are coprime. -/
theorem powers_meet_trivially {a b : G} (hc : Nat.gcd (orderOf a) (orderOf b) = 1) :
    zpowers a ⊓ zpowers b = ⊥ := by
  rw [eq_bot_iff]
  rintro z ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  have hi : a ^ i = z := hi
  have hj : b ^ j = z := hj
  have ha : orderOf z ∣ orderOf a := hi ▸ orderOf_dvd_of_mem_zpowers (zpow_mem_zpowers a i)
  have hb : orderOf z ∣ orderOf b := hj ▸ orderOf_dvd_of_mem_zpowers (zpow_mem_zpowers b j)
  have one : orderOf z = 1 := Nat.dvd_one.1 (hc ▸ Nat.dvd_gcd ha hb)
  exact mem_bot.2 (orderOf_eq_one_iff.1 one)

/-- `grp.foundations.commuting-coprime-orders.proof-powers-meet-trivially`: the subgroups `⟨a⟩` and
`⟨b⟩` meet trivially; if `(ab)^k = e` then `a^k = b^(-k)` lies in both, so `m ∣ k` and `n ∣ k`. The
first component is the trivial intersection, which the prose proves on the way, the second the
product order. -/
theorem product_order_by_intersection :
    (∀ (a b : G) (m n : ℕ), 0 < m → 0 < n → orderOf a = m → orderOf b = n → Nat.gcd m n = 1 →
      zpowers a ⊓ zpowers b = ⊥) ∧ ProductOrder G := by
  refine ⟨?_, ?_⟩
  · rintro a b _ _ _ _ rfl rfl hc
    exact powers_meet_trivially hc
  rintro a b _ _ h _ _ rfl rfl hc
  have key : ∀ k : ℕ, (a * b) ^ k = 1 → orderOf a * orderOf b ∣ k := by
    intro k hk
    rw [(show Commute a b from h).mul_pow] at hk
    have hab : a ^ k = (b ^ k)⁻¹ := eq_inv_of_mul_eq_one_left hk
    have mem : a ^ k ∈ zpowers a ⊓ zpowers b :=
      ⟨npow_mem_zpowers a k, hab ▸ (zpowers b).inv_mem (npow_mem_zpowers b k)⟩
    rw [powers_meet_trivially hc, mem_bot] at mem
    have hb : b ^ k = 1 := by rw [← inv_inv (b ^ k), ← hab, mem, inv_one]
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hc (orderOf_dvd_of_pow_eq_one mem)
      (orderOf_dvd_of_pow_eq_one hb)
  exact Nat.dvd_antisymm (order_dvd_product h) (key _ (pow_orderOf_eq_one _))

/-- Raising `(ab)^k = e` to the power `n = |b|` removes `b`, so `m` divides `kn`, hence `k`. -/
theorem order_dvd_of_kill {a b : G} (h : a * b = b * a)
    (hc : Nat.gcd (orderOf a) (orderOf b) = 1) {k : ℕ} (hk : (a * b) ^ k = 1) : orderOf a ∣ k := by
  have killed : a ^ (k * orderOf b) = 1 := by
    calc a ^ (k * orderOf b) = a ^ (k * orderOf b) * (b ^ orderOf b) ^ k := by
          rw [pow_orderOf_eq_one, one_pow, mul_one]
      _ = a ^ (k * orderOf b) * b ^ (k * orderOf b) := by rw [← pow_mul, mul_comm (orderOf b) k]
      _ = (a * b) ^ (k * orderOf b) := ((show Commute a b from h).mul_pow _).symm
      _ = ((a * b) ^ k) ^ orderOf b := pow_mul _ _ _
      _ = 1 := by rw [hk, one_pow]
  exact Nat.Coprime.dvd_of_dvd_mul_right hc (orderOf_dvd_of_pow_eq_one killed)

/-- `grp.foundations.commuting-coprime-orders.proof-raise-to-kill-one-factor`: raise `(ab)^k = e` to
the power `n` to get `m ∣ k` by Euclid's lemma, exchange the roles of `a` and `b` to get `n ∣ k`, and
take `k = |ab|`. -/
theorem product_order_by_killing : ProductOrder G := by
  rintro a b _ _ h _ _ rfl rfl hc
  have key : ∀ k : ℕ, (a * b) ^ k = 1 → orderOf a * orderOf b ∣ k := by
    intro k hk
    have hm : orderOf a ∣ k := order_dvd_of_kill h hc hk
    have hn : orderOf b ∣ k :=
      order_dvd_of_kill h.symm (by rw [Nat.gcd_comm]; exact hc) (by rw [← h]; exact hk)
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hc hm hn
  exact Nat.dvd_antisymm (order_dvd_product h) (key _ (pow_orderOf_eq_one _))

/-- `grp.foundations.commuting-coprime-orders.proof-bezout-recovers-the-factors`: with `um + vn = 1`
the power `(ab)^(vn)` is `a` and `(ab)^(um)` is `b`. So `⟨a, b⟩ = ⟨ab⟩`, and `m` and `n` divide the
order of `ab`, which divides `mn`. -/
theorem coprime_orders_by_bezout (a b : G) (m n : ℕ) (h : a * b = b * a) (_hm : 0 < m) (_hn : 0 < n)
    (ha : orderOf a = m) (hb : orderOf b = n) (hc : Nat.gcd m n = 1) :
    orderOf (a * b) = m * n ∧
    zpowers a ⊓ zpowers b = ⊥ ∧
    (∀ u v : ℤ, u * m + v * n = 1 → a = (a * b) ^ (v * n) ∧ b = (a * b) ^ (u * m)) ∧
    closure {a, b} = zpowers (a * b) ∧
    IsCyclic (closure {a, b}) ∧ Nat.card (closure {a, b}) = m * n := by
  have am : a ^ (m : ℤ) = 1 := by rw [zpow_natCast, ← ha, pow_orderOf_eq_one]
  have bn : b ^ (n : ℤ) = 1 := by rw [zpow_natCast, ← hb, pow_orderOf_eq_one]
  have split : ∀ j : ℤ, (a * b) ^ j = a ^ j * b ^ j := (show Commute a b from h).mul_zpow
  -- Part 3
  have recover : ∀ u v : ℤ, u * m + v * n = 1 →
      a = (a * b) ^ (v * n) ∧ b = (a * b) ^ (u * m) := by
    intro u v huv
    constructor
    · symm
      calc (a * b) ^ (v * n) = a ^ (v * n) * (b ^ (n : ℤ)) ^ v := by
            rw [split, ← zpow_mul, mul_comm (n : ℤ) v]
        _ = a ^ (1 - u * m) := by rw [bn, one_zpow, mul_one, ← huv, add_sub_cancel_left]
        _ = a * (a ^ (m : ℤ)) ^ (-u) := by
            rw [← zpow_mul, ← zpow_one_add]; congr 1; ring
        _ = a := by rw [am, one_zpow, mul_one]
    · symm
      calc (a * b) ^ (u * m) = (a ^ (m : ℤ)) ^ u * b ^ (u * m) := by
            rw [split, ← zpow_mul, mul_comm (m : ℤ) u]
        _ = b ^ (1 - v * n) := by rw [am, one_zpow, one_mul, ← huv, add_sub_cancel_right]
        _ = b * (b ^ (n : ℤ)) ^ (-v) := by
            rw [← zpow_mul, ← zpow_one_add]; congr 1; ring
        _ = b := by rw [bn, one_zpow, mul_one]
  obtain ⟨u, v, huv⟩ : ∃ u v : ℤ, u * m + v * n = 1 := by
    refine ⟨Nat.gcdA m n, Nat.gcdB m n, ?_⟩
    have := Nat.gcd_eq_gcd_ab m n
    rw [hc] at this
    push_cast at this
    linarith
  obtain ⟨hau, hbv⟩ := recover u v huv
  have a_mem : a ∈ zpowers (a * b) := ⟨v * n, hau.symm⟩
  have b_mem : b ∈ zpowers (a * b) := ⟨u * m, hbv.symm⟩
  have gen : closure {a, b} = zpowers (a * b) := by
    apply le_antisymm
    · rw [closure_le]
      rintro x (rfl | rfl)
      · exact a_mem
      · exact b_mem
    · rw [zpowers_le]
      exact mul_mem (subset_closure (by simp)) (subset_closure (by simp))
  -- Part 1
  have order : orderOf (a * b) = m * n := by
    apply Nat.dvd_antisymm
    · rw [← ha, ← hb]; exact order_dvd_product h
    · have dm : m ∣ orderOf (a * b) := ha ▸ orderOf_dvd_of_mem_zpowers a_mem
      have dn : n ∣ orderOf (a * b) := hb ▸ orderOf_dvd_of_mem_zpowers b_mem
      exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hc dm dn
  refine ⟨order, powers_meet_trivially (by rw [ha, hb]; exact hc), recover, gen, ?_, ?_⟩
  · rw [gen]; infer_instance
  · rw [gen, Nat.card_zpowers, order]

end Arche.Lessons.GroupProofs.Foundations.CoprimeOrders

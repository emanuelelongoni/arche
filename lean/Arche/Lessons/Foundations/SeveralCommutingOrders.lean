import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.GroupTheory.OrderOfElement

set_option autoImplicit false

/-! The order of a product of several commuting elements. A list `a₁, …, a_r` with `r ≥ 1` is a map
`a : Fin (r + 1) → G`, and `(List.ofFn a).prod` is the product in the written order. -/

namespace Arche.Lessons.Foundations.SeveralCommutingOrders

open Finset

/-- An element that commutes with each entry of a list moves past the entries one at a time. -/
theorem move_past {G : Type*} [Group G] (c : G) (l : List G) (h : ∀ b ∈ l, b * c = c * b) :
    l.prod * c = c * l.prod := by
  induction l with
  | nil => simp
  | cons b l ih =>
    have tail := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons, mul_assoc, tail, ← mul_assoc, h b List.mem_cons_self, mul_assoc]

/-- Step 1 of `grp.foundations.order-of-several-commuting-product.proof-raise-to-the-common-multiple`:
integer powers go inside the product, by induction on the number of factors. -/
theorem prod_zpow {G : Type*} [Group G] (r : ℕ) (a : Fin (r + 1) → G)
    (comm : ∀ i j, i ≠ j → a i * a j = a j * a i) (k : ℤ) :
    (List.ofFn a).prod ^ k = (List.ofFn fun i => a i ^ k).prod := by
  induction r with
  | zero => simp
  | succ r ih =>
    -- b is the product of all factors but the last.
    let b := (List.ofFn fun i : Fin (r + 1) => a i.castSucc).prod
    have split : (List.ofFn a).prod = b * a (Fin.last _) := by
      rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]
    have commute : b * a (Fin.last _) = a (Fin.last _) * b := by
      refine move_past _ _ fun x hx => ?_
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
      exact comm _ _ (Fin.castSucc_lt_last i).ne
    have hypothesis : b ^ k = (List.ofFn fun i : Fin (r + 1) => a i.castSucc ^ k).prod :=
      ih (fun i => a i.castSucc) fun i j hij =>
        comm _ _ ((Fin.castSucc_injective _).ne hij)
    calc
      (List.ofFn a).prod ^ k = (b * a (Fin.last _)) ^ k := by rw [split]
      _ = b ^ k * a (Fin.last _) ^ k := Commute.mul_zpow commute k
      _ = (List.ofFn fun i => a i ^ k).prod := by
        rw [hypothesis, List.ofFn_succ' (fun i => a i ^ k), List.concat_eq_append,
          List.prod_append, List.prod_singleton]

/-- `grp.foundations.order-of-several-commuting-product`. -/
theorem order_dvd_lcm {G : Type*} [Group G] (r : ℕ) (a : Fin (r + 1) → G)
    (comm : ∀ i j, i ≠ j → a i * a j = a j * a i) (fin : ∀ i, IsOfFinOrder (a i)) :
    IsOfFinOrder (List.ofFn a).prod ∧
      orderOf (List.ofFn a).prod ∣ univ.lcm fun i => orderOf (a i) := by
  let L := univ.lcm fun i => orderOf (a i)
  have positive : 0 < L := by
    refine Nat.pos_of_ne_zero fun h => ?_
    obtain ⟨i, -, hi⟩ := Finset.lcm_eq_zero_iff.mp h
    exact (fin i).orderOf_pos.ne' hi
  -- Step 2: the exponent L sends every factor, hence the product, to the identity.
  have kill : (List.ofFn a).prod ^ (L : ℤ) = 1 := by
    have each (i : Fin (r + 1)) : a i ^ (L : ℤ) = 1 :=
      orderOf_dvd_iff_zpow_eq_one.mp (Int.natCast_dvd_natCast.mpr (dvd_lcm (mem_univ i)))
    rw [prod_zpow r a comm]
    refine List.prod_eq_one fun x hx => ?_
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact each i
  -- Step 3: L is positive, and the order divides every exponent that gives the identity.
  have finite : IsOfFinOrder (List.ofFn a).prod :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨L, positive, by exact_mod_cast kill⟩
  exact ⟨finite, Int.natCast_dvd_natCast.mp (orderOf_dvd_iff_zpow_eq_one.mpr kill)⟩

/-- `grp.foundations.product-order-forces-pairwise-coprime`, by
`proof-a-smaller-common-multiple`. -/
theorem coprime_of_order_eq_prod {G : Type*} [Group G] (r : ℕ) (a : Fin (r + 1) → G)
    (comm : ∀ i j, i ≠ j → a i * a j = a j * a i) (fin : ∀ i, IsOfFinOrder (a i))
    (full : orderOf (List.ofFn a).prod = ∏ i, orderOf (a i)) (i j : Fin (r + 1)) (ne : i ≠ j) :
    Nat.gcd (orderOf (a i)) (orderOf (a j)) = 1 := by
  let n := fun k => orderOf (a k)
  let P := ∏ k, n k
  let L := univ.lcm n
  let d := Nat.gcd (n i) (n j)
  have Ppos : 0 < P := prod_pos fun k _ => (fin k).orderOf_pos
  have dpos : 0 < d := Nat.gcd_pos_of_pos_left _ (fin i).orderOf_pos
  -- Step 1: P divides L.
  have bound : P ∣ L := by
    have h := (order_dvd_lcm r a comm fin).2
    rwa [full] at h
  -- Step 2: take d out of one factor n l; what is left is divisible by every other factor.
  have takeOut (l : Fin (r + 1)) (hd : d ∣ n l) :
      P / d = n l / d * ∏ k ∈ univ.erase l, n k := by
    change (∏ k, n k) / d = _
    rw [← mul_prod_erase univ n (mem_univ l), Nat.mul_div_right_comm hd]
  have others (l : Fin (r + 1)) (hd : d ∣ n l) (k : Fin (r + 1)) (hk : k ≠ l) : n k ∣ P / d := by
    rw [takeOut l hd]
    exact (dvd_prod_of_mem n (mem_erase.mpr ⟨hk, mem_univ k⟩)).mul_left _
  have smaller : L ∣ P / d := by
    refine Finset.lcm_dvd fun k _ => ?_
    by_cases hk : k = i
    · exact others j (Nat.gcd_dvd_right _ _) k (hk ▸ ne)
    · exact others i (Nat.gcd_dvd_left _ _) k hk
  -- Step 3: compare sizes.
  have integer : d * (P / d) = P :=
    Nat.mul_div_cancel' ((Nat.gcd_dvd_left _ _).trans (dvd_prod_of_mem n (mem_univ i)))
  have quotientPos : 0 < P / d := Nat.pos_of_ne_zero fun h => by
    rw [h, mul_zero] at integer
    exact Ppos.ne integer
  have size : P ≤ P / d := Nat.le_of_dvd quotientPos (bound.trans smaller)
  have small : d ≤ 1 := by
    by_contra h
    have : 2 * (P / d) ≤ d * (P / d) := Nat.mul_le_mul_right _ (by omega)
    omega
  exact le_antisymm small dpos

end Arche.Lessons.Foundations.SeveralCommutingOrders

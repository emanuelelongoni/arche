import Mathlib

/-!
Drills about the subgroups of a cyclic group.

Certificates for the drills of `library/drills/grp.foundations.subgroups-of-cyclic.yaml`. The set of
all powers of `g` is the subgroup `zpowers g`.
-/

set_option autoImplicit false

namespace Arche.Drills.Items.SubgroupsOfCyclic

open Subgroup

/-! ## Which points does one reach? -/

/-- `g ^ k` is a power of `g ^ a` exactly when `gcd (a, n)` divides `k`, where `n` is the order of
`g`. -/
theorem mem_powers {G : Type*} [Group G] (g : G) (a : ℕ) (k : ℤ) :
    g ^ k ∈ zpowers (g ^ a) ↔ ((a.gcd (orderOf g) : ℕ) : ℤ) ∣ k := by
  constructor
  · rintro ⟨j, hj⟩
    have hj : g ^ ((a : ℤ) * j) = g ^ k := by rw [zpow_mul, zpow_natCast]; exact hj
    have h1 : ((a.gcd (orderOf g) : ℕ) : ℤ) ∣ a := by exact_mod_cast Nat.gcd_dvd_left _ _
    have h2 : ((a.gcd (orderOf g) : ℕ) : ℤ) ∣ orderOf g := by exact_mod_cast Nat.gcd_dvd_right _ _
    exact (dvd_sub_right (h1.mul_right j)).1 (h2.trans (orderOf_dvd_sub_iff_zpow_eq_zpow.2 hj))
  · rintro ⟨t, rfl⟩
    rw [Nat.gcd_eq_gcd_ab, add_mul, zpow_add, mul_assoc, mul_assoc, zpow_mul g (orderOf g),
      zpow_natCast g (orderOf g), pow_orderOf_eq_one, one_zpow, mul_one, zpow_mul, zpow_natCast]
    exact zpow_mem (mem_zpowers _) _

/-- Two powers of `g` have the same powers exactly when their exponents have the same greatest
common divisor with the order of `g`. -/
theorem same_iff {G : Type*} [Group G] (g : G) (a b : ℕ) :
    zpowers (g ^ a) = zpowers (g ^ b) ↔ a.gcd (orderOf g) = b.gcd (orderOf g) := by
  constructor
  · intro h
    have key : ∀ k : ℤ, ((a.gcd (orderOf g) : ℕ) : ℤ) ∣ k ↔ ((b.gcd (orderOf g) : ℕ) : ℤ) ∣ k :=
      fun k => by rw [← mem_powers, ← mem_powers, h]
    exact Nat.dvd_antisymm (by exact_mod_cast (key _).2 dvd_rfl)
      (by exact_mod_cast (key _).1 dvd_rfl)
  · intro h
    apply le_antisymm
    · rw [zpowers_le, ← zpow_natCast g a, mem_powers, ← h]
      exact_mod_cast Nat.gcd_dvd_left _ _
    · rw [zpowers_le, ← zpow_natCast g b, mem_powers, h]
      exact_mod_cast Nat.gcd_dvd_left _ _

/-- If `g` has order `n ≠ 0`, then `g ^ k` has `n / gcd (n, k)` different powers. -/
theorem card_powers {G : Type*} [Group G] (g : G) (k : ℕ) (hg : orderOf g ≠ 0) :
    Nat.card (zpowers (g ^ k)) = orderOf g / (orderOf g).gcd k := by
  rw [Nat.card_zpowers, (orderOf_ne_zero_iff.1 hg).orderOf_pow]

/-- There is an element of each order. -/
theorem exists_order (n : ℕ) : ∃ (G : Type) (_ : Group G) (g : G), orderOf g = n :=
  ⟨Multiplicative (ZMod n), inferInstance, .ofAdd 1,
    by rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]⟩

/-- If `g` has order `30`, in any group, then `g ^ 12` has `5` different powers, and so not `2`, `6`
or `12`. They are the powers of `g ^ 6`, and `6` is the greatest common divisor of `30` and `12`. -/
theorem order_thirty :
    (∀ (G : Type*) [Group G] (g : G), orderOf g = 30 →
      Nat.card (zpowers (g ^ 12)) = 5 ∧
      (∀ m ∈ ({2, 6, 12} : Set ℕ), Nat.card (zpowers (g ^ 12)) ≠ m) ∧
      zpowers (g ^ 12) = zpowers (g ^ 6)) ∧
    (∃ (G : Type) (_ : Group G) (g : G), orderOf g = 30) ∧
    Nat.gcd 30 12 = 6 ∧ 30 / 6 = 5 := by
  refine ⟨fun G _ g hg => ?_, exists_order 30, by norm_num, by norm_num⟩
  have h : Nat.card (zpowers (g ^ 12)) = 5 := by rw [card_powers g 12 (by simp [hg]), hg]; norm_num
  refine ⟨h, ?_, (same_iff g 12 6).2 (by rw [hg]; norm_num)⟩
  rw [h]
  simp

/-- If `g` has order `20`, in any group, then `g ^ 4` and `g ^ 16` have the same powers as `g ^ 8`,
and `g ^ 2` and `g ^ 10` do not. In general `g ^ a` and `g ^ b` have the same powers exactly when `a`
and `b` have the same greatest common divisor with `20`. -/
theorem same_powers :
    (∀ (G : Type*) [Group G] (g : G), orderOf g = 20 →
      zpowers (g ^ 4) = zpowers (g ^ 8) ∧ zpowers (g ^ 2) ≠ zpowers (g ^ 8) ∧
      zpowers (g ^ 10) ≠ zpowers (g ^ 8) ∧ zpowers (g ^ 16) = zpowers (g ^ 8) ∧
      ∀ a b : ℕ, zpowers (g ^ a) = zpowers (g ^ b) ↔ Nat.gcd 20 a = Nat.gcd 20 b) ∧
    (∃ (G : Type) (_ : Group G) (g : G), orderOf g = 20) ∧
    Nat.gcd 20 8 = 4 ∧ Nat.gcd 20 4 = 4 ∧ Nat.gcd 20 16 = 4 ∧ Nat.gcd 20 2 = 2 ∧
    Nat.gcd 20 10 = 10 := by
  refine ⟨fun G _ g hg => ?_, exists_order 20, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num⟩
  have key : ∀ a b : ℕ, zpowers (g ^ a) = zpowers (g ^ b) ↔ Nat.gcd 20 a = Nat.gcd 20 b := by
    intro a b
    rw [same_iff, hg, Nat.gcd_comm a, Nat.gcd_comm b]
  refine ⟨?_, ?_, ?_, ?_, key⟩ <;> simp only [ne_eq, key] <;> norm_num

/-- If `g` has order `24`, in any group, then the elements that are powers of `g ^ 4` and of `g ^ 6`
are the powers of `g ^ 12`, namely `1` and `g ^ 12`. They are not the powers of `g ^ 2`, of `g ^ 24`
(which is `1`) or of `g ^ 10`. The steps of the explanation are proved as well. -/
theorem both_at_once :
    (∀ (G : Type*) [Group G] (g : G), orderOf g = 24 →
      zpowers (g ^ 4) ⊓ zpowers (g ^ 6) = zpowers (g ^ 12) ∧
      zpowers (g ^ 4) ⊓ zpowers (g ^ 6) ≠ zpowers (g ^ 2) ∧
      zpowers (g ^ 4) ⊓ zpowers (g ^ 6) ≠ zpowers (g ^ 24) ∧
      zpowers (g ^ 4) ⊓ zpowers (g ^ 6) ≠ zpowers (g ^ 10) ∧
      zpowers (g ^ 24) = ⊥ ∧
      Nat.card (zpowers (g ^ 4)) = 6 ∧ Nat.card (zpowers (g ^ 6)) = 4 ∧
      (∀ k : ℤ, g ^ k ∈ zpowers (g ^ 4) ↔ 4 ∣ k) ∧ (∀ k : ℤ, g ^ k ∈ zpowers (g ^ 6) ↔ 6 ∣ k) ∧
      (zpowers (g ^ 12) : Set G) = {1, g ^ 12} ∧ g ^ 12 ≠ 1) ∧
    (∃ (G : Type) (_ : Group G) (g : G), orderOf g = 24) ∧
    ∀ k : ℤ, 4 ∣ k ∧ 6 ∣ k ↔ 12 ∣ k := by
  have ar : ∀ k : ℤ, 4 ∣ k ∧ 6 ∣ k ↔ 12 ∣ k := fun k => by omega
  refine ⟨fun G _ g hg => ?_, exists_order 24, ar⟩
  have m4 : ∀ k : ℤ, g ^ k ∈ zpowers (g ^ 4) ↔ 4 ∣ k := fun k => by
    rw [mem_powers, hg]; norm_num
  have m6 : ∀ k : ℤ, g ^ k ∈ zpowers (g ^ 6) ↔ 6 ∣ k := fun k => by
    rw [mem_powers, hg]; norm_num
  have m12 : ∀ k : ℤ, g ^ k ∈ zpowers (g ^ 12) ↔ 12 ∣ k := fun k => by
    rw [mem_powers, hg]; norm_num
  have sub : ∀ (a : ℕ) (x : G), x ∈ zpowers (g ^ a) → ∃ k : ℤ, g ^ k = x := by
    rintro a x ⟨j, rfl⟩
    exact ⟨a * j, by rw [zpow_mul, zpow_natCast]⟩
  have e : zpowers (g ^ 4) ⊓ zpowers (g ^ 6) = zpowers (g ^ 12) := by
    ext x
    rw [mem_inf]
    constructor
    · intro hx
      obtain ⟨k, rfl⟩ := sub 4 x hx.1
      rwa [m4, m6, ar, ← m12] at hx
    · intro hx
      obtain ⟨k, rfl⟩ := sub 12 x hx
      rwa [m4, m6, ar, ← m12]
  have h24 : g ^ 24 = 1 := hg ▸ pow_orderOf_eq_one g
  have h12 : (g ^ 12) ^ 2 = 1 := by rw [← pow_mul, h24]
  refine ⟨e, ?_, ?_, ?_, ?_, ?_, ?_, m4, m6, ?_, ?_⟩
  · rw [e, Ne, same_iff, hg]; norm_num
  · rw [e, Ne, same_iff, hg]; norm_num
  · rw [e, Ne, same_iff, hg]; norm_num
  · rw [h24, zpowers_one_eq_bot]
  · rw [card_powers g 4 (by simp [hg]), hg]; norm_num
  · rw [card_powers g 6 (by simp [hg]), hg]; norm_num
  · ext x
    constructor
    · rintro ⟨j, rfl⟩
      change (g ^ 12) ^ j = 1 ∨ (g ^ 12) ^ j = g ^ 12
      have two : (g ^ 12) ^ (2 : ℤ) = 1 := by exact_mod_cast h12
      rcases Int.even_or_odd' j with ⟨i, rfl | rfl⟩
      · left; rw [zpow_mul, two, one_zpow]
      · right; rw [zpow_add, zpow_mul, two, one_zpow, one_mul, zpow_one]
    · rintro (rfl | rfl)
      · exact one_mem _
      · exact mem_zpowers _
  · rw [Ne, ← orderOf_dvd_iff_pow_eq_one, hg]; norm_num

/-- There is a cyclic group of each size `n ≥ 1`. So the assumptions of the theorems below about a
cyclic group with `9`, `100`, `16`, `36` or `45` elements can be met. -/
theorem exists_cyclic (n : ℕ) : ∃ (G : Type) (_ : Group G), IsCyclic G ∧ Nat.card G = n :=
  ⟨Multiplicative (ZMod n), inferInstance, inferInstance,
    (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod n)⟩

/-- In a finite group all elements are powers of `g` exactly when the order of `g` is the size of the
group. -/
theorem generates_iff {G : Type*} [Group G] [Finite G] (g : G) :
    (∀ x, x ∈ zpowers g) ↔ orderOf g = Nat.card G := by
  rw [← eq_top_iff', ← Nat.card_zpowers, card_eq_iff_eq_top]

/-- In every cyclic group with `9` elements exactly `6` elements have all the others as powers, and
so not `1`, `3` or `8`. If `g` is one of them, `g ^ k` is one exactly when `k` and `9` are coprime;
from `1` to `9` these `k` are `1, 2, 4, 5, 7, 8`, and each element is `g ^ k` for exactly one `k`
from `1` to `9`. -/
theorem how_many_generate :
    (∀ (G : Type*) [Group G], IsCyclic G → Nat.card G = 9 →
      Nat.card {g : G // ∀ x, x ≠ g → x ∈ zpowers g} = 6 ∧
      (∀ m ∈ ({1, 3, 8} : Set ℕ), Nat.card {g : G // ∀ x, x ≠ g → x ∈ zpowers g} ≠ m) ∧
      ∀ g : G, (∀ x, x ≠ g → x ∈ zpowers g) →
        (∀ k : ℕ, (∀ x, x ≠ g ^ k → x ∈ zpowers (g ^ k)) ↔ Nat.gcd k 9 = 1) ∧
        ∀ x : G, ∃! k : ℕ, k ∈ Finset.Icc 1 9 ∧ g ^ k = x) ∧
    (Finset.Icc 1 9).filter (fun k => Nat.gcd k 9 = 1) = {1, 2, 4, 5, 7, 8} := by
  refine ⟨fun G _ hc h9 => ?_, by decide⟩
  classical
  have : Finite G := Nat.finite_of_card_ne_zero (by simp [h9])
  have := Fintype.ofFinite G
  have gen : ∀ g : G, (∀ x, x ≠ g → x ∈ zpowers g) ↔ orderOf g = 9 := by
    intro g
    rw [← h9, ← generates_iff]
    exact ⟨fun h x => (eq_or_ne x g).elim (fun e => e ▸ mem_zpowers x) (h x), fun h x _ => h x⟩
  have c : Nat.card {g : G // ∀ x, x ≠ g → x ∈ zpowers g} = 6 := by
    simp only [gen]
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, IsCyclic.card_orderOf_eq_totient
      (by rw [← Nat.card_eq_fintype_card, h9])]
    decide
  refine ⟨c, by rw [c]; simp, fun g hg => ⟨fun k => ?_, fun x => ?_⟩⟩
  · rw [gen] at hg ⊢
    rw [orderOf_pow, hg, Nat.gcd_comm k]
    have hd : Nat.gcd 9 k ∣ 9 := Nat.gcd_dvd_left _ _
    have hle := Nat.le_of_dvd (by norm_num) hd
    generalize Nat.gcd 9 k = d at *
    interval_cases d <;> simp_all
  · have hg' := (gen g).1 hg
    obtain ⟨j, hj⟩ := (generates_iff g).2 (hg'.trans h9.symm) x
    change g ^ j = x at hj
    have hr : ∃ k ∈ Finset.Icc 1 9, (9 : ℤ) ∣ (k : ℕ) - j := by
      refine ⟨((j - 1) % 9 + 1).toNat, ?_, ?_⟩
      · rw [Finset.mem_Icc]; omega
      · omega
    obtain ⟨k, hk, hd⟩ := hr
    refine ⟨k, ⟨hk, ?_⟩, ?_⟩
    · rw [← hj, ← zpow_natCast]
      refine orderOf_dvd_sub_iff_zpow_eq_zpow.1 ?_
      rw [hg']; exact hd
    · rintro l ⟨hl, hlx⟩
      have h1 : ((orderOf g : ℕ) : ℤ) ∣ (l : ℕ) - j :=
        orderOf_dvd_sub_iff_zpow_eq_zpow.2 (by rw [zpow_natCast, hlx, hj])
      rw [hg'] at h1
      rw [Finset.mem_Icc] at hl hk
      omega

/-! ## Exactly one -/

/-- A finite cyclic group has exactly one subgroup with `d` elements for each divisor `d` of its
size. -/
theorem exactly_one {G : Type*} [Group G] [Finite G] [IsCyclic G] {d : ℕ} (hd : d ∣ Nat.card G) :
    ∃! H : Subgroup G, Nat.card H = d := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := G)
  obtain ⟨m, hm⟩ := hd
  have hpos : 0 < Nat.card G := Nat.card_pos
  have m0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have h : Nat.card (zpowers (g ^ m)) = d := by
    rw [card_powers g m (by omega), hg, hm, Nat.gcd_mul_left_left, Nat.mul_div_cancel _ m0]
  exact ⟨_, h, fun K hK => IsCyclic.subgroup_eq_iff_card_eq.2 (hK.trans h.symm)⟩

/-- In every cyclic group with `100` elements, if `a` and `b` have order `5`, then `b` is a power of
`a`. Their powers form subgroups with `5` elements, and there is only one such subgroup. Such
elements exist. -/
theorem two_elements_of_order_five (G : Type*) [Group G] (hc : IsCyclic G) (h : Nat.card G = 100) :
    (∀ a b : G, orderOf a = 5 → orderOf b = 5 →
      b ∈ zpowers a ∧ Nat.card (zpowers a) = 5 ∧ Nat.card (zpowers b) = 5) ∧
    (∃! H : Subgroup G, Nat.card H = 5) ∧ ∃ a : G, orderOf a = 5 := by
  have : Finite G := Nat.finite_of_card_ne_zero (by simp [h])
  have u : ∃! H : Subgroup G, Nat.card H = 5 := exactly_one (by rw [h]; norm_num)
  refine ⟨fun a b ha hb => ?_, u, ?_⟩
  · have ca : Nat.card (zpowers a) = 5 := by rw [Nat.card_zpowers, ha]
    have cb : Nat.card (zpowers b) = 5 := by rw [Nat.card_zpowers, hb]
    exact ⟨u.unique cb ca ▸ mem_zpowers b, ca, cb⟩
  · obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := G)
    refine ⟨g ^ 20, ?_⟩
    rw [orderOf_pow, hg, h]; norm_num

/-- A cyclic group with `16` elements has exactly `5` subgroups, and so not `2`, `8` or `16`: one for
each divisor of `16`. Of any two of them one lies in the other. -/
theorem how_many_subgroups (G : Type*) [Group G] (hc : IsCyclic G) (h : Nat.card G = 16) :
    Nat.card (Subgroup G) = 5 ∧
    (∀ m ∈ ({2, 8, 16} : Set ℕ), Nat.card (Subgroup G) ≠ m) ∧
    Nat.divisors 16 = {1, 2, 4, 8, 16} ∧
    (∀ H : Subgroup G, Nat.card H ∣ 16) ∧
    (∀ d, d ∣ 16 → ∃! H : Subgroup G, Nat.card H = d) ∧
    ∀ H K : Subgroup G, H ≤ K ↔ Nat.card H ≤ Nat.card K := by
  have : Finite G := Nat.finite_of_card_ne_zero (by simp [h])
  have dv : Nat.divisors 16 = {1, 2, 4, 8, 16} := by decide +kernel
  have div : ∀ H : Subgroup G, Nat.card H ∣ 16 := fun H => h ▸ card_subgroup_dvd_card H
  have one : ∀ d, d ∣ 16 → ∃! H : Subgroup G, Nat.card H = d := fun d hd =>
    exactly_one (by rwa [h])
  have c : Nat.card (Subgroup G) = 5 := by
    let f : Subgroup G → Nat.divisors 16 :=
      fun H => ⟨Nat.card H, Nat.mem_divisors.2 ⟨div H, by norm_num⟩⟩
    have hf : Function.Bijective f := by
      refine ⟨fun H K e => (one _ (div K)).unique (congrArg Subtype.val e) rfl, fun d => ?_⟩
      obtain ⟨H, hH, -⟩ := one d.1 (Nat.dvd_of_mem_divisors d.2)
      exact ⟨H, Subtype.ext hH⟩
    rw [Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card, Fintype.card_coe, dv]
    rfl
  refine ⟨c, by rw [c]; simp, dv, div, one, fun H K => ⟨fun i => card_le_of_le i, fun i => ?_⟩⟩
  rw [IsCyclic.subgroup_le_iff_card_dvd]
  have mem : ∀ H : Subgroup G, Nat.card H ∈ ({1, 2, 4, 8, 16} : Finset ℕ) := fun H =>
    dv ▸ Nat.mem_divisors.2 ⟨div H, by norm_num⟩
  have a := mem H
  have b := mem K
  simp only [Finset.mem_insert, Finset.mem_singleton] at a b
  rcases a with a | a | a | a | a <;> rcases b with b | b | b | b | b <;> rw [a, b] at i ⊢ <;>
    revert i <;> decide

/-- The pairs of remainders modulo `6`, added in each place, form a group with `36` elements that is
not cyclic. The pairs `(3, 0)` and `(0, 3)` have order `2` and generate two different subgroups with
`2` elements. A cyclic group with `36` elements has exactly one subgroup with `2` elements. -/
theorem product_of_two :
    ¬ IsAddCyclic (ZMod 6 × ZMod 6) ∧ Nat.card (ZMod 6 × ZMod 6) = 36 ∧
    addOrderOf ((3, 0) : ZMod 6 × ZMod 6) = 2 ∧ addOrderOf ((0, 3) : ZMod 6 × ZMod 6) = 2 ∧
    AddSubgroup.zmultiples ((3, 0) : ZMod 6 × ZMod 6) ≠ AddSubgroup.zmultiples (0, 3) ∧
    Nat.card (AddSubgroup.zmultiples ((3, 0) : ZMod 6 × ZMod 6)) = 2 ∧
    Nat.card (AddSubgroup.zmultiples ((0, 3) : ZMod 6 × ZMod 6)) = 2 ∧
    ∀ (G : Type*) [Group G], IsCyclic G → Nat.card G = 36 →
      ∃! H : Subgroup G, Nat.card H = 2 := by
  have o1 : addOrderOf ((3, 0) : ZMod 6 × ZMod 6) = 2 :=
    addOrderOf_eq_prime (by decide) (by decide)
  have o2 : addOrderOf ((0, 3) : ZMod 6 × ZMod 6) = 2 :=
    addOrderOf_eq_prime (by decide) (by decide)
  have c1 : Nat.card (AddSubgroup.zmultiples ((3, 0) : ZMod 6 × ZMod 6)) = 2 := by
    rw [Nat.card_zmultiples, o1]
  have c2 : Nat.card (AddSubgroup.zmultiples ((0, 3) : ZMod 6 × ZMod 6)) = 2 := by
    rw [Nat.card_zmultiples, o2]
  have ne : AddSubgroup.zmultiples ((3, 0) : ZMod 6 × ZMod 6) ≠ AddSubgroup.zmultiples (0, 3) := by
    intro e
    have m : ((3, 0) : ZMod 6 × ZMod 6) ∈ AddSubgroup.zmultiples ((0, 3) : ZMod 6 × ZMod 6) :=
      e ▸ AddSubgroup.mem_zmultiples _
    obtain ⟨k, hk⟩ := m
    have := congrArg Prod.fst hk
    simp at this
    revert this
    decide
  refine ⟨fun hc => ne (IsAddCyclic.addSubgroup_eq_iff_card_eq.2 (c1.trans c2.symm)), by simp,
    o1, o2, ne, c1, c2, fun G _ hc h => ?_⟩
  have : Finite G := Nat.finite_of_card_ne_zero (by simp [h])
  exact exactly_one (by rw [h]; norm_num)

/-- In every cyclic group with `45` elements exactly `3` elements satisfy `x ^ 6 = 1`, and so not
`1`, `6` or `15`. The order of such an `x` divides `6` and `45`, and so `3`; the solutions are those
of `x ^ 3 = 1`. -/
theorem few_solutions (G : Type*) [Group G] (hc : IsCyclic G) (h : Nat.card G = 45) :
    Nat.card {x : G // x ^ 6 = 1} = 3 ∧
    (∀ m ∈ ({1, 6, 15} : Set ℕ), Nat.card {x : G // x ^ 6 = 1} ≠ m) ∧
    (∀ x : G, x ^ 6 = 1 → orderOf x ∣ 6 ∧ orderOf x ∣ 45 ∧ orderOf x ∣ 3) ∧
    (∀ x : G, x ^ 6 = 1 ↔ x ^ 3 = 1) ∧
    Nat.card {x : G // x ^ 3 = 1} = 3 := by
  have : Finite G := Nat.finite_of_card_ne_zero (by simp [h])
  let := IsCyclic.commGroup (α := G)
  have sol : ∀ d : ℕ, Nat.card {x : G // x ^ d = 1} = Nat.gcd 45 d := by
    intro d
    rw [← h, ← IsCyclic.card_powMonoidHom_ker (G := G) d]
    rfl
  have ord : ∀ x : G, x ^ 6 = 1 → orderOf x ∣ 6 ∧ orderOf x ∣ 45 ∧ orderOf x ∣ 3 := by
    intro x hx
    have a := orderOf_dvd_of_pow_eq_one hx
    have b : orderOf x ∣ 45 := h ▸ orderOf_dvd_natCard x
    exact ⟨a, b, Nat.dvd_gcd a b⟩
  have c : Nat.card {x : G // x ^ 6 = 1} = 3 := sol 6
  refine ⟨c, by rw [c]; simp, ord, fun x => ⟨fun hx => ?_, fun hx => ?_⟩, sol 3⟩
  · exact orderOf_dvd_iff_pow_eq_one.1 (ord x hx).2.2
  · rw [show 6 = 3 * 2 from rfl, pow_mul, hx, one_pow]

/-- The claim is false, and the fourth line is the first that does not follow. In every finite group
with a subgroup for each divisor of its size `n` there is a subgroup with `n` elements (lines 1 to
3). For the permutations of three things the assumption holds, and no subgroup with `6` elements
consists of the powers of one element (line 4). If there were such an `h` in a finite group, the
group would consist of its powers (line 5). The facts of the explanation: subgroups with `1`, `2`,
`3` and `6` elements, an exchange has order `2`, a cycle of all three has order `3`, no element has
order `6`, and a subgroup with `n` elements is the whole group. -/
theorem all_proper_cyclic :
    (∀ (G : Type*) [Group G] [Finite G],
      (∀ d, d ∣ Nat.card G → ∃ H : Subgroup G, Nat.card H = d) →
      Nat.card G ∣ Nat.card G ∧ ∃ H : Subgroup G, Nat.card H = Nat.card G) ∧
    ((∀ d, d ∣ Nat.card (Equiv.Perm (Fin 3)) →
        ∃ H : Subgroup (Equiv.Perm (Fin 3)), Nat.card H = d) ∧
      (∀ H : Subgroup (Equiv.Perm (Fin 3)), Nat.card H = Nat.card (Equiv.Perm (Fin 3)) →
        ¬ ∃ h, zpowers h = H) ∧
      ¬ IsCyclic (Equiv.Perm (Fin 3))) ∧
    (∀ (G : Type*) [Group G] [Finite G] (H : Subgroup G), Nat.card H = Nat.card G →
      H = ⊤ ∧ ∀ h : G, zpowers h = H → ∀ x : G, x ∈ zpowers h) ∧
    Nat.card (Equiv.Perm (Fin 3)) = 6 ∧
    (∀ d ∈ ({1, 2, 3, 6} : Set ℕ), ∃ H : Subgroup (Equiv.Perm (Fin 3)), Nat.card H = d) ∧
    (∀ i j : Fin 3, i ≠ j → orderOf (Equiv.swap i j) = 2) ∧
    (∀ s : Equiv.Perm (Fin 3), s.IsThreeCycle → orderOf s = 3) ∧
    orderOf (finRotate 3) = 3 ∧
    ∀ s : Equiv.Perm (Fin 3), orderOf s ≠ 6 := by
  have c6 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm]; rfl
  have sw : ∀ i j : Fin 3, i ≠ j → orderOf (Equiv.swap i j) = 2 := fun i j hij =>
    orderOf_eq_prime (by rw [pow_two, Equiv.swap_mul_self]) (by rwa [Ne, Equiv.swap_eq_one_iff])
  have rot : orderOf (finRotate 3) = 3 := orderOf_eq_prime (by decide) (by decide)
  have no6 : ∀ s : Equiv.Perm (Fin 3), orderOf s ≠ 6 := by
    intro s hs
    have all : ∀ s : Equiv.Perm (Fin 3), s ^ 2 = 1 ∨ s ^ 3 = 1 := by decide
    rcases all s with h | h
    · have := orderOf_dvd_of_pow_eq_one h
      rw [hs] at this; norm_num at this
    · have := orderOf_dvd_of_pow_eq_one h
      rw [hs] at this; norm_num at this
  have ex : ∀ d ∈ ({1, 2, 3, 6} : Set ℕ),
      ∃ H : Subgroup (Equiv.Perm (Fin 3)), Nat.card H = d := by
    rintro d (rfl | rfl | rfl | rfl)
    · exact ⟨⊥, card_bot⟩
    · exact ⟨zpowers (Equiv.swap 0 1), by rw [Nat.card_zpowers, sw 0 1 (by decide)]⟩
    · exact ⟨zpowers (finRotate 3), by rw [Nat.card_zpowers, rot]⟩
    · exact ⟨⊤, by rw [card_top, c6]⟩
  have top : ∀ H : Subgroup (Equiv.Perm (Fin 3)), Nat.card H = Nat.card (Equiv.Perm (Fin 3)) →
      ¬ ∃ h, zpowers h = H := by
    rintro _ hH ⟨h, rfl⟩
    exact no6 h (by rw [← Nat.card_zpowers, hH, c6])
  refine ⟨fun G _ _ hG => ⟨dvd_rfl, hG _ dvd_rfl⟩, ⟨fun d hd => ex d ?_, top, fun hc => ?_⟩,
    fun G _ _ H hH => ?_, c6, ex, sw, fun s hs => hs.orderOf, rot, no6⟩
  · have : d ∈ Nat.divisors 6 := Nat.mem_divisors.2 ⟨c6 ▸ hd, by norm_num⟩
    rw [show Nat.divisors 6 = {1, 2, 3, 6} by decide +kernel] at this
    simpa using this
  · obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Equiv.Perm (Fin 3))
    exact no6 g (hg.trans c6)
  · have t := card_eq_iff_eq_top H |>.1 hH
    exact ⟨t, fun h hh x => by rw [hh, t]; exact mem_top x⟩

end Arche.Drills.Items.SubgroupsOfCyclic

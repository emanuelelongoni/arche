import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic
import Arche.Lessons.GroupProofs.Foundations.SubgroupOfPowers

set_option autoImplicit false

/-!
# The order of a product of commuting elements

Finite order is written `0 < orderOf a`; `powers a` is the set of integer powers of `a`.
-/

namespace Arche.Lessons.GroupProofs.Foundations.ProductsOfCommutingElements

open Arche.Lessons.GroupProofs.Foundations.OrdersOfPowersAndConjugates
open Arche.Lessons.GroupProofs.Foundations.SubgroupOfPowers

variable {G : Type*} [Group G]

/-- The upper bound, common to both proofs: the least common multiple is an exponent of `ab`. -/
theorem upper_bound {a b : G} (h : a * b = b * a) (ha : 0 < orderOf a) (hb : 0 < orderOf b) :
    0 < orderOf (a * b) ∧ orderOf (a * b) ∣ Nat.lcm (orderOf a) (orderOf b) := by
  have e : (a * b) ^ Nat.lcm (orderOf a) (orderOf b) = 1 := by
    rw [Commute.mul_pow h, orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_lcm_left _ _),
      orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_lcm_right _ _), mul_one]
  exact ⟨orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨_, Nat.lcm_pos ha hb, e⟩),
    orderOf_dvd_of_pow_eq_one e⟩

/-- Raising `(ab)ᵏ = 1` to the order of `b` removes `b`. -/
theorem kill_second {a b : G} (h : a * b = b * a) {k : ℕ} (hk : (a * b) ^ k = 1) :
    orderOf a ∣ k * orderOf b := by
  apply orderOf_dvd_of_pow_eq_one
  have e : (a * b) ^ (k * orderOf b) = 1 := by rw [pow_mul, hk, one_pow]
  have hb : b ^ (k * orderOf b) = 1 := by rw [mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]
  rwa [Commute.mul_pow h, hb, mul_one] at e

/-- `grp.foundations.order-of-commuting-product.proof-raise-to-kill-one-factor`: with `m = d m₁` and
`n = d n₁`, raising to the power `n` gives `m₁ ∣ k n₁`, so `m₁ ∣ k`; by symmetry `n₁ ∣ k`, and
`m₁ n₁ = L / d`. -/
theorem bounds_by_killing_a_factor (a b : G) (h : a * b = b * a) (m n : ℕ) (hm : 0 < m)
    (hn : 0 < n) (ha : orderOf a = m) (hb : orderOf b = n) :
    0 < orderOf (a * b) ∧ Nat.lcm m n / Nat.gcd m n ∣ orderOf (a * b) ∧
      orderOf (a * b) ∣ Nat.lcm m n := by
  obtain ⟨hpos, hup⟩ := upper_bound h (ha ▸ hm) (hb ▸ hn)
  rw [ha, hb] at hup
  refine ⟨hpos, ?_, hup⟩
  have hd : 0 < Nat.gcd m n := Nat.gcd_pos_of_pos_left _ hm
  obtain ⟨m₁, hm₁⟩ := Nat.gcd_dvd_left m n
  obtain ⟨n₁, hn₁⟩ := Nat.gcd_dvd_right m n
  have hprod := Nat.gcd_mul_lcm m n
  have h₁ := kill_second h (pow_orderOf_eq_one (a * b))
  have h₂ := kill_second h.symm (k := orderOf (a * b)) (by rw [← h, pow_orderOf_eq_one])
  rw [ha, hb] at h₁ h₂
  have cop : Nat.Coprime m₁ n₁ := by
    rw [Nat.coprime_iff_gcd_eq_one]
    apply Nat.eq_of_mul_eq_mul_left hd
    rw [← Nat.gcd_mul_left, ← hm₁, ← hn₁, mul_one]
  generalize orderOf (a * b) = k at *
  generalize Nat.gcd m n = d at *
  have hL : Nat.lcm m n = d * (m₁ * n₁) := by
    apply Nat.eq_of_mul_eq_mul_left hd
    rw [hprod]
    nth_rewrite 1 [hm₁]
    nth_rewrite 1 [hn₁]
    ring
  rw [hL, Nat.mul_div_cancel_left _ hd]
  have d₁ : m₁ ∣ k := by
    apply cop.dvd_of_dvd_mul_right
    apply Nat.dvd_of_mul_dvd_mul_left hd
    rw [← hm₁, mul_left_comm, ← hn₁]
    exact h₁
  have d₂ : n₁ ∣ k := by
    apply cop.symm.dvd_of_dvd_mul_right
    apply Nat.dvd_of_mul_dvd_mul_left hd
    rw [← hn₁, mul_left_comm, ← hm₁]
    exact h₂
  exact cop.mul_dvd_of_dvd_of_dvd d₁ d₂

/-- `grp.foundations.order-of-commuting-product.proof-measure-the-shared-powers`: if `(ab)ᵏ = 1` then
`aᵏ = b⁻ᵏ` lies in the common subgroup `C`, so its `c`-th power is `1`, both orders divide `kc`, and
`L / c` divides `k`. -/
theorem order_by_shared_powers (a b : G) (h : a * b = b * a) (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (ha : orderOf a = m) (hb : orderOf b = n) :
    (0 < orderOf (a * b) ∧ orderOf (a * b) ∣ Nat.lcm m n) ∧
    Nat.lcm m n / Nat.gcd m n ∣ orderOf (a * b) ∧
    (∃ C : Subgroup G, (C : Set G) = powers a ∩ powers b ∧
      Nat.card C ∣ Nat.gcd m n ∧ 0 < Nat.card C ∧
      Nat.lcm m n / Nat.card C ∣ orderOf (a * b) ∧
      Nat.lcm m n / Nat.card C = Nat.lcm m n / Nat.gcd m n * (Nat.gcd m n / Nat.card C)) ∧
    (powers a ∩ powers b = {1} → orderOf (a * b) = Nat.lcm m n) ∧
    (Nat.gcd m n = 1 → Nat.lcm m n / Nat.gcd m n = m * n ∧ Nat.lcm m n = m * n) := by
  have up := upper_bound h (ha ▸ hm) (hb ▸ hn)
  rw [ha, hb] at up
  let C : Subgroup G := powersSubgroup a ⊓ powersSubgroup b
  have hC : (C : Set G) = powers a ∩ powers b := rfl
  have carda : Nat.card (powersSubgroup a) = m := (card_powers a).trans ha
  have cardb : Nat.card (powersSubgroup b) = n := (card_powers b).trans hb
  have cm : Nat.card C ∣ m := carda ▸ Subgroup.card_dvd_of_le inf_le_left
  have cn : Nat.card C ∣ n := cardb ▸ Subgroup.card_dvd_of_le inf_le_right
  have cd : Nat.card C ∣ Nat.gcd m n := Nat.dvd_gcd cm cn
  have cpos : 0 < Nat.card C := Nat.pos_of_dvd_of_pos cm hm
  have dL : Nat.gcd m n ∣ Nat.lcm m n := (Nat.gcd_dvd_left m n).trans (Nat.dvd_lcm_left m n)
  have cL := cd.trans dL
  have part₃ : ∀ k : ℕ, (a * b) ^ k = 1 → Nat.lcm m n / Nat.card C ∣ k := by
    intro k hk
    rw [Commute.mul_pow h] at hk
    have hz : a ^ k = (b ^ k)⁻¹ := eq_inv_of_mul_eq_one_left hk
    have mem : a ^ k ∈ C := by
      refine ⟨⟨k, zpow_natCast a k⟩, ⟨-k, ?_⟩⟩
      rw [zpow_neg, zpow_natCast, hz]
    have zc : (a ^ k) ^ Nat.card C = 1 :=
      congrArg Subtype.val (pow_card_eq_one' (x := (⟨a ^ k, mem⟩ : C)))
    have da : m ∣ k * Nat.card C := by
      rw [← ha]
      exact orderOf_dvd_of_pow_eq_one (by rw [pow_mul, zc])
    have db : n ∣ k * Nat.card C := by
      rw [hz, inv_pow, inv_eq_one] at zc
      rw [← hb]
      exact orderOf_dvd_of_pow_eq_one (by rw [pow_mul, zc])
    apply Nat.dvd_of_mul_dvd_mul_right cpos
    rw [Nat.div_mul_cancel cL]
    exact Nat.lcm_dvd da db
  have main := part₃ _ (pow_orderOf_eq_one (a * b))
  have factor : Nat.lcm m n / Nat.card C =
      Nat.lcm m n / Nat.gcd m n * (Nat.gcd m n / Nat.card C) := by
    apply Nat.div_eq_of_eq_mul_left cpos
    rw [mul_assoc, Nat.div_mul_cancel cd, Nat.div_mul_cancel dL]
  refine ⟨up, ?_, ⟨C, hC, cd, cpos, main, factor⟩, ?_, ?_⟩
  · exact (Dvd.intro _ factor.symm).trans main
  · intro ht
    have one : Nat.card C = 1 := by
      have : C = ⊥ := SetLike.coe_injective (by rw [hC, ht, Subgroup.coe_bot])
      rw [this, Subgroup.card_bot]
    rw [one, Nat.div_one] at main
    exact Nat.dvd_antisymm up.2 main
  · intro hd
    have := Nat.gcd_mul_lcm m n
    rw [hd, one_mul] at this
    rw [hd, Nat.div_one]
    exact ⟨this, this⟩

/-! ### Several factors -/

/-- An element that commutes with every entry of a list moves past the product, one entry at a
time. -/
theorem move_past (c : G) (l : List G) (h : ∀ x ∈ l, c * x = x * c) : c * l.prod = l.prod * c := by
  induction l with
  | nil => rw [List.prod_nil, mul_one, one_mul]
  | cons x l ih =>
    rw [List.prod_cons, ← mul_assoc, h x List.mem_cons_self, mul_assoc,
      ih fun y hy => h y (List.mem_cons_of_mem _ hy), mul_assoc]

/-- `grp.foundations.pairwise-coprime-orders-product.proof-induct-on-the-number-of-factors`:
induction on `r ≥ 1`. The product of the first factors commutes with the last one, a prime that
divided both orders would divide two of the given ones, and the coprime theorem for two commuting
elements applies. -/
theorem order_of_pairwise_coprime_product (r : ℕ) (hr : 1 ≤ r) :
    ∀ (a : Fin r → G) (n : Fin r → ℕ), (∀ i j, a i * a j = a j * a i) →
      (∀ i, 0 < n i ∧ orderOf (a i) = n i) → (∀ i j, i ≠ j → Nat.gcd (n i) (n j) = 1) →
      orderOf (List.ofFn a).prod = ∏ i, n i := by
  induction r, hr using Nat.le_induction with
  | base =>
    intro a n _ hn _
    simpa using (hn 0).2
  | succ r _ ih =>
    intro a n comm hn cop
    have hb := ih (fun i => a i.castSucc) (fun i => n i.castSucc) (fun i j => comm _ _)
      (fun i => hn _) (fun i j hij => cop _ _ fun h => hij (Fin.castSucc_injective r h))
    have hcomm : Commute (List.ofFn fun i : Fin r => a i.castSucc).prod (a (Fin.last r)) := by
      refine (move_past _ _ ?_).symm
      intro x hx
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp hx
      exact comm _ _
    have hcop : Nat.Coprime (∏ i : Fin r, n i.castSucc) (n (Fin.last r)) := by
      refine Nat.Coprime.symm (Nat.coprime_of_dvd ?_)
      intro p hp hlast hprod
      obtain ⟨i, -, hi⟩ := hp.prime.exists_mem_finset_dvd hprod
      have := Nat.dvd_gcd hi hlast
      rw [cop _ _ (Fin.castSucc_lt_last i).ne] at this
      exact hp.one_lt.ne' (Nat.dvd_one.mp this)
    rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton,
      Fin.prod_univ_castSucc,
      hcomm.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hb, (hn _).2]; exact hcop), hb, (hn _).2]

end Arche.Lessons.GroupProofs.Foundations.ProductsOfCommutingElements

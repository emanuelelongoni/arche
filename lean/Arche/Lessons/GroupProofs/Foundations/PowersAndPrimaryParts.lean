import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic

/-!
# Powers of a power, and the factors of coprime orders of an element

Two proofs about the powers of `g ^ k` for `g` of finite order `n`, one by Bézout's identity and
one by counting, and the factorisation of an element of order `q₁ ⋯ qᵣ` into commuting elements
of the pairwise coprime orders `qᵢ`.
-/

namespace Arche.Lessons.GroupProofs.Foundations.PowersAndPrimaryParts

open Subgroup

variable {G : Type*} [Group G]

/-- The order of an integer power of an element of finite order. -/
theorem order_zpow {g : G} {n : ℕ} (hn : 0 < n) (hg : orderOf g = n) (k : ℤ) :
    orderOf (g ^ k) = n / Int.gcd n k := by
  have hf : IsOfFinOrder g := orderOf_pos_iff.mp (hg ▸ hn)
  rw [← orderOf_pow_natAbs, hf.orderOf_pow, hg]
  rfl

private theorem gcd_eq_of_div_eq {n a b : ℕ} (hn : 0 < n) (ha : a ∣ n) (hb : b ∣ n)
    (h : n / a = n / b) : a = b := by
  have h1 := Nat.div_mul_cancel ha
  have h2 := Nat.div_mul_cancel hb
  rw [h] at h1
  have hpos : 0 < n / b := Nat.div_pos (Nat.le_of_dvd hn hb) (Nat.pos_of_dvd_of_pos hb hn)
  exact Nat.eq_of_mul_eq_mul_left hpos (h1.trans h2.symm)

private theorem gcd_dvd_nat (n : ℕ) (k : ℤ) : Int.gcd n k ∣ n := by
  simpa using Int.gcd_dvd_natAbs_left (n : ℤ) k

/-- The easy inclusion: `g ^ k` is a power of `g ^ d`, where `d = gcd (n, k)`. -/
private theorem easy_inclusion (g : G) (n : ℕ) (k : ℤ) :
    zpowers (g ^ k) ≤ zpowers (g ^ (Int.gcd n k)) := by
  obtain ⟨c, hc⟩ := Int.gcd_dvd_right (n : ℤ) k
  rw [zpowers_le, mem_zpowers_iff]
  exact ⟨c, by rw [← zpow_natCast, ← zpow_mul, ← hc]⟩

/-- Atom `grp.foundations.powers-of-a-power.proof-bezout`. All four parts. Part 1: `g ^ k` is a
power of `g ^ d` because `d ∣ k`, and Bézout's identity `d = u n + v k` gives
`g ^ d = (g ^ k) ^ v`; the count is the order of `g ^ d`. Parts 2 and 3 follow by counting with
part 1, along the implications of the prose, and part 4 replaces an exponent `m` by `-m`. -/
theorem powers_of_a_power_by_bezout {g : G} {n : ℕ} (hn : 0 < n) (hg : orderOf g = n) :
    (∀ k : ℤ, zpowers (g ^ k) = zpowers (g ^ (Int.gcd n k)) ∧
      Nat.card (zpowers (g ^ k)) = n / Int.gcd n k) ∧
    (∀ j k : ℤ, (zpowers (g ^ j) = zpowers (g ^ k) ↔ Int.gcd n j = Int.gcd n k) ∧
      (Int.gcd n j = Int.gcd n k ↔ orderOf (g ^ j) = orderOf (g ^ k))) ∧
    (∀ k : ℤ, List.TFAE [Int.gcd n k = 1, orderOf (g ^ k) = n, g ∈ zpowers (g ^ k),
      zpowers (g ^ k) = zpowers g]) ∧
    (∀ x : G, zpowers x⁻¹ = zpowers x) := by
  have part1 : ∀ k : ℤ, zpowers (g ^ k) = zpowers (g ^ (Int.gcd n k)) ∧
      Nat.card (zpowers (g ^ k)) = n / Int.gcd n k := by
    intro k
    have bez : g ^ (Int.gcd n k) = (g ^ k) ^ (Int.gcdB n k) := by
      have h1 : g ^ (n : ℤ) = 1 := by rw [zpow_natCast, ← hg, pow_orderOf_eq_one]
      calc g ^ (Int.gcd n k) = g ^ ((n : ℤ) * Int.gcdA n k + k * Int.gcdB n k) := by
            rw [← Int.gcd_eq_gcd_ab, zpow_natCast]
        _ = (g ^ (n : ℤ)) ^ (Int.gcdA n k) * (g ^ k) ^ (Int.gcdB n k) := by
            rw [zpow_add, zpow_mul, zpow_mul]
        _ = (g ^ k) ^ (Int.gcdB n k) := by rw [h1, one_zpow, one_mul]
    have heq : zpowers (g ^ k) = zpowers (g ^ (Int.gcd n k)) := by
      refine le_antisymm (easy_inclusion g n k) ?_
      rw [zpowers_le, bez]
      exact zpow_mem (mem_zpowers _) _
    refine ⟨heq, ?_⟩
    have hd := gcd_dvd_nat n k
    rw [heq, Nat.card_zpowers, ← zpow_natCast, order_zpow hn hg, Int.gcd_natCast_natCast,
      Nat.gcd_eq_right hd]
  have part2 : ∀ j k : ℤ, (zpowers (g ^ j) = zpowers (g ^ k) ↔ Int.gcd n j = Int.gcd n k) ∧
      (Int.gcd n j = Int.gcd n k ↔ orderOf (g ^ j) = orderOf (g ^ k)) := by
    intro j k
    refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
    · refine gcd_eq_of_div_eq hn (gcd_dvd_nat n j) (gcd_dvd_nat n k) ?_
      rw [← (part1 j).2, ← (part1 k).2, h]
    · rw [(part1 j).1, (part1 k).1, h]
    · rw [order_zpow hn hg, order_zpow hn hg, h]
    · rw [order_zpow hn hg, order_zpow hn hg] at h
      exact gcd_eq_of_div_eq hn (gcd_dvd_nat n j) (gcd_dvd_nat n k) h
  refine ⟨part1, part2, fun k => ?_, fun x => ?_⟩
  · tfae_have 1 → 2 := fun h => by rw [order_zpow hn hg, h, Nat.div_one]
    tfae_have 2 → 1 := fun h => by
      rw [order_zpow hn hg] at h
      exact gcd_eq_of_div_eq hn (gcd_dvd_nat n k) (one_dvd n) (by rw [h, Nat.div_one])
    tfae_have 1 → 4 := fun h => by rw [(part1 k).1, h, pow_one]
    tfae_have 4 → 3 := fun h => by rw [h]; exact mem_zpowers g
    tfae_have 3 → 1 := fun h => by
      have heq : zpowers (g ^ k) = zpowers g :=
        le_antisymm (zpowers_le.mpr (zpow_mem (mem_zpowers g) k)) (zpowers_le.mpr h)
      have count := (part1 k).2
      rw [heq, Nat.card_zpowers, hg] at count
      exact gcd_eq_of_div_eq hn (gcd_dvd_nat n k) (one_dvd n) (by rw [← count, Nat.div_one])
    tfae_finish
  · ext y
    simp only [mem_zpowers_iff]
    constructor
    · rintro ⟨m, rfl⟩
      exact ⟨-m, by rw [zpow_neg, inv_zpow]⟩
    · rintro ⟨m, rfl⟩
      exact ⟨-m, by rw [zpow_neg, inv_zpow, inv_inv]⟩

/-- Atom `grp.foundations.powers-of-a-power.proof-count-the-powers`. The easy inclusion, the two
orders `n / gcd (n, k) = n / d` and `n / gcd (n, d) = n / d`, and equality of a subset of a finite
set with as many elements as the set. No Bézout identity is used. -/
theorem powers_of_a_power_by_counting {g : G} {n : ℕ} (hn : 0 < n) (hg : orderOf g = n) (k : ℤ) :
    zpowers (g ^ k) = zpowers (g ^ (Int.gcd n k)) ∧
      Nat.card (zpowers (g ^ k)) = n / Int.gcd n k ∧
      Nat.card (zpowers (g ^ (Int.gcd n k))) = n / Int.gcd n k := by
  have hd := gcd_dvd_nat n k
  have c1 : Nat.card (zpowers (g ^ k)) = n / Int.gcd n k := by
    rw [Nat.card_zpowers, order_zpow hn hg]
  have c2 : Nat.card (zpowers (g ^ (Int.gcd n k))) = n / Int.gcd n k := by
    rw [Nat.card_zpowers, ← zpow_natCast, order_zpow hn hg, Int.gcd_natCast_natCast,
      Nat.gcd_eq_right hd]
  have hpos : 0 < n / Int.gcd n k :=
    Nat.div_pos (Nat.le_of_dvd hn hd) (Nat.pos_of_dvd_of_pos hd hn)
  have hfin : (zpowers (g ^ (Int.gcd n k)) : Set G).Finite :=
    Nat.finite_of_card_ne_zero (c2 ▸ hpos.ne')
  refine ⟨SetLike.coe_injective (Set.eq_of_subset_of_ncard_le (easy_inclusion g n k) ?_ hfin),
    c1, c2⟩
  change Nat.card (zpowers (g ^ (Int.gcd n k))) ≤ Nat.card (zpowers (g ^ k))
  rw [c1, c2]

/-! ### The factors of coprime orders -/

/-- Uniqueness for two factors of coprime orders. -/
private theorem two_factors_unique {x y x' y' : G} {m n : ℕ} (cop : m.Coprime n)
    (h : Commute x y) (h' : Commute x' y') (hx : orderOf x = m) (hy : orderOf y = n)
    (hx' : orderOf x' = m) (hy' : orderOf y' = n) (e : x * y = x' * y') : x = x' ∧ y = y' := by
  obtain ⟨c, c1, c0⟩ := Nat.chineseRemainder cop 1 0
  have key : ∀ {a b : G}, Commute a b → orderOf a = m → orderOf b = n → (a * b) ^ c = a := by
    intro a b hab ha hb
    have h1 : a ^ c = a ^ 1 := pow_eq_pow_iff_modEq.mpr (ha ▸ c1)
    have h2 : b ^ c = b ^ 0 := pow_eq_pow_iff_modEq.mpr (hb ▸ c0)
    rw [hab.mul_pow, h1, h2, pow_one, pow_zero, mul_one]
  have hxx : x = x' := by rw [← key h hx hy, e, key h' hx' hy']
  exact ⟨hxx, by rw [hxx] at e; exact mul_left_cancel e⟩

/-- The order of a product of commuting elements of pairwise coprime orders. -/
private theorem order_of_product : ∀ (r : ℕ) (q : Fin r → ℕ) (x : Fin r → G),
    Pairwise (fun i j => (q i).Coprime (q j)) → (∀ i j, Commute (x i) (x j)) →
    (∀ i, orderOf (x i) = q i) → orderOf (List.ofFn x).prod = ∏ i, q i
  | 0, q, x, _, _, _ => by simp
  | r + 1, q, x, cop, comm, ord => by
    have ih := order_of_product r (fun i => q i.succ) (fun i => x i.succ)
      (fun i j hij => cop (fun h => hij (Fin.succ_injective _ h))) (fun i j => comm _ _)
      (fun i => ord _)
    have hc : Commute (x 0) (List.ofFn fun i : Fin r => x i.succ).prod := by
      refine Commute.list_prod_right _ _ fun y hy => ?_
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp hy
      exact comm _ _
    have hq : (q 0).Coprime (∏ i : Fin r, q i.succ) :=
      Nat.Coprime.prod_right fun i _ => cop (Fin.succ_ne_zero i).symm
    rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ,
      hc.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [ord, ih]; exact hq), ord, ih]

/-- Uniqueness, by peeling off the first factor and induction on their number. -/
private theorem factors_unique : ∀ (r : ℕ) (q : Fin r → ℕ) (x x' : Fin r → G),
    Pairwise (fun i j => (q i).Coprime (q j)) →
    (∀ i j, Commute (x i) (x j)) → (∀ i j, Commute (x' i) (x' j)) →
    (∀ i, orderOf (x i) = q i) → (∀ i, orderOf (x' i) = q i) →
    (List.ofFn x).prod = (List.ofFn x').prod → x = x'
  | 0, _, _, _, _, _, _, _, _, _ => Subsingleton.elim _ _
  | r + 1, q, x, x', cop, comm, comm', ord, ord', e => by
    have cop' : Pairwise (fun i j : Fin r => (q i.succ).Coprime (q j.succ)) :=
      fun i j hij => cop (fun h => hij (Fin.succ_injective _ h))
    have hc : ∀ z : Fin (r + 1) → G, (∀ i j, Commute (z i) (z j)) →
        Commute (z 0) (List.ofFn fun i : Fin r => z i.succ).prod := by
      intro z hz
      refine Commute.list_prod_right _ _ fun y hy => ?_
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp hy
      exact hz _ _
    have hq : (q 0).Coprime (∏ i : Fin r, q i.succ) :=
      Nat.Coprime.prod_right fun i _ => cop (Fin.succ_ne_zero i).symm
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons] at e
    obtain ⟨h0, htail⟩ := two_factors_unique hq (hc x comm) (hc x' comm') (ord 0)
      (order_of_product r _ _ cop' (fun i j => comm _ _) fun i => ord _) (ord' 0)
      (order_of_product r _ _ cop' (fun i j => comm' _ _) fun i => ord' _) e
    have hs := factors_unique r _ _ _ cop' (fun i j => comm _ _) (fun i j => comm' _ _)
      (fun i => ord _) (fun i => ord' _) htail
    funext i
    refine Fin.cases h0 (fun j => ?_) i
    exact congrFun hs j

private theorem prod_zpow (g : G) : ∀ (r : ℕ) (e : Fin r → ℤ),
    (List.ofFn fun i => g ^ e i).prod = g ^ ∑ i, e i
  | 0, e => by simp
  | r + 1, e => by
    rw [List.ofFn_succ, List.prod_cons, prod_zpow g r, Fin.sum_univ_succ, zpow_add]

private theorem complement_eq {r : ℕ} (q : Fin r → ℕ) (hq : ∀ i, 0 < q i) (i : Fin r) :
    (∏ j, q j) / q i = ∏ j ∈ Finset.univ.erase i, q j := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Nat.mul_div_cancel_left _ (hq i)]

/-- `x` is a tuple of pairwise commuting elements of orders `q i` with product `g`. -/
def IsFactorisation {r : ℕ} (g : G) (q : Fin r → ℕ) (x : Fin r → G) : Prop :=
  (∀ i j, Commute (x i) (x j)) ∧ g = (List.ofFn x).prod ∧ ∀ i, orderOf (x i) = q i

/-- The congruences that the exponent of the `i`-th factor has to satisfy. -/
def IsExponent {r : ℕ} (q : Fin r → ℕ) (i : Fin r) (e : ℤ) : Prop :=
  e ≡ 1 [ZMOD q i] ∧ e ≡ 0 [ZMOD ((∏ j, q j) / q i : ℕ)]

private theorem exponent_exists {r : ℕ} (q : Fin r → ℕ) (hq : ∀ i, 0 < q i)
    (cop : Pairwise fun i j => (q i).Coprime (q j)) (i : Fin r) : ∃ e, IsExponent q i e := by
  have hc : (q i).Coprime ((∏ j, q j) / q i) := by
    rw [complement_eq q hq]
    exact Nat.Coprime.prod_right fun j hj => cop (Finset.ne_of_mem_erase hj).symm
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hc
  refine ⟨v * ((∏ j, q j) / q i : ℕ), ?_, ?_⟩
  · refine (Int.modEq_iff_dvd.mpr ⟨u, ?_⟩)
    linear_combination -huv
  · exact Int.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)

private theorem powers_factorise {r : ℕ} {g : G} (q : Fin r → ℕ) (hq : ∀ i, 0 < q i)
    (cop : Pairwise fun i j => (q i).Coprime (q j)) (hg : orderOf g = ∏ i, q i)
    (e : Fin r → ℤ) (he : ∀ i, IsExponent q i (e i)) :
    IsFactorisation g q fun i => g ^ e i := by
  refine ⟨fun i j => (Commute.refl g).zpow_zpow _ _, ?_, fun i => ?_⟩
  · have hdvd : ∀ j, (q j : ℤ) ∣ (∑ i, e i) - 1 := by
      intro j
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), add_sub_right_comm]
      refine dvd_add (Int.modEq_iff_dvd.mp (he j).1.symm) (Finset.dvd_sum fun i hi => ?_)
      refine dvd_trans ?_ (Int.modEq_zero_iff_dvd.mp (he i).2)
      rw [complement_eq q hq]
      exact Int.natCast_dvd_natCast.mpr (Finset.dvd_prod_of_mem q
        (Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hi).symm, Finset.mem_univ j⟩))
    have hN : ((∏ i, q i : ℕ) : ℤ) ∣ (∑ i, e i) - 1 := by
      rw [Nat.cast_prod]
      exact Fintype.prod_dvd_of_coprime
        (fun i j hij => Nat.isCoprime_iff_coprime.mpr (cop hij)) hdvd
    have h1 : g ^ ((∑ i, e i) - 1) = 1 := orderOf_dvd_iff_zpow_eq_one.mp (hg ▸ hN)
    rw [prod_zpow]
    calc g = g ^ ((∑ i, e i) - 1) * g := by rw [h1, one_mul]
      _ = g ^ ∑ i, e i := by rw [← zpow_add_one, sub_add_cancel]
  · have hNpos : 0 < ∏ j, q j := Finset.prod_pos fun j _ => hq j
    have hmul : (∏ j, q j) / q i * q i = ∏ j, q j :=
      Nat.div_mul_cancel (Finset.dvd_prod_of_mem q (Finset.mem_univ i))
    have hcpos : 0 < (∏ j, q j) / q i := Nat.pos_of_mul_pos_right (hmul ▸ hNpos)
    obtain ⟨w, hw⟩ := Int.modEq_zero_iff_dvd.mp (he i).2
    have hone : Int.gcd (q i) w = 1 := by
      rw [← Int.isCoprime_iff_gcd_eq_one]
      obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp (he i).1
      exact ⟨t, ((∏ j, q j) / q i : ℕ), by linear_combination -ht - hw⟩
    have hgcd : Int.gcd ((∏ j, q j : ℕ) : ℤ) (e i) = (∏ j, q j) / q i := by
      conv_lhs => rw [← hmul, hw, Nat.cast_mul, Int.gcd_mul_left, hone, mul_one, Int.natAbs_natCast]
    rw [order_zpow hNpos hg, hgcd]
    exact Nat.div_eq_of_eq_mul_left hcpos (by rw [mul_comm, hmul])

private theorem general {r : ℕ} {g : G} (q : Fin r → ℕ) (hq : ∀ i, 0 < q i)
    (cop : Pairwise fun i j => (q i).Coprime (q j)) (hg : orderOf g = ∏ i, q i) :
    (∃! x : Fin r → G, IsFactorisation g q x) ∧
    (∀ x : Fin r → G, IsFactorisation g q x → ∀ i, ∀ e : ℤ, IsExponent q i e → x i = g ^ e) ∧
    (∀ i, ∃ e : ℤ, IsExponent q i e) := by
  choose e he using exponent_exists q hq cop
  have uniq : ∀ x x' : Fin r → G, IsFactorisation g q x → IsFactorisation g q x' → x = x' :=
    fun x x' hx hx' => factors_unique r q x x' cop hx.1 hx'.1 hx.2.2 hx'.2.2
      (hx.2.1.symm.trans hx'.2.1)
  refine ⟨⟨_, powers_factorise q hq cop hg e he, fun y hy =>
    uniq _ _ hy (powers_factorise q hq cop hg e he)⟩, fun x hx i f hf => ?_, fun i => ⟨e i, he i⟩⟩
  classical
  have h' := powers_factorise q hq cop hg (Function.update e i f) fun j => by
    by_cases hj : j = i
    · subst hj; simpa using hf
    · simpa [Function.update_of_ne hj] using he j
  have := congrFun (uniq _ _ hx h') i
  simpa using this

/-- Atom `grp.foundations.primary-factorisation-of-element.proof-exponents-then-peel-off-one-factor`.
For every group element `g` of order `N = q₁ ⋯ qᵣ` with the `qᵢ ≥ 1` pairwise coprime: exactly one
tuple of commuting elements of orders `qᵢ` has product `g`; its members are the powers `g ^ e` for
every integer `e` with the two congruences; such integers exist. Then the case of prime powers, and
the exponents 15, 10, 6 for `N = 30`. Exponents come from Bézout, the product is `g` because
`N ∣ e₁ + ⋯ + eᵣ - 1`, the orders are `N / gcd (N, eᵢ)`, and uniqueness is by induction on `r`,
splitting off the first factor. -/
theorem primary_factorisation :
    (∀ (r : ℕ), 1 ≤ r → ∀ (g : G) (q : Fin r → ℕ), (∀ i, 1 ≤ q i) →
      (Pairwise fun i j => (q i).Coprime (q j)) → orderOf g = ∏ i, q i →
      (∃! x : Fin r → G, IsFactorisation g q x) ∧
      (∀ x : Fin r → G, IsFactorisation g q x →
        ∀ i, ∀ e : ℤ, IsExponent q i e → x i = g ^ e) ∧
      (∀ i, ∃ e : ℤ, IsExponent q i e)) ∧
    (∀ (r : ℕ), 1 ≤ r → ∀ (g : G) (p k : Fin r → ℕ), (∀ i, (p i).Prime) →
      Function.Injective p → (∀ i, 1 ≤ k i) → orderOf g = ∏ i, p i ^ k i →
      ∃! x : Fin r → G, IsFactorisation g (fun i => p i ^ k i) x) ∧
    (IsExponent ![2, 3, 5] 0 15 ∧ IsExponent ![2, 3, 5] 1 10 ∧ IsExponent ![2, 3, 5] 2 6) := by
  refine ⟨fun r _ g q hq cop hg => general q hq cop hg, fun r _ g p k hp inj _ hg => ?_, ?_⟩
  · exact (general _ (fun i => pow_pos (hp i).pos _) (fun i j hij =>
      Nat.Coprime.pow _ _ ((Nat.coprime_primes (hp i) (hp j)).mpr fun h => hij (inj h))) hg).1
  · simp only [IsExponent, Fin.prod_univ_three]
    decide

end Arche.Lessons.GroupProofs.Foundations.PowersAndPrimaryParts

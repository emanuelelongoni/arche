import Mathlib
import Arche.Lessons.Foundations.OrderOfElement

/-! Certificates for solutions of exercises on orders of powers and on subgroup diagrams. -/

set_option maxRecDepth 20000

namespace Arche.Lessons.Sol.L1.B26

open Equiv

/-- `x.grp.foundations.order-of-power.15.solution`. -/
theorem sol15 :
    -- the claim is false, with the two witnesses
    (¬ ∀ (G : Type) [Group G] (a b : G), a * b = b * a → 0 < orderOf a → 0 < orderOf b →
        orderOf (a * b) = Nat.lcm (orderOf a) (orderOf b)) ∧
    (orderOf (Multiplicative.ofAdd (1 : ZMod 2)) = 2 ∧
      orderOf (Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2)) = 1) ∧
    (orderOf (Multiplicative.ofAdd (1 : ZMod 3)) = 3 ∧
      orderOf (Multiplicative.ofAdd (1 : ZMod 3))⁻¹ = 3 ∧
      Multiplicative.ofAdd (1 : ZMod 3) * (Multiplicative.ofAdd (1 : ZMod 3))⁻¹ = 1) ∧
    -- what the argument does prove
    (∀ (G : Type*) [Group G] (a b : G), Commute a b →
      orderOf (a * b) ∣ Nat.lcm (orderOf a) (orderOf b)) ∧
    (∀ (G : Type*) [Group G] (a b : G), Commute a b →
      (∀ x, x ∈ Subgroup.zpowers a → x ∈ Subgroup.zpowers b → x = 1) →
      orderOf (a * b) = Nat.lcm (orderOf a) (orderOf b)) := by
  have h2 : orderOf (Multiplicative.ofAdd (1 : ZMod 2)) = 2 := by
    rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
  have h3 : orderOf (Multiplicative.ofAdd (1 : ZMod 3)) = 3 := by
    rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
  have h21 : orderOf (Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2)) = 1 := by
    rw [orderOf_eq_one_iff]; decide
  refine ⟨?_, ⟨h2, h21⟩, ⟨h3, by rw [orderOf_inv, h3], mul_inv_cancel _⟩, ?_, ?_⟩
  · intro h
    have := h (Multiplicative (ZMod 2)) (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) rfl
      (by rw [h2]; norm_num) (by rw [h2]; norm_num)
    rw [h21, h2] at this
    simp at this
  · intro G _ a b h
    exact h.orderOf_mul_dvd_lcm
  · intro G _ a b h hd
    refine Nat.dvd_antisymm h.orderOf_mul_dvd_lcm (Nat.lcm_dvd ?_ ?_)
    all_goals
      have hk : a ^ orderOf (a * b) * b ^ orderOf (a * b) = 1 := by
        rw [← h.mul_pow, pow_orderOf_eq_one]
      have e : a ^ orderOf (a * b) = (b ^ orderOf (a * b))⁻¹ := eq_inv_of_mul_eq_one_left hk
      have ha : a ^ orderOf (a * b) = 1 :=
        hd _ (Subgroup.npow_mem_zpowers _ _) (e ▸ inv_mem (Subgroup.npow_mem_zpowers _ _))
    · exact orderOf_dvd_of_pow_eq_one ha
    · rw [ha, one_mul] at hk
      exact orderOf_dvd_of_pow_eq_one hk

/-- `x.grp.foundations.order-of-power.16.solution`. -/
theorem sol16 :
    (∀ (G : Type*) [Group G] (a b : G), IsOfFinOrder a → IsOfFinOrder b → Commute a b →
      orderOf (a * b) ≤ orderOf a * orderOf b) ∧
    (∃ a b : Perm (Fin 3), orderOf a = 2 ∧ orderOf b = 2 ∧ orderOf (a * b) = 3) ∧
    (∀ (G : Type*) [Group G] (a b c : G), orderOf (a * b * c) = orderOf (c * a * b) ∧
      orderOf (a * b * c) = orderOf (b * c * a)) ∧
    (∃ a b c : Perm (Fin 3), orderOf (a * b * c) = 1 ∧ orderOf (c * b * a) = 3 ∧
      orderOf (a * c * b) = 3 ∧ orderOf (b * a * c) = 3) ∧
    (∀ (G : Type*) [Group G], ¬ ∃! c : G, orderOf c = 3) := by
  have o2 : ∀ x : Perm (Fin 3), x ^ 2 = 1 → x ≠ 1 → orderOf x = 2 := fun x h h' =>
    orderOf_eq_prime h h'
  have o3 : ∀ x : Perm (Fin 3), x ^ 3 = 1 → x ≠ 1 → orderOf x = 3 := fun x h h' =>
    orderOf_eq_prime h h'
  have conj : ∀ (G : Type _) [Group G] (x y : G), orderOf (x * y) = orderOf (y * x) := by
    intro G _ x y
    have h : SemiconjBy y (x * y) (y * x) := by simp [SemiconjBy, mul_assoc]
    exact h.orderOf_eq y
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro G _ a b ha hb h
    refine orderOf_le_of_pow_eq_one (Nat.mul_pos ha.orderOf_pos hb.orderOf_pos) ?_
    rw [h.mul_pow, pow_mul, pow_orderOf_eq_one, one_pow, one_mul, mul_comm, pow_mul,
      pow_orderOf_eq_one, one_pow]
  · refine ⟨swap 0 1, swap 1 2, o2 _ (by decide) (by decide), o2 _ (by decide) (by decide),
      o3 _ (by decide) (by decide)⟩
  · intro G _ a b c
    constructor
    · rw [conj G (a * b) c, mul_assoc]
    · rw [mul_assoc a b c, conj G a (b * c)]
  · refine ⟨swap 0 1, swap 1 2, (swap 0 1 * swap 1 2)⁻¹, ?_, o3 _ (by decide) (by decide),
      o3 _ (by decide) (by decide), o3 _ (by decide) (by decide)⟩
    rw [orderOf_eq_one_iff]; decide
  · rintro G _ ⟨c, hc, hu⟩
    have h1 : c⁻¹ = c := hu _ (by simpa using hc)
    have h2 : c ^ 2 = 1 := by
      rw [pow_two]; nth_rewrite 1 [← h1]; exact inv_mul_cancel c
    have := orderOf_dvd_of_pow_eq_one h2
    rw [hc] at this
    omega

/-- `x.grp.foundations.order-of-power.17.solution`. -/
theorem sol17 :
    -- (a) the quaternion group
    ((∃ a b : QuaternionGroup 2, a * b ≠ b * a) ∧
      (∃! t : QuaternionGroup 2, orderOf t = 2) ∧
      (∀ t : QuaternionGroup 2, orderOf t = 2 → ∀ x, t * x = x * t)) ∧
    -- (b) the Klein four-group
    ((∃ a b c : Multiplicative (ZMod 2 × ZMod 2), a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        ∀ t : Multiplicative (ZMod 2 × ZMod 2), orderOf t = 2 ↔ t = a ∨ t = b ∨ t = c) ∧
      (∀ t x : Multiplicative (ZMod 2 × ZMod 2), t * x = x * t)) ∧
    -- (c)
    (∀ (G : Type*) [Group G], ¬ ∃! c : G, orderOf c = 4) ∧
    -- (d) S3
    ((∀ t : Perm (Fin 3), orderOf t = 2 ↔ t = swap 0 1 ∨ t = swap 1 2 ∨ t = swap 0 2) ∧
      (swap (0 : Fin 3) 1 ≠ swap 1 2 ∧ swap (0 : Fin 3) 1 ≠ swap 0 2 ∧
        swap (1 : Fin 3) 2 ≠ swap 0 2) ∧
      (swap (0 : Fin 3) 1 * swap 1 2 = finRotate 3 ∧
        swap (1 : Fin 3) 2 * swap 0 1 = (finRotate 3)⁻¹ ∧
        swap (0 : Fin 3) 2 * swap 0 1 = finRotate 3 ∧
        swap (0 : Fin 3) 1 * swap 0 2 = (finRotate 3)⁻¹ ∧
        finRotate 3 ≠ (finRotate 3)⁻¹) ∧
      (∀ t : Perm (Fin 3), orderOf t = 2 → ∃ x, t * x ≠ x * t)) ∧
    -- (e)
    (∀ (G : Type*) [Group G] [Finite G], Nat.card {t : G // orderOf t = 2} ≠ 2) := by
  have key : ∀ (H : Type) [Group H] [DecidableEq H] (t : H),
      orderOf t = 2 ↔ t ^ 2 = 1 ∧ t ≠ 1 := by
    intro H _ _ t
    exact orderOf_eq_prime_iff
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ⟨?_, by decide, by decide, ?_⟩, ?_⟩
  · exact ⟨QuaternionGroup.a 1, QuaternionGroup.xa 0, by decide⟩
  · have h : ∀ t : QuaternionGroup 2, (t ^ 2 = 1 ∧ t ≠ 1) ↔ t = QuaternionGroup.a 2 := by decide
    exact ⟨QuaternionGroup.a 2, (key _ _).2 ((h _).2 rfl), fun t ht => (h t).1 ((key _ _).1 ht)⟩
  · have h : ∀ t : QuaternionGroup 2, t ^ 2 = 1 ∧ t ≠ 1 → ∀ x, t * x = x * t := by decide
    exact fun t ht => h t ((key _ _).1 ht)
  · have h : ∀ t : Multiplicative (ZMod 2 × ZMod 2), (t ^ 2 = 1 ∧ t ≠ 1) ↔
        t = Multiplicative.ofAdd (1, 0) ∨ t = Multiplicative.ofAdd (0, 1) ∨
          t = Multiplicative.ofAdd (1, 1) := by decide
    exact ⟨⟨_, _, _, by decide, by decide, by decide, fun t => (key _ t).trans (h t)⟩,
      fun t x => mul_comm t x⟩
  · rintro G _ ⟨c, hc, hu⟩
    have h1 : c⁻¹ = c := hu _ (by simpa using hc)
    have h2 : c ^ 2 = 1 := by
      rw [pow_two]; nth_rewrite 1 [← h1]; exact inv_mul_cancel c
    have := Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one h2)
    omega
  · have h : ∀ t : Perm (Fin 3), (t ^ 2 = 1 ∧ t ≠ 1) ↔
        t = swap 0 1 ∨ t = swap 1 2 ∨ t = swap 0 2 := by decide
    exact fun t => (key _ t).trans (h t)
  · have h : ∀ t : Perm (Fin 3), t ^ 2 = 1 ∧ t ≠ 1 → ∃ x, t * x ≠ x * t := by decide
    exact fun t ht => h t ((key _ _).1 ht)
  · intro G _ _ h
    classical
    have := Fintype.ofFinite G
    have e : Nat.card {t : G // orderOf t = 2} =
        (Finset.univ.filter fun x : G => x ≠ 1 ∧ x ^ 2 = 1).card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1
      ext x
      simp [orderOf_eq_prime_iff, and_comm]
    by_cases he : Even (Fintype.card G)
    · have hodd := (Arche.Lessons.Foundations.OrderOfElement.inversionParity (G := G)).2.2 he
      rw [← e, h] at hodd
      exact (by decide : ¬ Odd 2) hodd
    · have : Nonempty {t : G // orderOf t = 2} := (Nat.card_pos_iff.1 (by omega)).1
      obtain ⟨t, ht⟩ := this
      apply he
      rw [even_iff_two_dvd, ← ht]
      exact orderOf_dvd_card

/-- `x.grp.foundations.order-of-power.18.solution`. -/
theorem sol18 :
    (∀ (G : Type*) [Group G] (g : G) (m n : ℕ), 1 ≤ m → 1 ≤ n → Nat.Coprime m n →
      orderOf g = m * n →
      ∃! p : G × G, p.1 ∈ Subgroup.zpowers g ∧ p.2 ∈ Subgroup.zpowers g ∧ g = p.1 * p.2 ∧
        orderOf p.1 = m ∧ orderOf p.2 = n) ∧
    (∀ (G : Type*) [Group G] (g : G), orderOf g = 12 →
      orderOf (g ^ 4) = 3 ∧ orderOf (g ^ 9) = 4 ∧ g = g ^ 4 * g ^ 9) ∧
    (∃ g : Multiplicative (ZMod 4), orderOf g = 2 * 2 ∧
      ¬ ∃ x y : Multiplicative (ZMod 4), x ∈ Subgroup.zpowers g ∧ y ∈ Subgroup.zpowers g ∧
        g = x * y ∧ orderOf x = 2 ∧ orderOf y = 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ g m n hm hn hmn hg
    have bez : (1 : ℤ) = m * Nat.gcdA m n + n * Nat.gcdB m n := by
      have := Nat.gcd_eq_gcd_ab m n
      rw [hmn] at this
      exact_mod_cast this
    set u := Nat.gcdA m n
    set v := Nat.gcdB m n
    have gmn : g ^ ((m : ℤ) * n) = 1 := by
      have h : g ^ (m * n) = 1 := hg ▸ pow_orderOf_eq_one g
      exact_mod_cast h
    have prod : g ^ (v * n) * g ^ (u * m) = g := by
      rw [← zpow_add]
      have : v * n + u * m = 1 := by rw [bez]; ring
      rw [this, zpow_one]
    have uniq : ∀ x y : G, x ∈ Subgroup.zpowers g → y ∈ Subgroup.zpowers g → g = x * y →
        orderOf x = m → orderOf y = n → x = g ^ (v * n) ∧ y = g ^ (u * m) := by
      rintro x y ⟨i, rfl⟩ ⟨j, rfl⟩ h hx hy
      have c : Commute (g ^ i) (g ^ j) := Commute.zpow_zpow_self g i j
      have xm : (g ^ i) ^ (m : ℤ) = 1 := by rw [zpow_natCast, ← hx, pow_orderOf_eq_one]
      have yn : (g ^ j) ^ (n : ℤ) = 1 := by rw [zpow_natCast, ← hy, pow_orderOf_eq_one]
      have hx' : g ^ (v * n) = g ^ i := by
        conv_lhs => rw [h]
        rw [c.mul_zpow]
        have a : (g ^ j) ^ (v * n) = 1 := by rw [mul_comm, zpow_mul, yn, one_zpow]
        have b : (g ^ i) ^ (v * n) = g ^ i := by
          have : v * n = 1 + (m : ℤ) * (-u) := by rw [bez]; ring
          rw [this, zpow_add, zpow_one, zpow_mul, xm, one_zpow, mul_one]
        rw [a, b, mul_one]
      have hy' : g ^ (u * m) = g ^ j := by
        conv_lhs => rw [h]
        rw [c.mul_zpow]
        have a : (g ^ i) ^ (u * m) = 1 := by rw [mul_comm, zpow_mul, xm, one_zpow]
        have b : (g ^ j) ^ (u * m) = g ^ j := by
          have : u * m = 1 + (n : ℤ) * (-v) := by rw [bez]; ring
          rw [this, zpow_add, zpow_one, zpow_mul, yn, one_zpow, mul_one]
        rw [a, b, one_mul]
      exact ⟨hx'.symm, hy'.symm⟩
    have d1 : orderOf (g ^ (v * n)) ∣ m := by
      apply orderOf_dvd_of_pow_eq_one
      rw [← zpow_natCast, ← zpow_mul, show v * n * m = (m * n) * v by ring, zpow_mul, gmn, one_zpow]
    have d2 : orderOf (g ^ (u * m)) ∣ n := by
      apply orderOf_dvd_of_pow_eq_one
      rw [← zpow_natCast, ← zpow_mul, show u * m * n = (m * n) * u by ring, zpow_mul, gmn, one_zpow]
    have c : Commute (g ^ (v * n)) (g ^ (u * m)) := Commute.zpow_zpow_self g _ _
    have d3 : m * n ∣ orderOf (g ^ (v * n)) * orderOf (g ^ (u * m)) := by
      have := c.orderOf_mul_dvd_mul_orderOf
      rwa [prod, hg] at this
    have e1 : orderOf (g ^ (v * n)) = m := by
      refine Nat.dvd_antisymm d1 (Nat.Coprime.dvd_of_dvd_mul_right hmn ?_)
      exact (dvd_mul_right m n).trans (d3.trans (mul_dvd_mul_left _ d2))
    have e2 : orderOf (g ^ (u * m)) = n := by
      refine Nat.dvd_antisymm d2 (Nat.Coprime.dvd_of_dvd_mul_left hmn.symm ?_)
      exact (dvd_mul_left n m).trans (d3.trans (mul_dvd_mul_right d1 _))
    refine ⟨(g ^ (v * n), g ^ (u * m)),
      ⟨⟨_, rfl⟩, ⟨_, rfl⟩, prod.symm, e1, e2⟩, ?_⟩
    rintro ⟨x, y⟩ ⟨hx, hy, h, ox, oy⟩
    obtain ⟨a, b⟩ := uniq x y hx hy h ox oy
    rw [a, b]
  · intro G _ g hg
    refine ⟨?_, ?_, ?_⟩
    · rw [orderOf_pow' g (by norm_num), hg]; rfl
    · rw [orderOf_pow' g (by norm_num), hg]; rfl
    · have : g ^ 12 = 1 := hg ▸ pow_orderOf_eq_one g
      rw [← pow_add, show 4 + 9 = 12 + 1 from rfl, pow_add, this, one_mul, pow_one]
  · refine ⟨Multiplicative.ofAdd 1, by rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one], ?_⟩
    rintro ⟨x, y, -, -, h, hx, hy⟩
    have key : ∀ x y : Multiplicative (ZMod 4), x ^ 2 = 1 → y ^ 2 = 1 →
        Multiplicative.ofAdd (1 : ZMod 4) ≠ x * y := by decide
    exact key x y (hx ▸ pow_orderOf_eq_one x) (hy ▸ pow_orderOf_eq_one y) h

/-- `x.grp.foundations.order-of-power.19.solution`. -/
theorem sol19 :
    -- (a) S3
    (∀ a b : Perm (Fin 3), orderOf a = 2 → orderOf b = 2 →
      (a = b → orderOf (a * b) = 1) ∧ (a ≠ b → orderOf (a * b) = 3)) ∧
    (∀ t : Perm (Fin 3), orderOf t = 2 ↔ t = swap 0 1 ∨ t = swap 0 2 ∨ t = swap 1 2) ∧
    ((∀ t : DihedralGroup 4, orderOf t = 2 ↔
        t = DihedralGroup.r 2 ∨ ∃ i : ZMod 4, t = DihedralGroup.sr i) ∧
      Function.Injective (DihedralGroup.sr : ZMod 4 → DihedralGroup 4) ∧
      (∀ i : ZMod 4, DihedralGroup.r (2 : ZMod 4) * DihedralGroup.sr i = DihedralGroup.sr (i - 2) ∧
        i - 2 ≠ i) ∧
      (∀ i : ZMod 4, DihedralGroup.sr i * DihedralGroup.sr (i + 1) = DihedralGroup.r 1 ∧
        DihedralGroup.sr (i + 1) * DihedralGroup.sr i = DihedralGroup.r (-1) ∧
        orderOf (DihedralGroup.sr (i + 1) * DihedralGroup.sr i) = 4)) ∧
    -- (a) the symmetries of a square
    ((∀ a b : DihedralGroup 4, orderOf a = 2 → orderOf b = 2 →
        orderOf (a * b) = 1 ∨ orderOf (a * b) = 2 ∨ orderOf (a * b) = 4) ∧
      (∀ a b : DihedralGroup 4, orderOf a = 2 → orderOf b = 2 → a = b → orderOf (a * b) = 1) ∧
      (∀ i : ZMod 4, orderOf (DihedralGroup.r (2 : ZMod 4) * DihedralGroup.sr i) = 2 ∧
        ∃ j, DihedralGroup.r (2 : ZMod 4) * DihedralGroup.sr i = DihedralGroup.sr j) ∧
      (∀ i : ZMod 4, DihedralGroup.sr i * DihedralGroup.sr (i + 2) = DihedralGroup.r (2 : ZMod 4) ∧
        orderOf (DihedralGroup.r (2 : ZMod 4)) = 2) ∧
      (∀ i : ZMod 4, orderOf (DihedralGroup.sr i * DihedralGroup.sr (i + 1)) = 4)) ∧
    -- (b), (c): every order, 0 standing for infinity, occurs
    (∀ n : ℕ, ∃ (G : Type) (_ : Group G) (a b : G),
      orderOf a = 2 ∧ orderOf b = 2 ∧ orderOf (a * b) = n) ∧
    -- (c) the explicit maps, for n ≥ 3 and on the integers
    (∀ n : ℕ, n = 0 ∨ 3 ≤ n →
      orderOf (Equiv.neg (ZMod n)) = 2 ∧ orderOf (Equiv.subLeft (1 : ZMod n)) = 2 ∧
      (∀ x : ZMod n, (Equiv.neg (ZMod n) * Equiv.subLeft (1 : ZMod n)) x = x - 1) ∧
      orderOf (Equiv.neg (ZMod n) * Equiv.subLeft (1 : ZMod n)) = n) ∧
    -- (d)
    (∀ (G : Type*) [Group G] (a b : G), orderOf a = 2 → orderOf b = 2 →
      b * a = (a * b)⁻¹ ∧ orderOf (b * a) = orderOf (a * b) ∧
      a * (a * b) * a⁻¹ = (a * b)⁻¹ ∧ (Odd (orderOf (a * b)) → IsConj a b)) := by
  have o : ∀ (H : Type) [Group H] (x : H) (p : ℕ) [Fact p.Prime], x ^ p = 1 → x ≠ 1 →
      orderOf x = p := fun H _ x p _ h h' => orderOf_eq_prime h h'
  have o4 : ∀ x : DihedralGroup 4, x ^ 4 = 1 → x ^ 2 ≠ 1 → orderOf x = 4 := fun x h h' =>
    orderOf_eq_prime_pow (p := 2) (n := 1) (by simpa using h') (by simpa using h)
  have explicit : ∀ n : ℕ, n = 0 ∨ 3 ≤ n →
      orderOf (Equiv.neg (ZMod n)) = 2 ∧ orderOf (Equiv.subLeft (1 : ZMod n)) = 2 ∧
      (∀ x : ZMod n, (Equiv.neg (ZMod n) * Equiv.subLeft (1 : ZMod n)) x = x - 1) ∧
      orderOf (Equiv.neg (ZMod n) * Equiv.subLeft (1 : ZMod n)) = n := by
    intro n hn
    have h10 : (1 : ZMod n) ≠ 0 := by
      intro h
      have : ((1 : ℕ) : ZMod n) = 0 := by simpa using h
      rw [ZMod.natCast_eq_zero_iff, Nat.dvd_one] at this
      omega
    have h2 : (2 : ZMod n) ≠ 0 := by
      intro h
      have : ((2 : ℕ) : ZMod n) = 0 := by simpa using h
      rw [ZMod.natCast_eq_zero_iff] at this
      rcases hn with rfl | hn
      · simp at this
      · have := Nat.le_of_dvd (by norm_num) this
        omega
    have ab : ∀ x : ZMod n, (Equiv.neg (ZMod n) * Equiv.subLeft (1 : ZMod n)) x = x - 1 := by
      intro x
      simp
    have pw : ∀ (k : ℕ) (x : ZMod n),
        ((Equiv.neg (ZMod n) * Equiv.subLeft (1 : ZMod n)) ^ k) x = x - k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        intro x
        rw [pow_succ, Perm.mul_apply, ab, ih]
        push_cast; ring
    have key : ∀ k : ℕ, (Equiv.neg (ZMod n) * Equiv.subLeft (1 : ZMod n)) ^ k = 1 ↔ n ∣ k := by
      intro k
      rw [← ZMod.natCast_eq_zero_iff]
      constructor
      · intro h
        have := Equiv.congr_fun h 0
        rw [pw] at this
        simpa using this
      · intro h
        ext x
        rw [pw, h]; simp
    refine ⟨?_, ?_, ab, ?_⟩
    · refine orderOf_eq_prime ?_ ?_
      · ext x; simp [pow_two]
      · intro h
        have := Equiv.congr_fun h 1
        apply h2
        have e : -(1 : ZMod n) = 1 := by simpa using this
        linear_combination -e
    · refine orderOf_eq_prime ?_ ?_
      · ext x; simp [pow_two]
      · intro h
        have := Equiv.congr_fun h 0
        apply h10
        simpa using this
    · exact Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one ((key n).2 dvd_rfl))
        ((key _).1 (pow_orderOf_eq_one _))
  refine ⟨?_, ?_, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, explicit, ?_⟩
  · intro a b ha hb
    have h : ∀ a b : Perm (Fin 3), a ^ 2 = 1 → a ≠ 1 → b ^ 2 = 1 → b ≠ 1 →
        (a = b → a * b = 1) ∧ (a ≠ b → (a * b) ^ 3 = 1 ∧ a * b ≠ 1) := by decide
    rw [orderOf_eq_prime_iff] at ha hb
    obtain ⟨h1, h2⟩ := h a b ha.1 ha.2 hb.1 hb.2
    refine ⟨fun e => by rw [h1 e, orderOf_one], fun e => ?_⟩
    exact orderOf_eq_prime (h2 e).1 (h2 e).2
  · intro t
    have h : ∀ t : Perm (Fin 3), (t ^ 2 = 1 ∧ t ≠ 1) ↔
        t = swap 0 1 ∨ t = swap 0 2 ∨ t = swap 1 2 := by decide
    rw [orderOf_eq_prime_iff]; exact h t
  · intro t
    have h : ∀ t : DihedralGroup 4, (t ^ 2 = 1 ∧ t ≠ 1) ↔
        t = DihedralGroup.r 2 ∨ ∃ i : ZMod 4, t = DihedralGroup.sr i := by decide
    rw [orderOf_eq_prime_iff]; exact h t
  · intro i j h
    exact DihedralGroup.sr.inj h
  · intro i
    have h : ∀ i : ZMod 4, i - 2 ≠ i := by decide
    exact ⟨DihedralGroup.r_mul_sr _ _, h i⟩
  · intro i
    have h : ∀ i : ZMod 4, DihedralGroup.sr i * DihedralGroup.sr (i + 1) = DihedralGroup.r 1 ∧
        DihedralGroup.sr (i + 1) * DihedralGroup.sr i = DihedralGroup.r (-1) ∧
        (DihedralGroup.sr (i + 1) * DihedralGroup.sr i) ^ 4 = 1 ∧
        (DihedralGroup.sr (i + 1) * DihedralGroup.sr i) ^ 2 ≠ 1 := by decide
    exact ⟨(h i).1, (h i).2.1, o4 _ (h i).2.2.1 (h i).2.2.2⟩
  · intro a b ha hb
    have h : ∀ a b : DihedralGroup 4, a ^ 2 = 1 → b ^ 2 = 1 →
        a * b = 1 ∨ ((a * b) ^ 2 = 1 ∧ a * b ≠ 1) ∨ ((a * b) ^ 4 = 1 ∧ (a * b) ^ 2 ≠ 1) := by
      decide
    rcases h a b (ha ▸ pow_orderOf_eq_one a) (hb ▸ pow_orderOf_eq_one b) with h | h | h
    · exact Or.inl (by rw [h, orderOf_one])
    · exact Or.inr (Or.inl (orderOf_eq_prime h.1 h.2))
    · exact Or.inr (Or.inr (o4 _ h.1 h.2))
  · rintro a b ha - rfl
    rw [← pow_two, ← ha, pow_orderOf_eq_one, orderOf_one]
  · intro i
    have h : ∀ i : ZMod 4, (DihedralGroup.r (2 : ZMod 4) * DihedralGroup.sr i) ^ 2 = 1 ∧
        DihedralGroup.r (2 : ZMod 4) * DihedralGroup.sr i ≠ 1 := by decide
    exact ⟨orderOf_eq_prime (h i).1 (h i).2, _, DihedralGroup.r_mul_sr _ _⟩
  · intro i
    have h : ∀ i : ZMod 4, DihedralGroup.sr i * DihedralGroup.sr (i + 2) =
        DihedralGroup.r (2 : ZMod 4) := by decide
    exact ⟨h i, orderOf_eq_prime (by decide) (by decide)⟩
  · intro i
    have h : ∀ i : ZMod 4, (DihedralGroup.sr i * DihedralGroup.sr (i + 1)) ^ 4 = 1 ∧
        (DihedralGroup.sr i * DihedralGroup.sr (i + 1)) ^ 2 ≠ 1 := by decide
    exact o4 _ (h i).1 (h i).2
  · intro n
    have refl : ∀ i : ZMod n, orderOf (DihedralGroup.sr i) = 2 := fun i =>
      DihedralGroup.orderOf_sr i
    refine ⟨DihedralGroup n, inferInstance, DihedralGroup.sr 0, DihedralGroup.sr 1,
      refl 0, refl 1, ?_⟩
    rw [DihedralGroup.sr_mul_sr, sub_zero, DihedralGroup.orderOf_r_one]
  · intro G _ a b ha hb
    have a2 : a * a = 1 := by rw [← pow_two, ← ha, pow_orderOf_eq_one]
    have b2 : b * b = 1 := by rw [← pow_two, ← hb, pow_orderOf_eq_one]
    have ai : a⁻¹ = a := inv_eq_of_mul_eq_one_left a2
    have bi : b⁻¹ = b := inv_eq_of_mul_eq_one_left b2
    have e : b * a = (a * b)⁻¹ := by rw [mul_inv_rev, ai, bi]
    have c : a * (a * b) * a⁻¹ = (a * b)⁻¹ := by
      rw [← e, ← mul_assoc a a b, a2, one_mul, ai]
    refine ⟨e, by rw [e, orderOf_inv], c, ?_⟩
    rintro ⟨k, hk⟩
    set r := a * b with hr
    have cp : ∀ j : ℕ, a * r ^ j = (r ^ j)⁻¹ * a := by
      intro j
      have h := conj_pow (a := a) (b := r) (i := j)
      rw [c, inv_pow] at h
      rw [h, inv_mul_cancel_right]
    have h1 : (r ^ (k + 1))⁻¹ * a * r ^ (k + 1) = (r ^ (2 * (k + 1)))⁻¹ * a := by
      rw [mul_assoc, cp, ← mul_assoc, ← mul_inv_rev, ← pow_add, two_mul]
    have h2 : r ^ (2 * (k + 1)) = r := by
      rw [show 2 * (k + 1) = orderOf r + 1 by omega, pow_succ, pow_orderOf_eq_one, one_mul]
    have h3 : r⁻¹ * a = b := by rw [hr, mul_inv_rev, ai, bi, mul_assoc, a2, mul_one]
    refine isConj_iff.2 ⟨(r ^ (k + 1))⁻¹, ?_⟩
    rw [inv_inv, h1, h2, h3]

/-- `x.grp.foundations.subgroup-lattice.01.solution`. -/
theorem lat01 :
    let S : ℕ → AddSubgroup (ZMod 12) := fun k => AddSubgroup.zmultiples (k : ZMod 12);
    -- (a) the list, the orders and the diagram
    (∀ H : AddSubgroup (ZMod 12), H = S 0 ∨ H = S 6 ∨ H = S 4 ∨ H = S 3 ∨ H = S 2 ∨ H = ⊤) ∧
    (S 0 = ⊥ ∧ S 1 = ⊤) ∧
    (Nat.card (S 0) = 1 ∧ Nat.card (S 6) = 2 ∧ Nat.card (S 4) = 3 ∧ Nat.card (S 3) = 4 ∧
      Nat.card (S 2) = 6 ∧ Nat.card (S 1) = 12) ∧
    (∀ a ∈ ({1, 2, 3, 4, 6, 12} : Finset ℕ), ∀ b ∈ ({1, 2, 3, 4, 6, 12} : Finset ℕ),
      (S a ≤ S b ↔ b ∣ a)) ∧
    -- (b)
    (S 8 ⊓ S 6 = ⊥ ∧ S 8 ⊔ S 6 = S 2 ∧ S 3 ⊔ S 4 = ⊤ ∧ S 2 ⊓ S 3 = S 6) ∧
    -- (c)
    (∀ H : AddSubgroup (ZMod 12), IsCoatom H ↔ H = S 2 ∨ H = S 3) ∧
    (∀ H : AddSubgroup (ZMod 12), IsAtom H ↔ H = S 4 ∨ H = S 6) := by
  intro S
  have mem : ∀ (k x : ZMod 12), x ∈ AddSubgroup.zmultiples k ↔ ∃ j : ZMod 12, j * k = x := by
    intro k x
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨(j : ZMod 12), by simp⟩
    · rintro ⟨j, rfl⟩
      exact ⟨(j.val : ℤ), by simp⟩
  have le : ∀ a b : ℕ, S a ≤ S b ↔ ∃ j : ZMod 12, j * (b : ZMod 12) = (a : ZMod 12) := by
    intro a b
    rw [← mem]
    exact AddSubgroup.zmultiples_le
  have eq : ∀ (a b : ℕ), (∃ j : ZMod 12, j * (b : ZMod 12) = (a : ZMod 12)) →
      (∃ j : ZMod 12, j * (a : ZMod 12) = (b : ZMod 12)) → S a = S b := fun a b h h' =>
    le_antisymm ((le a b).2 h) ((le b a).2 h')
  have list : ∀ H : AddSubgroup (ZMod 12),
      H = S 0 ∨ H = S 6 ∨ H = S 4 ∨ H = S 3 ∨ H = S 2 ∨ H = S 1 := by
    intro H
    obtain ⟨g, hg⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq H).1 inferInstance
    have key : ∀ g : ZMod 12, ∃ d ∈ ({0, 6, 4, 3, 2, 1} : Finset ℕ),
        (∃ j : ZMod 12, j * (d : ZMod 12) = g) ∧ (∃ j : ZMod 12, j * g = (d : ZMod 12)) := by
      decide
    obtain ⟨d, hd, h1, h2⟩ := key g
    have e : H = S d := by
      rw [← hg]
      exact le_antisymm (AddSubgroup.zmultiples_le.2 ((mem _ _).2 h1))
        (AddSubgroup.zmultiples_le.2 ((mem _ _).2 h2))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [e]
  have s0 : S 0 = ⊥ := by
    change AddSubgroup.zmultiples ((0 : ℕ) : ZMod 12) = ⊥
    rw [Nat.cast_zero, AddSubgroup.zmultiples_zero_eq_bot]
  have s1 : S 1 = ⊤ := by
    rw [eq_top_iff]
    intro x _
    exact (mem _ _).2 ⟨x, by simp⟩
  have card : ∀ (k n : ℕ), addOrderOf (k : ZMod 12) = n → Nat.card (S k) = n := fun k n h =>
    (Nat.card_zmultiples _).trans h
  have ord : ∀ k : ℕ, k ≠ 0 → addOrderOf (k : ZMod 12) = 12 / Nat.gcd 12 k := fun k hk =>
    ZMod.addOrderOf_coe k (by norm_num)
  have incl : ∀ a ∈ ({1, 2, 3, 4, 6, 12} : Finset ℕ), ∀ b ∈ ({1, 2, 3, 4, 6, 12} : Finset ℕ),
      (S a ≤ S b ↔ b ∣ a) := by
    intro a ha b hb
    rw [le]
    have h : ∀ a ∈ ({1, 2, 3, 4, 6, 12} : Finset ℕ), ∀ b ∈ ({1, 2, 3, 4, 6, 12} : Finset ℕ),
        ((∃ j : ZMod 12, j * (b : ZMod 12) = (a : ZMod 12)) ↔ b ∣ a) := by decide
    exact h a ha b hb
  have e82 : S 8 = S 4 := eq 8 4 (by decide) (by decide)
  have i46 : S 4 ⊓ S 6 = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨h4, h6⟩
    have h : ∀ x : ZMod 12, (∃ j : ZMod 12, j * ((4 : ℕ) : ZMod 12) = x) →
        (∃ j : ZMod 12, j * ((6 : ℕ) : ZMod 12) = x) → x = 0 := by decide
    exact (AddSubgroup.mem_bot).2 (h x ((mem _ _).1 h4) ((mem _ _).1 h6))
  have le' : ∀ a b : ℕ, (∃ j : ZMod 12, j * (b : ZMod 12) = (a : ZMod 12)) → S a ≤ S b :=
    fun a b h => (le a b).2 h
  have gen : ∀ k : ℕ, (k : ZMod 12) ∈ S k := fun k => AddSubgroup.mem_zmultiples _
  have j46 : S 4 ⊔ S 6 = S 2 := by
    refine le_antisymm (sup_le (le' 4 2 (by decide)) (le' 6 2 (by decide))) ?_
    refine AddSubgroup.zmultiples_le.2 ?_
    have h := sub_mem (le_sup_right (a := S 4) (gen 6)) (le_sup_left (b := S 6) (gen 4))
    have e : ((6 : ℕ) : ZMod 12) - ((4 : ℕ) : ZMod 12) = ((2 : ℕ) : ZMod 12) := by decide
    rwa [e] at h
  have j34 : S 3 ⊔ S 4 = ⊤ := by
    rw [← s1]
    refine le_antisymm (by rw [s1]; exact le_top) (AddSubgroup.zmultiples_le.2 ?_)
    have h := sub_mem (le_sup_right (a := S 3) (gen 4)) (le_sup_left (b := S 4) (gen 3))
    have e : ((4 : ℕ) : ZMod 12) - ((3 : ℕ) : ZMod 12) = ((1 : ℕ) : ZMod 12) := by decide
    rwa [e] at h
  have i23 : S 2 ⊓ S 3 = S 6 := by
    refine le_antisymm ?_ (le_inf (le' 6 2 (by decide)) (le' 6 3 (by decide)))
    rintro x ⟨h2, h3⟩
    have h : ∀ x : ZMod 12, (∃ j : ZMod 12, j * ((2 : ℕ) : ZMod 12) = x) →
        (∃ j : ZMod 12, j * ((3 : ℕ) : ZMod 12) = x) →
        ∃ j : ZMod 12, j * ((6 : ℕ) : ZMod 12) = x := by decide
    exact (mem _ _).2 (h x ((mem _ _).1 h2) ((mem _ _).1 h3))
  have I : ∀ a b : ℕ, a ∈ ({1, 2, 3, 4, 6, 12} : Finset ℕ) → b ∈ ({1, 2, 3, 4, 6, 12} : Finset ℕ) →
      (S a ≤ S b ↔ b ∣ a) := fun a b ha hb => incl a ha b hb
  have s12 : S 0 = S 12 := eq 0 12 (by decide) (by decide)
  have list' : ∀ H : AddSubgroup (ZMod 12), ∃ d ∈ ({12, 6, 4, 3, 2, 1} : Finset ℕ), H = S d := by
    intro H
    rcases list H with h | h | h | h | h | h
    · exact ⟨12, by decide, h.trans s12⟩
    · exact ⟨6, by decide, h⟩
    · exact ⟨4, by decide, h⟩
    · exact ⟨3, by decide, h⟩
    · exact ⟨2, by decide, h⟩
    · exact ⟨1, by decide, h⟩
  have sub : ∀ d ∈ ({12, 6, 4, 3, 2, 1} : Finset ℕ), d ∈ ({1, 2, 3, 4, 6, 12} : Finset ℕ) := by
    decide
  have top : S 1 = ⊤ := s1
  have bot : S 12 = ⊥ := s12 ▸ s0
  have coat : ∀ c ∈ ({2, 3} : Finset ℕ), IsCoatom (S c) := by
    intro c hc
    have h : ∀ c ∈ ({2, 3} : Finset ℕ), c ∈ ({1, 2, 3, 4, 6, 12} : Finset ℕ) ∧ ¬ (c ∣ 1) ∧
        ∀ d ∈ ({12, 6, 4, 3, 2, 1} : Finset ℕ), d ∣ c → ¬ (c ∣ d) → d = 1 := by decide
    obtain ⟨hc', h1, h2⟩ := h c hc
    refine ⟨fun e => h1 ((I 1 c (by decide) hc').1 (e ▸ le_top)), fun K hK => ?_⟩
    obtain ⟨d, hd, rfl⟩ := list' K
    have a := (I c d hc' (sub d hd)).1 hK.le
    have b : ¬ c ∣ d := fun x => hK.not_ge ((I d c (sub d hd) hc').2 x)
    rw [h2 d hd a b, top]
  have atm : ∀ c ∈ ({4, 6} : Finset ℕ), IsAtom (S c) := by
    intro c hc
    have h : ∀ c ∈ ({4, 6} : Finset ℕ), c ∈ ({1, 2, 3, 4, 6, 12} : Finset ℕ) ∧ ¬ (12 ∣ c) ∧
        ∀ d ∈ ({12, 6, 4, 3, 2, 1} : Finset ℕ), c ∣ d → ¬ (d ∣ c) → d = 12 := by decide
    obtain ⟨hc', h1, h2⟩ := h c hc
    refine ⟨fun e => h1 ((I c 12 hc' (by decide)).1 (e ▸ bot_le)), fun K hK => ?_⟩
    obtain ⟨d, hd, rfl⟩ := list' K
    have a := (I d c (sub d hd) hc').1 hK.le
    have b : ¬ d ∣ c := fun x => hK.not_ge ((I c d hc' (sub d hd)).2 x)
    rw [h2 d hd a b, bot]
  refine ⟨?_, ⟨s0, s1⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, incl, ?_, ?_, ?_⟩
  · intro H
    rw [← s1]; exact list H
  · exact card 0 1 (by rw [Nat.cast_zero, addOrderOf_zero])
  · exact card 6 2 (by rw [ord 6 (by norm_num)]; rfl)
  · exact card 4 3 (by rw [ord 4 (by norm_num)]; rfl)
  · exact card 3 4 (by rw [ord 3 (by norm_num)]; rfl)
  · exact card 2 6 (by rw [ord 2 (by norm_num)]; rfl)
  · exact card 1 12 (by rw [ord 1 (by norm_num)]; rfl)
  · rw [e82]; exact ⟨i46, j46, j34, i23⟩
  · intro H
    constructor
    · intro hH
      obtain ⟨d, hd, rfl⟩ := list' H
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
      · have := hH.2 (S 2) (bot ▸ (atm 6 (by decide)).1.bot_lt.trans_le (le' 6 2 (by decide)))
        exact absurd this (coat 2 (by decide)).1
      · have := hH.2 (S 2) (lt_of_le_not_ge (le' 6 2 (by decide))
          (fun x => by have := (I 2 6 (by decide) (by decide)).1 x; omega))
        exact absurd this (coat 2 (by decide)).1
      · have := hH.2 (S 2) (lt_of_le_not_ge (le' 4 2 (by decide))
          (fun x => by have := (I 2 4 (by decide) (by decide)).1 x; omega))
        exact absurd this (coat 2 (by decide)).1
      · exact Or.inr rfl
      · exact Or.inl rfl
      · exact absurd top hH.1
    · rintro (rfl | rfl)
      · exact coat 2 (by decide)
      · exact coat 3 (by decide)
  · intro H
    constructor
    · intro hH
      obtain ⟨d, hd, rfl⟩ := list' H
      have no : ∀ c ∈ ({4, 6} : Finset ℕ), S c < S d → False := fun c hc h =>
        (atm c hc).1 (hH.2 _ h)
      have lt : ∀ c ∈ ({4, 6} : Finset ℕ), c ∈ ({1, 2, 3, 4, 6, 12} : Finset ℕ) →
          d ∣ c → ¬ c ∣ d → False := by
        intro c hc hc' h1 h2
        exact no c hc (lt_of_le_not_ge ((I c d hc' (sub d hd)).2 h1)
          (fun x => h2 ((I d c (sub d hd) hc').1 x)))
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd bot hH.1
      · exact Or.inr rfl
      · exact Or.inl rfl
      · exact (lt 6 (by decide) (by decide) (by decide) (by decide)).elim
      · exact (lt 4 (by decide) (by decide) (by decide) (by decide)).elim
      · exact (lt 4 (by decide) (by decide) (by decide) (by decide)).elim
    · rintro (rfl | rfl)
      · exact atm 4 (by decide)
      · exact atm 6 (by decide)

/-- Every subgroup of a finite group is one of the listed finite sets, if every closed set is. -/
theorem classify {G : Type} [Group G] [Fintype G] [DecidableEq G] (L : List (Finset G))
    (h : ∀ S : Finset G, (1 : G) ∈ S → (∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) → S ∈ L)
    (H : Subgroup G) : ∃ S ∈ L, ∀ x, x ∈ H ↔ x ∈ S := by
  classical
  refine ⟨Finset.univ.filter (· ∈ H), h _ ?_ ?_, fun x => by simp⟩
  · simp [H.one_mem]
  · intro a ha b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb ⊢
    exact H.mul_mem ha hb

/-- A subgroup given by a finite set closed under products. -/
def ofF {G : Type} [Group G] [Finite G] [DecidableEq G] (S : Finset G)
    (h : (1 : G) ∈ S ∧ ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) : Subgroup G :=
  subgroupOfIdempotent (S : Set G) ⟨1, h.1⟩ (by
    refine Set.Subset.antisymm ?_ ?_
    · rintro x ⟨a, ha, b, hb, rfl⟩
      exact h.2 a ha b hb
    · intro x hx
      exact ⟨1, h.1, x, hx, one_mul x⟩)

theorem mem_ofF {G : Type} [Group G] [Finite G] [DecidableEq G] (S : Finset G)
    (h : (1 : G) ∈ S ∧ ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) (x : G) : x ∈ ofF S h ↔ x ∈ S := Iff.rfl

/-- Maximal and minimal subgroups read off a complete list of finite sets. -/
theorem coatom_iff {G : Type} [Group G] [Fintype G] [DecidableEq G] (L : List (Finset G))
    (all : ∀ H : Subgroup G, ∃ S ∈ L, ∀ x, x ∈ H ↔ x ∈ S)
    (real : ∀ S ∈ L, ∃ H : Subgroup G, ∀ x, x ∈ H ↔ x ∈ S)
    (H : Subgroup G) (S : Finset G) (hS : ∀ x, x ∈ H ↔ x ∈ S) :
    (IsCoatom H ↔ S ≠ Finset.univ ∧ ∀ T ∈ L, S ⊆ T → ¬T ⊆ S → T = Finset.univ) ∧
    (IsAtom H ↔ S ≠ {1} ∧ ∀ T ∈ L, T ⊆ S → ¬S ⊆ T → T = {1}) := by
  have le : ∀ (A B : Subgroup G) (S T : Finset G), (∀ x, x ∈ A ↔ x ∈ S) →
      (∀ x, x ∈ B ↔ x ∈ T) → (A ≤ B ↔ S ⊆ T) := by
    intro A B S T hA hB
    constructor
    · intro h x hx
      exact (hB x).1 (h ((hA x).2 hx))
    · intro h x hx
      exact (hB x).2 (h ((hA x).1 hx))
    
  have lt : ∀ (A B : Subgroup G) (S T : Finset G), (∀ x, x ∈ A ↔ x ∈ S) →
      (∀ x, x ∈ B ↔ x ∈ T) → (A < B ↔ S ⊆ T ∧ ¬T ⊆ S) := by
    intro A B S T hA hB
    rw [lt_iff_le_not_ge, le A B S T hA hB, le B A T S hB hA]
  have top : ∀ (A : Subgroup G) (S : Finset G), (∀ x, x ∈ A ↔ x ∈ S) → (A = ⊤ ↔ S = Finset.univ) := by
    intro A S hA
    rw [Subgroup.eq_top_iff', Finset.eq_univ_iff_forall]
    exact forall_congr' hA
  have bot : ∀ (A : Subgroup G) (S : Finset G), (∀ x, x ∈ A ↔ x ∈ S) → (A = ⊥ ↔ S = {1}) := by
    intro A S hA
    rw [Finset.ext_iff, SetLike.ext_iff]
    exact forall_congr' fun x => by rw [hA, Subgroup.mem_bot, Finset.mem_singleton]
  constructor
  · constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun e => h1 ((top H S hS).2 e), fun T hT hlt => ?_⟩
      obtain ⟨K, hK⟩ := real T hT
      intro n
      exact (top K T hK).1 (h2 K ((lt H K S T hS hK).2 ⟨hlt, n⟩))
    · rintro ⟨h1, h2⟩
      refine ⟨fun e => h1 ((top H S hS).1 e), fun K hK => ?_⟩
      obtain ⟨T, hT, hKT⟩ := all K
      have q := (lt H K S T hS hKT).1 hK
      exact (top K T hKT).2 (h2 T hT q.1 q.2)
  · constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun e => h1 ((bot H S hS).2 e), fun T hT hlt => ?_⟩
      obtain ⟨K, hK⟩ := real T hT
      intro n
      exact (bot K T hK).1 (h2 K ((lt K H T S hK hS).2 ⟨hlt, n⟩))
    · rintro ⟨h1, h2⟩
      refine ⟨fun e => h1 ((bot H S hS).1 e), fun K hK => ?_⟩
      obtain ⟨T, hT, hKT⟩ := all K
      have q := (lt K H T S hKT hS).1 hK
      exact (bot K T hKT).2 (h2 T hT q.1 q.2)

/-- `x.grp.foundations.subgroup-lattice.02.solution`. -/
theorem lat02 :
    let t12 : Perm (Fin 3) := swap 0 1;
    let t13 : Perm (Fin 3) := swap 0 2;
    let t23 : Perm (Fin 3) := swap 1 2;
    let c : Perm (Fin 3) := swap 0 1 * swap 1 2;
    let A := Subgroup.zpowers t12;
    let B := Subgroup.zpowers t13;
    let C := Subgroup.zpowers t23;
    let D := Subgroup.zpowers c;
    (∀ H : Subgroup (Perm (Fin 3)), H = ⊥ ∨ H = A ∨ H = B ∨ H = C ∨ H = D ∨ H = ⊤) ∧
    [⊥, A, B, C, D, ⊤].Nodup ∧
    (¬A ≤ B ∧ ¬A ≤ C ∧ ¬A ≤ D ∧ ¬B ≤ A ∧ ¬B ≤ C ∧ ¬B ≤ D ∧ ¬C ≤ A ∧ ¬C ≤ B ∧ ¬C ≤ D ∧
      ¬D ≤ A ∧ ¬D ≤ B ∧ ¬D ≤ C) ∧
    (A ⊔ B = ⊤ ∧ A ⊔ D = ⊤ ∧ A ⊓ D = ⊥) ∧
    (∀ H : Subgroup (Perm (Fin 3)), IsCoatom H ↔ H = A ∨ H = B ∨ H = C ∨ H = D) ∧
    (∀ H : Subgroup (Perm (Fin 3)), IsAtom H ↔ H = A ∨ H = B ∨ H = C ∨ H = D) := by
  intro t12 t13 t23 c A B C D
  set L : List (Finset (Perm (Fin 3))) :=
    [{1}, {1, t12}, {1, t13}, {1, t23}, {1, c, c * c}, Finset.univ] with hL
  have closed : ∀ S : Finset (Perm (Fin 3)), (1 : Perm (Fin 3)) ∈ S →
      (∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) → S ∈ L := by
    rw [hL]; decide +kernel
  have mz : ∀ (g : Perm (Fin 3)) (S : Finset (Perm (Fin 3))),
      (∀ x, x ∈ S ↔ ∃ n ∈ Finset.range 6, g ^ n = x) → g ^ 6 = 1 →
      ∀ x, x ∈ Subgroup.zpowers g ↔ x ∈ S := by
    intro g S h h6 x
    have fin : IsOfFinOrder g := isOfFinOrder_of_finite g
    rw [← fin.mem_powers_iff_mem_zpowers, h]
    constructor
    · rintro ⟨n, rfl⟩
      refine ⟨n % 6, Finset.mem_range.2 (Nat.mod_lt _ (by norm_num)), ?_⟩
      exact (pow_eq_pow_mod n h6).symm
    · rintro ⟨n, -, rfl⟩
      exact ⟨n, rfl⟩
  have hA : ∀ x, x ∈ A ↔ x ∈ ({1, t12} : Finset _) := mz _ _ (by decide) (by decide)
  have hB : ∀ x, x ∈ B ↔ x ∈ ({1, t13} : Finset _) := mz _ _ (by decide) (by decide)
  have hC : ∀ x, x ∈ C ↔ x ∈ ({1, t23} : Finset _) := mz _ _ (by decide) (by decide)
  have hD : ∀ x, x ∈ D ↔ x ∈ ({1, c, c * c} : Finset _) := mz _ _ (by decide) (by decide)
  have hbot : ∀ x, x ∈ (⊥ : Subgroup (Perm (Fin 3))) ↔ x ∈ ({1} : Finset _) := by simp
  have htop : ∀ x, x ∈ (⊤ : Subgroup (Perm (Fin 3))) ↔ x ∈ (Finset.univ : Finset (Perm (Fin 3))) := by
    simp
  have ext : ∀ (H K : Subgroup (Perm (Fin 3))) (S : Finset (Perm (Fin 3))),
      (∀ x, x ∈ H ↔ x ∈ S) → (∀ x, x ∈ K ↔ x ∈ S) → H = K := fun H K S h k =>
    SetLike.ext fun x => (h x).trans (k x).symm
  have all : ∀ H : Subgroup (Perm (Fin 3)), ∃ S ∈ L, ∀ x, x ∈ H ↔ x ∈ S :=
    classify L closed
  have list : ∀ H : Subgroup (Perm (Fin 3)), H = ⊥ ∨ H = A ∨ H = B ∨ H = C ∨ H = D ∨ H = ⊤ := by
    intro H
    obtain ⟨S, hS, h⟩ := all H
    simp only [hL, List.mem_cons, List.not_mem_nil, or_false] at hS
    rcases hS with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (ext _ _ _ h hbot)
    · exact Or.inr (Or.inl (ext _ _ _ h hA))
    · exact Or.inr (Or.inr (Or.inl (ext _ _ _ h hB)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (ext _ _ _ h hC))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ext _ _ _ h hD)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (ext _ _ _ h htop)))))
  have real : ∀ S ∈ L, ∃ H : Subgroup (Perm (Fin 3)), ∀ x, x ∈ H ↔ x ∈ S := by
    intro S hS
    simp only [hL, List.mem_cons, List.not_mem_nil, or_false] at hS
    rcases hS with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [⟨⊥, hbot⟩, ⟨A, hA⟩, ⟨B, hB⟩, ⟨C, hC⟩, ⟨D, hD⟩, ⟨⊤, htop⟩]
  have nle : ∀ (H K : Subgroup (Perm (Fin 3))) (S T : Finset (Perm (Fin 3))),
      (∀ x, x ∈ H ↔ x ∈ S) → (∀ x, x ∈ K ↔ x ∈ T) → ¬ S ⊆ T → ¬ H ≤ K := by
    intro H K S T h k n le
    exact n fun x hx => (k x).1 (le ((h x).2 hx))
  have ne : ∀ (H K : Subgroup (Perm (Fin 3))) (S T : Finset (Perm (Fin 3))),
      (∀ x, x ∈ H ↔ x ∈ S) → (∀ x, x ∈ K ↔ x ∈ T) → S ≠ T → H ≠ K := by
    intro H K S T h k n e
    exact n (Finset.ext fun x => by rw [← h, ← k, e])
  have mx : ∀ (H : Subgroup (Perm (Fin 3))) (S : Finset (Perm (Fin 3))),
      (∀ x, x ∈ H ↔ x ∈ S) → S ∈ [({1, t12} : Finset _), {1, t13}, {1, t23}, {1, c, c * c}] →
      IsCoatom H ∧ IsAtom H := by
    intro H S h hS
    have key : ∀ S ∈ [({1, t12} : Finset (Perm (Fin 3))), {1, t13}, {1, t23}, {1, c, c * c}],
        (S ≠ Finset.univ ∧ ∀ T ∈ L, S ⊆ T → ¬T ⊆ S → T = Finset.univ) ∧
        (S ≠ {1} ∧ ∀ T ∈ L, T ⊆ S → ¬S ⊆ T → T = {1}) := by
      intro S hS
      rw [hL]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
      rcases hS with rfl | rfl | rfl | rfl <;>
        exact ⟨⟨by decide, by decide +kernel⟩, ⟨by decide, by decide +kernel⟩⟩
    have k := coatom_iff L all real H S h
    exact ⟨k.1.2 (key S hS).1, k.2.2 (key S hS).2⟩
  have ma := mx A _ hA (by simp)
  have mb := mx B _ hB (by simp)
  have mc := mx C _ hC (by simp)
  have md := mx D _ hD (by simp)
  have AB : ¬ A ≤ B := nle _ _ _ _ hA hB (by decide)
  have AD : ¬ A ≤ D := nle _ _ _ _ hA hD (by decide)
  refine ⟨list, ?_, ⟨AB, nle _ _ _ _ hA hC (by decide), AD, nle _ _ _ _ hB hA (by decide),
    nle _ _ _ _ hB hC (by decide), nle _ _ _ _ hB hD (by decide), nle _ _ _ _ hC hA (by decide),
    nle _ _ _ _ hC hB (by decide), nle _ _ _ _ hC hD (by decide), nle _ _ _ _ hD hA (by decide),
    nle _ _ _ _ hD hB (by decide), nle _ _ _ _ hD hC (by decide)⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true, not_false_eq_true]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    exacts [ne _ _ _ _ hbot hA (by decide), ne _ _ _ _ hbot hB (by decide),
      ne _ _ _ _ hbot hC (by decide), ne _ _ _ _ hbot hD (by decide),
      ne _ _ _ _ hbot htop (by decide), ne _ _ _ _ hA hB (by decide),
      ne _ _ _ _ hA hC (by decide), ne _ _ _ _ hA hD (by decide),
      ne _ _ _ _ hA htop (by decide), ne _ _ _ _ hB hC (by decide),
      ne _ _ _ _ hB hD (by decide), ne _ _ _ _ hB htop (by decide),
      ne _ _ _ _ hC hD (by decide), ne _ _ _ _ hC htop (by decide),
      ne _ _ _ _ hD htop (by decide)]
  · exact ma.1.2 _ (lt_of_le_of_ne le_sup_left fun e => mb.2.1 (by
      have h : B ≤ A := e ▸ le_sup_right
      exact absurd h (nle _ _ _ _ hB hA (by decide))))
  · exact ma.1.2 _ (lt_of_le_of_ne le_sup_left fun e =>
      (nle _ _ _ _ hD hA (by decide)) (e ▸ le_sup_right))
  · rcases ma.2.le_iff.1 (inf_le_left : A ⊓ D ≤ A) with h | h
    · exact h
    · exact absurd (h ▸ (inf_le_right : A ⊓ D ≤ D)) AD
  all_goals
    intro H
    constructor
    · intro hH
      rcases list H with rfl | h | h | h | h | rfl
      · first
          | exact absurd rfl hH.1
          | exact absurd (hH.2 A ma.2.1.bot_lt) ma.1.1
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
      · first
          | exact absurd rfl hH.1
          | exact absurd (hH.2 A ma.1.1.lt_top) ma.2.1
    · rintro (rfl | rfl | rfl | rfl)
      all_goals first
        | exact ma.1 | exact mb.1 | exact mc.1 | exact md.1
        | exact ma.2 | exact mb.2 | exact mc.2 | exact md.2

/-- `x.grp.foundations.subgroup-lattice.03.solution`. The group of symmetries of the square is
`DihedralGroup 4`, mapped faithfully to the permutations of the corners. -/
theorem lat03 :
    let r : DihedralGroup 4 := DihedralGroup.r 1;
    let s : DihedralGroup 4 := DihedralGroup.sr 0;
    let L : List (Finset (DihedralGroup 4)) :=
      [{1}, {1, r ^ 2}, {1, s}, {1, r ^ 2 * s}, {1, r * s}, {1, r ^ 3 * s},
       {1, r, r ^ 2, r ^ 3}, {1, r ^ 2, s, r ^ 2 * s}, {1, r ^ 2, r * s, r ^ 3 * s},
       Finset.univ];
    (∃ f : DihedralGroup 4 →* Perm (Fin 4), Function.Injective f ∧
      f r = swap 0 1 * swap 1 2 * swap 2 3 ∧ f s = swap 1 3) ∧
    Fintype.card (DihedralGroup 4) = 8 ∧
    L.Nodup ∧ L.length = 10 ∧
    (∀ H : Subgroup (DihedralGroup 4), ∃ S ∈ L, ∀ x, x ∈ H ↔ x ∈ S) ∧
    (∀ S ∈ L, ∃ H : Subgroup (DihedralGroup 4), ∀ x, x ∈ H ↔ x ∈ S) ∧
    (∀ (H : Subgroup (DihedralGroup 4)) (S : Finset (DihedralGroup 4)), S ∈ L →
      (∀ x, x ∈ H ↔ x ∈ S) → (IsCoatom H ↔ S.card = 4) ∧ (IsAtom H ↔ S.card = 2)) := by
  intro r s L
  have closed : ∀ S : Finset (DihedralGroup 4), (1 : DihedralGroup 4) ∈ S →
      (∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) → S ∈ L := by
    decide +kernel
  have all : ∀ H : Subgroup (DihedralGroup 4), ∃ S ∈ L, ∀ x, x ∈ H ↔ x ∈ S := classify L closed
  have cl : ∀ S ∈ L, (1 : DihedralGroup 4) ∈ S ∧ ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S := by
    decide +kernel
  have real : ∀ S ∈ L, ∃ H : Subgroup (DihedralGroup 4), ∀ x, x ∈ H ↔ x ∈ S := fun S hS =>
    ⟨ofF S (cl S hS), mem_ofF S _⟩
  refine ⟨?_, by decide, by decide +kernel, rfl, all, real, ?_⟩
  · let ρ : Perm (Fin 4) := swap 0 1 * swap 1 2 * swap 2 3
    let σ : Perm (Fin 4) := swap 1 3
    let g : DihedralGroup 4 → Perm (Fin 4)
      | .r i => ρ ^ (show Fin 4 from i).val
      | .sr i => σ * ρ ^ (show Fin 4 from i).val
    have hm : ∀ a b, g (a * b) = g a * g b := by decide +kernel
    have hi : ∀ a b, g a = g b → a = b := by decide +kernel
    refine ⟨MonoidHom.mk' g hm, fun a b h => hi a b h, ?_, ?_⟩
    · change g (DihedralGroup.r 1) = ρ
      decide +kernel
    · change g (DihedralGroup.sr 0) = σ
      decide +kernel
  · intro H S hS h
    have key : ∀ S ∈ L, ((S ≠ Finset.univ ∧ ∀ T ∈ L, S ⊆ T → ¬T ⊆ S → T = Finset.univ) ↔ S.card = 4) ∧
        ((S ≠ {1} ∧ ∀ T ∈ L, T ⊆ S → ¬S ⊆ T → T = {1}) ↔ S.card = 2) := by
      decide +kernel
    have k := coatom_iff L all real H S h
    exact ⟨k.1.trans (key S hS).1, k.2.trans (key S hS).2⟩

/-- `x.grp.foundations.subgroup-lattice.04.solution`. -/
theorem lat04 :
    let Z : ℤ → AddSubgroup ℤ := AddSubgroup.zmultiples;
    (Z 4 ⊔ Z 6 = Z 2 ∧ Z 4 ⊔ Z 6 ≠ Z 24) ∧
    (Z 4 ⊓ Z 6 = Z 12) ∧
    (∀ H : AddSubgroup ℤ, H ≠ ⊥ → ∃ K : AddSubgroup ℤ, K ≠ ⊥ ∧ K < H) ∧
    (Z 6 ⋖ Z 2) ∧
    ¬ (Z 6 ⋖ ⊤) ∧
    ¬ ∃ H : AddSubgroup ℤ, ⊥ ⋖ H := by
  intro Z
  have le : ∀ a b : ℤ, Z a ≤ Z b ↔ b ∣ a := fun a b => by
    change AddSubgroup.zmultiples a ≤ AddSubgroup.zmultiples b ↔ b ∣ a
    rw [AddSubgroup.zmultiples_le, Int.mem_zmultiples_iff]
  have mem : ∀ a x : ℤ, x ∈ Z a ↔ a ∣ x := fun a x => Int.mem_zmultiples_iff
  have lt : ∀ a b : ℤ, Z a < Z b ↔ b ∣ a ∧ ¬ a ∣ b := fun a b => by
    rw [lt_iff_le_not_ge, le, le]
  have j : Z 4 ⊔ Z 6 = Z 2 := by
    refine le_antisymm (sup_le ((le _ _).2 (by norm_num)) ((le _ _).2 (by norm_num))) ?_
    refine AddSubgroup.zmultiples_le.2 ?_
    have h := sub_mem (le_sup_right (a := Z 4) ((mem 6 6).2 dvd_rfl))
      (le_sup_left (b := Z 6) ((mem 4 4).2 dvd_rfl))
    simpa using h
  have cyc : ∀ H : AddSubgroup ℤ, ∃ n, H = AddSubgroup.zmultiples n := fun H => by
    obtain ⟨g, hg⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq H).1 inferInstance
    exact ⟨g, hg.symm⟩
  have down : ∀ H : AddSubgroup ℤ, H ≠ ⊥ → ∃ K : AddSubgroup ℤ, K ≠ ⊥ ∧ K < H := by
    intro H hH
    obtain ⟨n, rfl⟩ := cyc H
    have hn : n ≠ 0 := by
      rintro rfl
      exact hH AddSubgroup.zmultiples_zero_eq_bot
    refine ⟨Z (2 * n), ?_, (lt _ _).2 ⟨dvd_mul_left _ _, fun h => ?_⟩⟩
    · intro h
      exact hn (by
        have := AddSubgroup.zmultiples_eq_bot.1 h
        omega)
    · have h' : 2 * n ∣ 1 * n := by simpa using h
      have := (mul_dvd_mul_iff_right hn).1 h'
      omega
  refine ⟨⟨j, ?_⟩, ?_, down, ?_, ?_, ?_⟩
  · rw [j]
    intro h
    have := (le 2 24).1 h.le
    omega
  · ext x
    rw [AddSubgroup.mem_inf, mem, mem, mem]
    omega
  · refine ⟨(lt _ _).2 ⟨by norm_num, by norm_num⟩, fun K h1 h2 => ?_⟩
    obtain ⟨k, rfl⟩ := cyc K
    obtain ⟨a, na⟩ := (lt 6 k).1 h1
    obtain ⟨b, nb⟩ := (lt k 2).1 h2
    have h6 : k.natAbs ∣ 6 := Int.natAbs_dvd_natAbs.2 a
    have h2' : 2 ∣ k.natAbs := Int.natAbs_dvd_natAbs.2 b
    have : k.natAbs ≤ 6 := Nat.le_of_dvd (by norm_num) h6
    have hk : k.natAbs = 2 ∨ k.natAbs = 6 := by
      have : ∀ m ≤ 6, m ∣ 6 → 2 ∣ m → m = 2 ∨ m = 6 := by decide
      exact this _ ‹_› h6 h2'
    rcases hk with hk | hk
    · exact nb (Int.natAbs_dvd_natAbs.1 (by rw [hk]; decide))
    · exact na (Int.natAbs_dvd_natAbs.1 (by rw [hk]; decide))
  · intro h
    refine h.2 (c := Z 2) ((lt _ _).2 ⟨by norm_num, by norm_num⟩) (lt_top_iff_ne_top.2 fun e => ?_)
    have : (1 : ℤ) ∈ Z 2 := e ▸ AddSubgroup.mem_top _
    rw [mem] at this
    omega
  · rintro ⟨H, h⟩
    obtain ⟨K, k1, k2⟩ := down H h.lt.ne'
    exact h.2 (bot_lt_iff_ne_bot.2 k1) k2

/-- `x.grp.foundations.subgroup-lattice.05.solution`. -/
theorem lat05 {P Q : Type*} [Lattice P] [Lattice Q] (f : P ≃o Q) (a b : P) :
    (∀ v : Q, v ≤ f a → v ≤ f b → ∃ t : P, v = f t ∧ t ≤ a ∧ t ≤ b) ∧
    f (a ⊓ b) = f a ⊓ f b := by
  have step : ∀ v : Q, v ≤ f a → v ≤ f b → ∃ t : P, v = f t ∧ t ≤ a ∧ t ≤ b := by
    intro v ha hb
    obtain ⟨t, rfl⟩ := f.surjective v
    exact ⟨t, rfl, f.le_iff_le.1 ha, f.le_iff_le.1 hb⟩
  refine ⟨step, le_antisymm (le_inf (f.monotone inf_le_left) (f.monotone inf_le_right)) ?_⟩
  obtain ⟨t, ht, ha, hb⟩ := step (f a ⊓ f b) inf_le_left inf_le_right
  rw [ht]
  exact f.monotone (le_inf ha hb)

/-- `x.grp.foundations.subgroup-lattice.06.solution`. -/
theorem lat06 :
    -- (a) false
    (∃ f : Set (Fin 2) ≃ Fin 4, Monotone f ∧ ¬ (∀ a b, f a ≤ f b → a ≤ b) ∧
      ¬ (∀ a b, f (a ⊔ b) = f a ⊔ f b)) ∧
    -- (b) true
    (∀ (P : Type*) [Lattice P] [Finite P] [Nonempty P] (S : Set P),
      (∃ s, IsLUB S s) ∧ (∃ i, IsGLB S i)) ∧
    -- (c) false: the proper subgroups of S3
    (∃ m : {H : Subgroup (Perm (Fin 3)) // H ≠ ⊤}, IsMax m ∧ ¬ IsTop m) ∧
    -- (d) true
    (∀ (P : Type*) [PartialOrder P] (g : P), IsTop g → IsMax g ∧ ∀ m : P, IsMax m → m = g) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · classical
    let g : Set (Fin 2) → Fin 4 := fun S =>
      if (0 : Fin 2) ∈ S then (if (1 : Fin 2) ∈ S then 3 else 1)
      else (if (1 : Fin 2) ∈ S then 2 else 0)
    have inj : Function.Injective g := by
      intro S T h
      have key : ∀ p q p' q' : Bool,
          (if p = true then (if q = true then (3 : Fin 4) else 1) else (if q = true then 2 else 0)) =
          (if p' = true then (if q' = true then (3 : Fin 4) else 1) else (if q' = true then 2 else 0)) →
          p = p' ∧ q = q' := by decide
      have := key (decide (0 ∈ S)) (decide (1 ∈ S)) (decide (0 ∈ T)) (decide (1 ∈ T))
        (by simpa [g] using h)
      ext x
      fin_cases x
      · exact decide_eq_decide.1 this.1
      · exact decide_eq_decide.1 this.2
    have bij : Function.Bijective g := by
      refine (Fintype.bijective_iff_injective_and_card g).2 ⟨inj, ?_⟩
      simp
    have mono : Monotone g := by
      intro S T h
      have h0 : (0 : Fin 2) ∈ S → (0 : Fin 2) ∈ T := fun x => h x
      have h1 : (1 : Fin 2) ∈ S → (1 : Fin 2) ∈ T := fun x => h x
      simp only [g]
      split_ifs <;> first | decide | (exfalso; tauto)
    have v0 : g {0} = 1 := by simp [g]
    have v1 : g {1} = 2 := by simp [g]
    have v01 : g ({0} ⊔ {1}) = 3 := by simp [g]
    refine ⟨Equiv.ofBijective g bij, mono, fun h => ?_, fun h => ?_⟩
    · have h' : g {0} ≤ g {1} := by rw [v0, v1]; decide
      have := h {0} {1} h' (Set.mem_singleton (0 : Fin 2))
      simp at this
    · have h' : g ({0} ⊔ {1}) = g {0} ⊔ g {1} := h {0} {1}
      rw [v0, v1, v01] at h'
      exact absurd h' (by decide)
  · intro P _ _ _ S
    have := Fintype.ofFinite P
    classical
    have gen : ∀ (Q : Type _) [Lattice Q] [Fintype Q] [Nonempty Q] (S : Set Q), ∃ s, IsLUB S s := by
      intro Q _ _ _ S
      by_cases h : S.Nonempty
      · have hf : S.toFinset.Nonempty := by simpa using h
        refine ⟨S.toFinset.sup' hf id, fun x hx => ?_, fun u hu => ?_⟩
        · exact Finset.le_sup' id (by simpa using hx)
        · exact Finset.sup'_le hf id fun x hx => hu (by simpa using hx)
      · rw [Set.not_nonempty_iff_eq_empty] at h
        subst h
        refine ⟨Finset.univ.inf' Finset.univ_nonempty id, fun x hx => hx.elim, fun u _ => ?_⟩
        exact Finset.inf'_le id (Finset.mem_univ u)
    exact ⟨gen P S, gen Pᵒᵈ (OrderDual.ofDual ⁻¹' S)⟩
  · have card3 : ∀ H : Subgroup (Perm (Fin 3)), Nat.card H ∣ 6 := by
      intro H
      have := Subgroup.card_subgroup_dvd_card H
      rwa [Nat.card_perm, Nat.card_fin] at this
    set t : Perm (Fin 3) := swap 0 1 with ht
    set c : Perm (Fin 3) := swap 0 1 * swap 1 2 with hc
    have ot : orderOf t = 2 := orderOf_eq_prime (by decide) (by decide)
    have oc : orderOf c = 3 := orderOf_eq_prime (by decide) (by decide)
    have cardA : Nat.card (Subgroup.zpowers t) = 2 := (Nat.card_zpowers _).trans ot
    have cardD : Nat.card (Subgroup.zpowers c) = 3 := (Nat.card_zpowers _).trans oc
    have card6 : Nat.card (Perm (Fin 3)) = 6 := by rw [Nat.card_perm, Nat.card_fin]; rfl
    have ne : Subgroup.zpowers t ≠ ⊤ := by
      intro h
      rw [h, Subgroup.card_top, card6] at cardA
      omega
    have neD : Subgroup.zpowers c ≠ ⊤ := by
      intro h
      rw [h, Subgroup.card_top, card6] at cardD
      omega
    refine ⟨⟨_, ne⟩, ?_, ?_⟩
    · rintro ⟨K, hK⟩ hle
      change Subgroup.zpowers t ≤ K at hle
      change K ≤ Subgroup.zpowers t
      have h2 : 2 ∣ Nat.card K := cardA ▸ Subgroup.card_dvd_of_le hle
      have h6 := card3 K
      have n6 : Nat.card K ≠ 6 := fun e => hK (Subgroup.eq_top_of_card_eq K (e.trans card6.symm))
      have le : Nat.card K ≤ 6 := Nat.le_of_dvd (by norm_num) h6
      have e2 : Nat.card K = 2 := by
        have : ∀ m ≤ 6, 2 ∣ m → m ∣ 6 → m ≠ 6 → m = 2 := by decide
        exact this _ le h2 h6 n6
      exact (Subgroup.eq_of_le_of_card_ge hle (by rw [e2, cardA])).symm.le
    · intro h
      have : Subgroup.zpowers c ≤ Subgroup.zpowers t := h ⟨_, neD⟩
      have := Subgroup.card_dvd_of_le this
      rw [cardA, cardD] at this
      omega
  · intro P _ g hg
    exact ⟨fun x _ => hg x, fun m hm => le_antisymm (hg m) (hm (hg m))⟩

/-- A minimal subgroup is generated by each of its non-identity elements and has prime order. -/
theorem minimal_subgroup (G : Type*) [Group G] (H : Subgroup G) (hH : IsAtom H) :
    (∀ h ∈ H, h ≠ 1 → Subgroup.zpowers h = H) ∧ (Nat.card H).Prime := by
  have gen : ∀ h ∈ H, h ≠ 1 → Subgroup.zpowers h = H := by
    intro h hh h1
    rcases hH.le_iff.1 (Subgroup.zpowers_le.2 hh) with e | e
    · exact absurd (Subgroup.zpowers_eq_bot.1 e) h1
    · exact e
  refine ⟨gen, ?_⟩
  obtain ⟨h, hh, h1⟩ := (Subgroup.bot_or_exists_ne_one H).resolve_left hH.1
  have e := gen h hh h1
  rw [← e, Nat.card_zpowers]
  have gp : ∀ k : ℕ, h ^ k ≠ 1 → h ∈ Subgroup.zpowers (h ^ k) := by
    intro k hk
    rw [gen (h ^ k) (pow_mem hh k) hk]
    exact hh
  have fin : orderOf h ≠ 0 := by
    intro h0
    have inj : Function.Injective (fun n : ℤ => h ^ n) :=
      injective_zpow_iff_not_isOfFinOrder.2 (orderOf_eq_zero_iff.1 h0)
    have h2 : h ^ (2 : ℕ) ≠ 1 := by
      intro c
      have := inj (show h ^ (2 : ℤ) = h ^ (0 : ℤ) by simpa using c)
      omega
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 (gp 2 h2)
    have := inj (show h ^ (2 * m) = h ^ (1 : ℤ) by
      rw [zpow_one, zpow_mul]; exact_mod_cast hm)
    omega
  refine Nat.prime_def.2 ⟨?_, fun d hd => ?_⟩
  · have : orderOf h ≠ 1 := fun c => h1 (orderOf_eq_one_iff.1 c)
    omega
  · by_cases hd1 : d = 1
    · exact Or.inl hd1
    right
    by_contra hne
    have dpos : d ≠ 0 := fun c => fin (Nat.eq_zero_of_zero_dvd (c ▸ hd))
    have hk : h ^ d ≠ 1 := by
      intro c
      exact hne (Nat.dvd_antisymm hd (orderOf_dvd_of_pow_eq_one c))
    have h3 := orderOf_dvd_of_mem_zpowers (gp d hk)
    rw [orderOf_pow_of_dvd dpos hd] at h3
    have := Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero fin) hd)
      (Nat.pos_of_ne_zero dpos)) h3
    have := Nat.div_lt_self (Nat.pos_of_ne_zero fin) (show 1 < d by omega)
    omega

/-- `x.grp.foundations.subgroup-lattice.07.solution`. -/
theorem lat07 :
    (∀ (G : Type*) [Group G] (H : Subgroup G), IsAtom H →
      (∀ h ∈ H, h ≠ 1 → Subgroup.zpowers h = H) ∧ (Nat.card H).Prime) ∧
    (∀ (G : Type*) [Group G] [Finite G] [Nontrivial G], ∃ g : G, (orderOf g).Prime) ∧
    (∀ (G : Type*) [Group G] (H : Subgroup G), (Nat.card H).Prime →
      (∀ h ∈ H, h ≠ 1 → orderOf h = Nat.card H ∧ Subgroup.zpowers h = H) ∧ IsAtom H) := by
  refine ⟨minimal_subgroup, ?_, ?_⟩
  intro G _ _ _
  have : ∃ H : Subgroup G, IsAtom H := by
    rcases IsAtomic.eq_bot_or_exists_atom_le (⊤ : Subgroup G) with h | ⟨H, hH, -⟩
    · exact absurd h top_ne_bot
    · exact ⟨H, hH⟩
  obtain ⟨H, hH⟩ := this
  obtain ⟨gen, p⟩ := minimal_subgroup G H hH
  obtain ⟨h, hh, h1⟩ := (Subgroup.bot_or_exists_ne_one H).resolve_left hH.1
  refine ⟨h, ?_⟩
  rw [← Nat.card_zpowers, gen h hh h1]
  exact p
  · intro G _ H hp
    have : Finite H := Nat.finite_of_card_ne_zero hp.ne_zero
    have gen : ∀ h ∈ H, h ≠ 1 → orderOf h = Nat.card H ∧ Subgroup.zpowers h = H := by
      intro h hh h1
      have hd : orderOf h ∣ Nat.card H := by
        have := orderOf_dvd_natCard (⟨h, hh⟩ : H)
        rwa [Subgroup.orderOf_mk] at this
      have ho : orderOf h = Nat.card H :=
        (hp.eq_one_or_self_of_dvd _ hd).resolve_left (fun c => h1 (orderOf_eq_one_iff.1 c))
      exact ⟨ho, Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.2 hh)
        (by rw [Nat.card_zpowers, ho])⟩
    have ne : H ≠ ⊥ := by
      intro c
      exact hp.ne_one (by rw [c, Subgroup.card_bot])
    refine ⟨gen, ne, fun K hK => ?_⟩
    by_contra c
    obtain ⟨k, hk, k1⟩ := (Subgroup.bot_or_exists_ne_one K).resolve_left c
    have e := (gen k (hK.le hk) k1).2
    exact hK.not_ge (e ▸ Subgroup.zpowers_le.2 hk)

/-- `x.grp.foundations.subgroup-lattice.08.solution`. -/
theorem lat08 {G : Type*} [Group G] [Finite G] (H : Subgroup G) (hH : H ≠ ⊤) :
    ∃ M : Subgroup G, IsCoatom M ∧ H ≤ M := by
  have fin : Set.Finite {K : Subgroup G | H ≤ K ∧ K ≠ ⊤} := Set.toFinite _
  obtain ⟨M, hM⟩ := fin.exists_maximal ⟨H, le_rfl, hH⟩
  refine ⟨M, ⟨hM.1.2, fun K hK => ?_⟩, hM.1.1⟩
  by_contra h
  exact hK.not_ge (hM.2 ⟨hM.1.1.trans hK.le, h⟩ hK.le)

/-- `x.grp.foundations.subgroup-lattice.09.solution`. The theorem, each line of the order
B, E, A, G, C, F as an implication from the lines it uses, and the failure of line D. -/
theorem lat09 :
    (∀ m n : ℕ, 0 < m → 0 < n →
      let I : AddSubgroup ℤ :=
        AddSubgroup.zmultiples (m : ℤ) ⊓ AddSubgroup.zmultiples (n : ℤ);
      I = AddSubgroup.zmultiples (Nat.lcm m n : ℤ) ∧
      -- B
      (∃ H : AddSubgroup ℤ, (H : Set ℤ) =
        (AddSubgroup.zmultiples (m : ℤ) : Set ℤ) ∩ (AddSubgroup.zmultiples (n : ℤ) : Set ℤ)) ∧
      -- E, from B
      (∃! l : ℤ, 0 ≤ l ∧ I = AddSubgroup.zmultiples l) ∧
      -- A, from E
      (∀ l : ℤ, I = AddSubgroup.zmultiples l →
        (m * n : ℤ) ∈ I ∧ I ≠ ⊥ ∧ l ≠ 0) ∧
      -- G, from E and A
      (∀ l : ℤ, 0 ≤ l → I = AddSubgroup.zmultiples l → l ≠ 0 →
        0 < l ∧ (m : ℤ) ∣ l ∧ (n : ℤ) ∣ l) ∧
      -- C, from E
      (∀ l : ℤ, I = AddSubgroup.zmultiples l → ∀ c : ℤ, (m : ℤ) ∣ c → (n : ℤ) ∣ c →
        c ∈ I ∧ l ∣ c ∧ (0 < c → l ≤ c)) ∧
      -- F, from G and C
      (∀ l : ℤ, 0 < l → (m : ℤ) ∣ l → (n : ℤ) ∣ l →
        (∀ c : ℤ, 0 < c → (m : ℤ) ∣ c → (n : ℤ) ∣ c → l ≤ c) → l = (Nat.lcm m n : ℤ))) ∧
    ¬ ∃ H : AddSubgroup ℤ, (H : Set ℤ) =
      (AddSubgroup.zmultiples (2 : ℤ) : Set ℤ) ∪ (AddSubgroup.zmultiples (3 : ℤ) : Set ℤ) := by
  constructor
  · intro m n hm hn I
    have memI : ∀ x : ℤ, x ∈ I ↔ (m : ℤ) ∣ x ∧ (n : ℤ) ∣ x := by
      intro x
      rw [AddSubgroup.mem_inf, Int.mem_zmultiples_iff, Int.mem_zmultiples_iff]
    have lcmd : ∀ x : ℤ, (Nat.lcm m n : ℤ) ∣ x ↔ (m : ℤ) ∣ x ∧ (n : ℤ) ∣ x := by
      intro x
      rw [Int.natCast_dvd, Int.natCast_dvd, Int.natCast_dvd, Nat.lcm_dvd_iff]
    have main : I = AddSubgroup.zmultiples (Nat.lcm m n : ℤ) := by
      ext x
      rw [memI, Int.mem_zmultiples_iff, lcmd]
    have lpos : (0 : ℤ) < Nat.lcm m n := by exact_mod_cast Nat.lcm_pos hm hn
    refine ⟨main, ⟨I, AddSubgroup.coe_inf _ _⟩, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨Nat.lcm m n, ⟨lpos.le, main⟩, ?_⟩
      rintro l ⟨l0, hl⟩
      have h := hl.symm.trans main
      have d1 : l ∣ (Nat.lcm m n : ℤ) := by
        rw [← Int.mem_zmultiples_iff, h]; exact AddSubgroup.mem_zmultiples _
      have d2 : (Nat.lcm m n : ℤ) ∣ l := by
        rw [← Int.mem_zmultiples_iff, ← h]; exact AddSubgroup.mem_zmultiples _
      exact Int.dvd_antisymm l0 lpos.le d1 d2
    · intro l hl
      have h1 : (m * n : ℤ) ∈ I := (memI _).2 ⟨dvd_mul_right _ _, dvd_mul_left _ _⟩
      have h0 : (m * n : ℤ) ≠ 0 := by
        have : 0 < m * n := Nat.mul_pos hm hn
        exact_mod_cast this.ne'
      have h2 : I ≠ ⊥ := fun e => h0 (AddSubgroup.mem_bot.1 (e ▸ h1))
      refine ⟨h1, h2, fun e => h2 ?_⟩
      rw [hl, e, AddSubgroup.zmultiples_zero_eq_bot]
    · intro l l0 hl lne
      have : l ∈ I := hl ▸ AddSubgroup.mem_zmultiples l
      exact ⟨lt_of_le_of_ne l0 lne.symm, (memI l).1 this⟩
    · intro l hl c h1 h2
      have hc : c ∈ I := (memI c).2 ⟨h1, h2⟩
      have d : l ∣ c := by rw [← Int.mem_zmultiples_iff, ← hl]; exact hc
      exact ⟨hc, d, fun c0 => Int.le_of_dvd c0 d⟩
    · intro l l0 h1 h2 least
      refine le_antisymm (least _ lpos ((lcmd _).1 dvd_rfl).1 ((lcmd _).1 dvd_rfl).2) ?_
      exact Int.le_of_dvd l0 ((lcmd l).2 ⟨h1, h2⟩)
  · rintro ⟨H, h⟩
    have mem : ∀ x : ℤ, x ∈ H ↔ 2 ∣ x ∨ 3 ∣ x := by
      intro x
      rw [← SetLike.mem_coe, h, Set.mem_union, SetLike.mem_coe, SetLike.mem_coe,
        Int.mem_zmultiples_iff, Int.mem_zmultiples_iff]
    have := add_mem ((mem 2).2 (Or.inl dvd_rfl)) ((mem 3).2 (Or.inr dvd_rfl))
    rw [mem] at this
    omega

end Arche.Lessons.Sol.L1.B26

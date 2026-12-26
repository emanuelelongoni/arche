import Arche.Lessons.PGroups.ClassTwoCommutators
import Arche.Lessons.PGroups.CyclicIndexModels
import Mathlib.GroupTheory.NoncommCoprod
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic

/-!
# The modular group of order `p^n`

`(x, y)` is its usual pair: `x` has order `p^(n-1)`, `y` is not a power of `x`,
`y x y⁻¹ = x^(1 + p^(n-2))` and `y^p = 1`.
-/

namespace Arche.Lessons.PGroups.ModularGroupProperties

open Subgroup CyclicIndexNormalForm CyclicIndexModels
open scoped commutatorElement

section

variable {G : Type*} [Group G] {p n : ℕ} [hp : Fact p.Prime] {x y : G}

/-! ### Part 1 -/

theorem not_one (hn : 3 ≤ n) : ¬ (1 + (p : ℤ) ^ (n - 2)) ≡ 1 [ZMOD (p : ℤ) ^ (n - 1)] := by
  intro h
  have d := Int.modEq_iff_dvd.1 h.symm
  rw [add_sub_cancel_left] at d
  have d' : p ^ (n - 1) ∣ p ^ (n - 2) := by exact_mod_cast d
  have := (Nat.pow_dvd_pow_iff_le_right hp.out.one_lt).1 d'
  omega

/-- `w = x^(p^(n-2))` has order `p`. -/
theorem order_w (hn : 3 ≤ n) (hx : orderOf x = p ^ (n - 1)) : orderOf (x ^ p ^ (n - 2)) = p := by
  rw [orderOf_pow_of_dvd (pow_ne_zero _ hp.out.ne_zero) (hx ▸ pow_dvd_pow p (by omega)), hx,
    Nat.pow_div (by omega) hp.out.pos, show n - 1 - (n - 2) = 1 by omega, pow_one]

theorem part_one (hn : 3 ≤ n) (card : Nat.card G = p ^ n)
    (h : IsPair p n x y (1 + (p : ℤ) ^ (n - 2)) 0) :
    ⁅y, x⁆ = x ^ p ^ (n - 2) ∧
    (commutator G = zpowers (x ^ p ^ (n - 2)) ∧ Nat.card (commutator G) = p) ∧
    (center G = zpowers (x ^ p) ∧ Nat.card (center G) = p ^ (n - 2) ∧ (center G).index = p ^ 2) ∧
    commutator G ≤ center G := by
  have hn1 : 1 ≤ n := by omega
  have cast : x ^ (1 + (p : ℤ) ^ (n - 2) - 1) = x ^ p ^ (n - 2) := by
    rw [add_sub_cancel_left]; exact_mod_cast zpow_natCast x (p ^ (n - 2))
  have hc : commutator G = zpowers (x ^ p ^ (n - 2)) := by
    rw [commutator_eq_zpowers hn1 card h, cast]
  have hz : center G = zpowers (x ^ p) := by
    ext g
    rw [mem_center_iff' hn1 card h (not_one hn), mem_zpowers_iff]
    have pos : (p : ℤ) ^ (n - 2) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
    have solve (a : ℤ) : a * (1 + (p : ℤ) ^ (n - 2) - 1) ≡ 0 [ZMOD (p : ℤ) ^ (n - 1)] ↔
        (p : ℤ) ∣ a := by
      rw [Int.modEq_zero_iff_dvd, add_sub_cancel_left, ← step_eq _ (by omega : 2 ≤ n), mul_comm a,
        mul_dvd_mul_iff_left pos]
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨c, rfl⟩ := (solve a).1 ha
      exact ⟨c, by rw [zpow_mul, zpow_natCast]⟩
    · rintro ⟨c, rfl⟩
      exact ⟨p * c, (solve _).2 ⟨c, rfl⟩, by rw [zpow_mul, zpow_natCast]⟩
  have cz : Nat.card (center G) = p ^ (n - 2) := by
    rw [hz, Nat.card_zpowers, orderOf_pow_of_dvd hp.out.ne_zero
      (h.order ▸ dvd_pow_self p (by omega)), h.order]
    refine Nat.div_eq_of_eq_mul_left hp.out.pos ?_
    rw [← pow_succ]; congr 1; omega
  refine ⟨(commutator_eq h).trans cast, ⟨hc, by rw [hc, Nat.card_zpowers, order_w hn h.order]⟩,
    ⟨hz, cz, ?_⟩, ?_⟩
  · have e := (center G).card_mul_index
    rw [cz, card, show n = (n - 2) + 2 by omega, pow_add, Nat.add_sub_cancel] at e
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos _) e
  · -- `w = (x^p)^(p^(n-3))`
    rw [hc, hz, zpowers_le]
    have : x ^ p ^ (n - 2) = (x ^ p) ^ p ^ (n - 3) := by
      rw [← pow_mul, ← pow_succ']; congr 2; omega
    rw [this]
    exact pow_mem (mem_zpowers _) _

/-! ### Part 2, twice -/

/-- The formula of part 2, by the identities for central commutators. -/
theorem power_by_central_commutators (hn : 3 ≤ n) (card : Nat.card G = p ^ n)
    (h : IsPair p n x y (1 + (p : ℤ) ^ (n - 2)) 0) (a : ℤ) (b : ℕ) :
    (p ≠ 2 → (x ^ a * y ^ b) ^ p = x ^ (a * p)) ∧
    (p = 2 → (x ^ a * y ^ b) ^ 2 = x ^ (2 * a + a * b * 2 ^ (n - 2)) ∧
      (x ^ a * y ^ b) ^ 2 = x ^ (2 * a) * (x ^ p ^ (n - 2)) ^ (a * b)) := by
  obtain ⟨hyx, -, -, hle⟩ := part_one hn card h
  have hy : y ^ p = 1 := by rw [h.pow, zpow_zero]
  have hw : (x ^ p ^ (n - 2)) ^ p = 1 :=
    orderOf_dvd_iff_pow_eq_one.1 (order_w hn h.order).dvd
  -- `[y^b, x^a] = w^(ab)`
  have com : ⁅y ^ b, x ^ a⁆ = (x ^ p ^ (n - 2)) ^ (a * b) := by
    rw [ClassTwoCommutators.zpow_right hle, ← zpow_natCast y b, ClassTwoCommutators.zpow_left hle,
      hyx, ← zpow_mul, mul_comm]
  have key : (x ^ a * y ^ b) ^ p =
      x ^ (a * p) * ((x ^ p ^ (n - 2)) ^ (a * b)) ^ (p * (p - 1) / 2) := by
    rw [ClassTwoCommutators.product_pow hle, com, ← pow_mul y, mul_comm b, pow_mul y, hy, one_pow,
      mul_one, zpow_mul x, zpow_natCast]
  constructor
  · intro odd
    obtain ⟨m, hm⟩ := hp.out.odd_of_ne_two odd
    have e : p * (p - 1) / 2 = p * m := by
      rw [show p * (p - 1) = p * m * 2 by rw [mul_assoc]; congr 1; omega,
        Nat.mul_div_cancel _ two_pos]
    have wk : ((x ^ p ^ (n - 2)) ^ (a * b)) ^ p = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm _ (p : ℤ), zpow_mul, zpow_natCast, hw, one_zpow]
    rw [key, e, pow_mul, wk, one_pow, mul_one]
  · rintro rfl
    have k2 : (x ^ a * y ^ b) ^ 2 = x ^ (2 * a) * (x ^ 2 ^ (n - 2)) ^ (a * b) := by
      rw [key]; norm_num [mul_comm]
    refine ⟨?_, k2⟩
    rw [k2, zpow_add, ← zpow_natCast x, ← zpow_mul]
    push_cast
    rw [mul_comm (a * (b : ℤ))]

omit hp in
/-- `ρ^i ≡ 1 + i b p^(n-2)` for `ρ = (1 + p^(n-2))^b`. -/
theorem rho_pow (hn : 3 ≤ n) (b i : ℕ) : ((1 + (p : ℤ) ^ (n - 2)) ^ b) ^ i ≡
    1 + i * (b * (p : ℤ) ^ (n - 2)) [ZMOD (p : ℤ) ^ (n - 1)] := by
  have sq := step_sq (p : ℤ) hn
  refine ((one_add_pow sq b).pow i).trans (one_add_pow ?_ i)
  obtain ⟨c, hc⟩ := sq
  exact ⟨c * b * b, by linear_combination (b : ℤ) * b * hc⟩

omit hp in
/-- The sum of the geometric series, before `p` is told apart. -/
theorem series (hn : 3 ≤ n) (b : ℕ) : ∑ i ∈ Finset.range p, ((1 + (p : ℤ) ^ (n - 2)) ^ b) ^ i ≡
    p + b * (p : ℤ) ^ (n - 2) * ((p * (p - 1) / 2 : ℕ) : ℤ) [ZMOD (p : ℤ) ^ (n - 1)] := by
  refine (sum_modEq (fun i => rho_pow hn b i) p).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_range_id]
  push_cast
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, mul_comm]

/-- `grp.pgroups.modular-group-properties.proof-sum-a-geometric-series`, which proves
`grp.pgroups.modular-group-power-formula`. The exponent is a geometric series. -/
theorem sum_a_geometric_series (hn : 3 ≤ n) (card : Nat.card G = p ^ n)
    (h : IsPair p n x y (1 + (p : ℤ) ^ (n - 2)) 0) (a : ℤ) (b : ℕ) :
    (p ≠ 2 → (x ^ a * y ^ b) ^ p = x ^ (a * p)) ∧
    (p = 2 → (x ^ a * y ^ b) ^ 2 = x ^ (2 * a + a * b * 2 ^ (n - 2))) := by
  have hy : y ^ (b * p) = 1 := by rw [mul_comm, pow_mul, h.pow, zpow_zero, one_pow]
  have key : (x ^ a * y ^ b) ^ p =
      x ^ (a * (p + b * (p : ℤ) ^ (n - 2) * ((p * (p - 1) / 2 : ℕ) : ℤ))) := by
    rw [form_pow h.act, hy, mul_one, zpow_eq_iff h.order]
    exact (series hn b).mul_left a
  constructor
  · intro odd
    obtain ⟨m, hm⟩ := hp.out.odd_of_ne_two odd
    have e : p * (p - 1) / 2 = p * m := by
      rw [show p * (p - 1) = p * m * 2 by rw [mul_assoc]; congr 1; omega,
        Nat.mul_div_cancel _ two_pos]
    rw [key, e, zpow_eq_iff h.order]
    refine Int.modEq_iff_dvd.2 ⟨-(a * b * m), ?_⟩
    rw [← step_eq _ (by omega : 2 ≤ n)]
    push_cast; ring
  · rintro rfl
    rw [key]; congr 1; norm_num; ring

/-! ### Parts 3 and 4 -/

/-- `(x^a y^b)^p` and `(x^a)^p` have the same order. -/
theorem order_power (hn : 3 ≤ n) (h2 : p = 2 → 4 ≤ n) (card : Nat.card G = p ^ n)
    (h : IsPair p n x y (1 + (p : ℤ) ^ (n - 2)) 0) (a : ℤ) (b : ℕ) :
    orderOf ((x ^ a * y ^ b) ^ p) = orderOf (x ^ (a * p)) := by
  obtain ⟨odd, two⟩ := power_by_central_commutators hn card h a b
  by_cases e : p = 2
  · subst e
    have hn4 := h2 rfl
    -- `2a + ab 2^(n-2) = 2a (1 + b 2^(n-3))` and the second factor is odd
    have q : (2 : ℤ) ^ (n - 2) = 2 * 2 ^ (n - 3) := by rw [← pow_succ']; congr 1; omega
    have f : x ^ (2 * a + a * b * 2 ^ (n - 2)) = (x ^ (a * (2 : ℕ))) ^ (1 + b * 2 ^ (n - 3)) := by
      rw [← zpow_natCast (x ^ (a * _)), ← zpow_mul, q]; congr 1; push_cast; ring
    rw [(two rfl).1, f]
    refine Nat.Coprime.orderOf_pow ?_
    have d : orderOf (x ^ (a * (2 : ℕ))) ∣ 2 ^ (n - 1) :=
      h.order ▸ orderOf_dvd_of_mem_zpowers (zpow_mem (mem_zpowers x) _)
    refine Nat.Coprime.coprime_dvd_left d (Nat.Coprime.pow_left _ ?_)
    rw [Nat.coprime_two_left, show n - 3 = n - 4 + 1 by omega, pow_succ]
    exact ⟨b * 2 ^ (n - 4), by ring⟩
  · rw [odd e]

omit hp in
/-- The order of `y`. -/
theorem order_y [Fact p.Prime] (h : IsPair p n x y (1 + (p : ℤ) ^ (n - 2)) 0) : orderOf y = p :=
  orderOf_eq_prime (by rw [h.pow, zpow_zero]) fun e => h.out (e ▸ one_mem _)

/-- `⟨x⟩` and `⟨y⟩` meet in `1`. -/
theorem disjoint_xy (h : IsPair p n x y (1 + (p : ℤ) ^ (n - 2)) 0) :
    zpowers x ⊓ zpowers y = ⊥ := by
  have : Finite (zpowers y) := Nat.finite_of_card_ne_zero (by
    rw [Nat.card_zpowers, order_y h]; exact hp.out.ne_zero)
  rcases hp.out.eq_one_or_self_of_dvd (Nat.card (zpowers x ⊓ zpowers y : Subgroup G))
    (by rw [← order_y h, ← Nat.card_zpowers y]; exact card_dvd_of_le inf_le_right) with e | e
  · exact card_eq_one.1 e
  · have := eq_of_le_of_card_ge (inf_le_right : zpowers x ⊓ zpowers y ≤ zpowers y)
      (by rw [e, Nat.card_zpowers, order_y h])
    exact absurd ((this.ge (mem_zpowers y)).1) h.out

theorem part_three (hn : 3 ≤ n) (h2 : p = 2 → 4 ≤ n) (card : Nat.card G = p ^ n)
    (h : IsPair p n x y (1 + (p : ℤ) ^ (n - 2)) 0) :
    ∃ Ω : Subgroup G, (∀ g, g ∈ Ω ↔ g ^ p = 1) ∧
      (∀ g, g ∈ Ω ↔ ∃ i < p, ∃ b < p, g = (x ^ p ^ (n - 2)) ^ i * y ^ b) ∧ Nat.card Ω = p ^ 2 ∧
      (Ω = zpowers (x ^ p ^ (n - 2)) ⊔ zpowers y ∧ zpowers (x ^ p ^ (n - 2)) ⊓ zpowers y = ⊥ ∧
        Commute (x ^ p ^ (n - 2)) y) ∧
      Nonempty (Ω ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p)) := by
  have hn1 : 1 ≤ n := by omega
  have : Finite G := Nat.finite_of_card_ne_zero (pos_card card).ne'
  obtain ⟨-, ⟨hc, -⟩, -, hle⟩ := part_one hn card h
  have oy := order_y h
  have ow := order_w hn h.order
  have pw : ∀ i : ℤ, (x ^ p ^ (n - 2)) ^ i = x ^ ((p : ℤ) ^ (n - 2) * i) := fun i => by
    rw [zpow_mul]; congr 1; exact_mod_cast (zpow_natCast x (p ^ (n - 2))).symm
  set w := x ^ p ^ (n - 2) with hw
  have wz : w ∈ center G := hle (hc ▸ mem_zpowers w)
  have cwy : Commute w y := (mem_center_iff.1 wz y).symm
  have dis : zpowers w ⊓ zpowers y = ⊥ := by
    refine eq_bot_iff.2 (le_trans (inf_le_inf_right _ ?_) (disjoint_xy h).le)
    exact zpowers_le.2 (pow_mem (mem_zpowers x) _)
  have range {t g : G} (ot : orderOf t = p) (hg : g ∈ zpowers t) : ∃ i < p, g = t ^ i := by
    classical
    obtain ⟨i, hi, e⟩ := Finset.mem_image.1 (mem_zpowers_iff_mem_range_orderOf.1 hg)
    exact ⟨i, ot ▸ Finset.mem_range.1 hi, e.symm⟩
  -- the internal direct product `⟨w⟩ × ⟨y⟩`
  have com (u : zpowers w) (v : zpowers y) : Commute ((zpowers w).subtype u)
      ((zpowers y).subtype v) := by
    obtain ⟨i, hi⟩ := mem_zpowers_iff.1 u.2
    obtain ⟨j, hj⟩ := mem_zpowers_iff.1 v.2
    change Commute (u : G) v
    rw [← hi, ← hj]; exact cwy.zpow_zpow i j
  let f : zpowers w × zpowers y →* G := MonoidHom.noncommCoprod _ _ com
  have hf : Function.Injective f := by
    refine (MonoidHom.noncommCoprod_injective _ _ com).2
      ⟨subtype_injective _, subtype_injective _, ?_⟩
    rw [range_subtype, range_subtype]; exact disjoint_iff.2 dis
  have hr : f.range = zpowers w ⊔ zpowers y := by
    rw [MonoidHom.noncommCoprod_range, range_subtype, range_subtype]
  have cardC : Nat.card (Multiplicative (ZMod p)) = p := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have forms (g : G) : g ∈ zpowers w ⊔ zpowers y ↔ ∃ i < p, ∃ b < p, g = w ^ i * y ^ b := by
    rw [← hr]
    constructor
    · rintro ⟨⟨u, v⟩, rfl⟩
      obtain ⟨i, hi, e⟩ := range ow u.2
      obtain ⟨j, hj, e'⟩ := range oy v.2
      exact ⟨i, hi, j, hj, by rw [← e, ← e']; rfl⟩
    · rintro ⟨i, -, b, -, rfl⟩
      exact ⟨(⟨w ^ i, pow_mem (mem_zpowers w) i⟩, ⟨y ^ b, pow_mem (mem_zpowers y) b⟩), rfl⟩
  refine ⟨zpowers w ⊔ zpowers y, fun g => ?_, forms, ?_, ⟨rfl, dis, cwy⟩, ?_⟩
  · constructor
    · intro hg
      obtain ⟨i, -, b, -, rfl⟩ := (forms g).1 hg
      have e := order_power hn h2 card h ((p : ℤ) ^ (n - 2) * i) b
      have wi : (w ^ i) ^ p = 1 := by
        rw [← pow_mul, mul_comm i, pow_mul, orderOf_dvd_iff_pow_eq_one.1 ow.dvd, one_pow]
      rw [zpow_mul x _ (p : ℤ), ← pw, zpow_natCast, zpow_natCast, wi, orderOf_one] at e
      exact orderOf_eq_one_iff.1 e
    · intro hg
      obtain ⟨a, b, -, rfl⟩ := exists_form hn1 card h g
      have e := order_power hn h2 card h a b
      rw [hg, orderOf_one, eq_comm, orderOf_eq_one_iff, ← zpow_zero x, zpow_eq_iff h.order,
        Int.modEq_zero_iff_dvd, ← step_eq _ (by omega : 2 ≤ n),
        mul_dvd_mul_iff_right (by exact_mod_cast hp.out.ne_zero)] at e
      obtain ⟨c, rfl⟩ := e
      rw [← pw]
      exact mul_mem (mem_sup_left (zpow_mem (mem_zpowers w) c))
        (mem_sup_right (pow_mem (mem_zpowers y) b))
  · rw [← hr, ← Nat.card_congr (MonoidHom.ofInjective hf).toEquiv, Nat.card_prod, Nat.card_zpowers,
      Nat.card_zpowers, ow, oy, pow_two]
  · rw [← hr]
    exact ⟨(MonoidHom.ofInjective hf).symm.trans (MulEquiv.prodCongr
      (mulEquivOfCyclicCardEq (by rw [Nat.card_zpowers, ow, cardC]))
      (mulEquivOfCyclicCardEq (by rw [Nat.card_zpowers, oy, cardC])))⟩

/-- In a `p`-group the order of `l ≠ 1` is `p` times the order of `l^p`. -/
theorem order_eq_mul {L : Type*} [Group L] (hL : IsPGroup p L) {l : L} (hl : l ≠ 1) :
    orderOf l = p * orderOf (l ^ p) := by
  obtain ⟨t, ht⟩ := (IsPGroup.iff_orderOf.1 hL) l
  have t0 : t ≠ 0 := fun e => hl (orderOf_eq_one_iff.1 (by rw [ht, e, pow_zero]))
  have d : p ∣ orderOf l := ht ▸ dvd_pow_self p t0
  rw [orderOf_pow_of_dvd hp.out.ne_zero d, Nat.mul_div_cancel' d]

theorem order_eq_of_powers {H K : Type*} [Group H] [Group K] (hH : IsPGroup p H) (hK : IsPGroup p K)
    {g : H} {k : K} (h1 : g = 1 ↔ k = 1) (h : orderOf (g ^ p) = orderOf (k ^ p)) :
    orderOf g = orderOf k := by
  by_cases e : g = 1
  · rw [e, h1.1 e, orderOf_one, orderOf_one]
  · rw [order_eq_mul hH e, h, ← order_eq_mul hK fun e' => e (h1.2 e')]

/-- The normal form as a bijection from `G` to `⟨x⟩ × ⟨y⟩`, which preserves orders. -/
theorem exists_bijection (hn : 3 ≤ n) (h2 : p = 2 → 4 ≤ n) (card : Nat.card G = p ^ n)
    (h : IsPair p n x y (1 + (p : ℤ) ^ (n - 2)) 0) :
    ∃ φ : G ≃ zpowers x × zpowers y,
      (∀ a b : ℤ, ((φ (x ^ a * y ^ b)).1 : G) = x ^ a ∧ ((φ (x ^ a * y ^ b)).2 : G) = y ^ b) ∧
      ∀ g, orderOf (φ g) = orderOf g := by
  have hn1 : 1 ≤ n := by omega
  have : Finite G := Nat.finite_of_card_ne_zero (pos_card card).ne'
  have hG : IsPGroup p G := IsPGroup.of_card card
  let ψ : zpowers x × zpowers y → G := fun u => u.1 * u.2
  have hψ : Function.Bijective ψ := by
    refine (Nat.bijective_iff_surjective_and_card ψ).2 ⟨fun g => ?_, ?_⟩
    · obtain ⟨a, b, -, rfl⟩ := exists_form hn1 card h g
      exact ⟨(⟨x ^ a, zpow_mem (mem_zpowers x) a⟩, ⟨y ^ b, pow_mem (mem_zpowers y) b⟩), rfl⟩
    · rw [Nat.card_prod, Nat.card_zpowers, Nat.card_zpowers, h.order, order_y h, card, ← pow_succ]
      congr 1; omega
  let φ := (Equiv.ofBijective ψ hψ).symm
  have hφ (a b : ℤ) : φ (x ^ a * y ^ b) =
      (⟨x ^ a, zpow_mem (mem_zpowers x) a⟩, ⟨y ^ b, zpow_mem (mem_zpowers y) b⟩) :=
    (Equiv.symm_apply_eq _).2 rfl
  refine ⟨φ, fun a b => by rw [hφ]; exact ⟨rfl, rfl⟩, fun g => ?_⟩
  obtain ⟨a, b, -, rfl⟩ := exists_form hn1 card h g
  have hφ' : φ (x ^ a * y ^ b) =
      (⟨x ^ a, zpow_mem (mem_zpowers x) a⟩, ⟨y ^ b, pow_mem (mem_zpowers y) b⟩) :=
    (Equiv.symm_apply_eq _).2 rfl
  have hP : IsPGroup p (zpowers x × zpowers y) := by
    refine IsPGroup.of_card (n := n) ?_
    rw [← card]; exact Nat.card_congr (Equiv.ofBijective ψ hψ)
  refine order_eq_of_powers hP hG ?_ ?_
  · -- `x^a y^b = 1` only if `x^a = 1` and `y^b = 1`
    have h1 : φ 1 = 1 := (Equiv.symm_apply_eq _).2 (mul_one (1 : G)).symm
    rw [← h1, φ.apply_eq_iff_eq]
  · rw [order_power hn h2 card h, hφ', Prod.pow_mk]
    have e2 : (⟨y ^ b, pow_mem (mem_zpowers y) b⟩ : zpowers y) ^ p = 1 := by
      apply Subtype.ext
      change (y ^ b) ^ p = 1
      rw [← pow_mul, mul_comm, pow_mul, h.pow, zpow_zero, one_pow]
    rw [Prod.orderOf_mk, e2, orderOf_one, Nat.lcm_one_right, ← orderOf_coe]
    change orderOf ((x ^ a) ^ p) = _
    rw [zpow_mul, zpow_natCast]

end

/-! ### The numbers of elements of each order -/

section Counts

variable {p n : ℕ} [hp : Fact p.Prime]

/-- The abelian group `C_(p^(n-1)) × C_p`. -/
abbrev Abelian (p n : ℕ) : Type := Multiplicative (ZMod (p ^ (n - 1))) × Multiplicative (ZMod p)

instance : Finite (Abelian p n) := by
  have : NeZero (p ^ (n - 1)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  infer_instance

/-- The elements of order dividing `p^k`: there are `p^k · p`. -/
theorem card_dividing {k : ℕ} (h1 : 1 ≤ k) (hk : k ≤ n - 1) :
    ({g : Abelian p n | g ^ p ^ k = 1}).ncard = p ^ (k + 1) := by
  have : NeZero (p ^ (n - 1)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have c (m : ℕ) [NeZero m] (d : ℕ) :
      ({g : Multiplicative (ZMod m) | g ^ d = 1}).ncard = m.gcd d := by
    have := IsCyclic.card_powMonoidHom_ker (G := Multiplicative (ZMod m)) d
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at this
    exact this
  have e : {g : Abelian p n | g ^ p ^ k = 1} =
      {g : Multiplicative (ZMod (p ^ (n - 1))) | g ^ p ^ k = 1} ×ˢ
        {g : Multiplicative (ZMod p) | g ^ p ^ k = 1} := by
    ext ⟨u, v⟩; simp [Prod.ext_iff]
  rw [e, Set.ncard_prod, c, c, Nat.gcd_eq_right (pow_dvd_pow p hk),
    Nat.gcd_eq_left (dvd_pow_self p (by omega)), pow_succ]

theorem card_order_abelian : (2 ≤ n → Nat.card {g : Abelian p n // orderOf g = p} = p ^ 2 - 1) ∧
    ∀ k, 2 ≤ k → k ≤ n - 1 → Nat.card {g : Abelian p n // orderOf g = p ^ k} = p ^ (k + 1) - p ^ k := by
  -- order `p^(k+1)`: order dividing `p^(k+1)`, but not `p^k`
  have step (k : ℕ) : Nat.card {g : Abelian p n // orderOf g = p ^ (k + 1)} =
      ({g : Abelian p n | g ^ p ^ (k + 1) = 1}).ncard - ({g : Abelian p n | g ^ p ^ k = 1}).ncard := by
    have sub : {g : Abelian p n | g ^ p ^ k = 1} ⊆ {g : Abelian p n | g ^ p ^ (k + 1) = 1} :=
      fun g (hg : g ^ p ^ k = 1) => by
        change g ^ p ^ (k + 1) = 1
        rw [pow_succ, pow_mul, hg, one_pow]
    rw [← Set.ncard_sdiff sub (Set.toFinite _)]
    change Set.ncard {g : Abelian p n | orderOf g = p ^ (k + 1)} = _
    congr 1
    ext g
    refine ⟨fun (h : _ = _) => ⟨orderOf_dvd_iff_pow_eq_one.1 h.dvd, fun h' => ?_⟩,
      fun h => orderOf_eq_prime_pow h.2 h.1⟩
    have := orderOf_dvd_iff_pow_eq_one.2 h'
    rw [h, Nat.pow_dvd_pow_iff_le_right hp.out.one_lt] at this
    omega
  constructor
  · intro hn
    have := step 0
    rw [zero_add, card_dividing le_rfl (by omega)] at this
    simpa using this
  · intro k h1 hk
    obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [step, card_dividing (by omega) hk, card_dividing (by omega) (by omega)]

end Counts

/-- `grp.pgroups.modular-group-properties.proof-p-th-powers-in-class-two`: the four parts, for every
group `G` of order `p^n` with the pair `(x, y)`; the group `M_(p^n)` of the prose is one. -/
theorem p_th_powers_in_class_two {p n : ℕ} [hp : Fact p.Prime] (hn : 3 ≤ n) (h2 : p = 2 → 4 ≤ n)
    {G : Type*} [Group G] (card : Nat.card G = p ^ n) {x y : G}
    (h : IsPair p n x y (1 + (p : ℤ) ^ (n - 2)) 0) :
    let w := x ^ p ^ (n - 2)
    orderOf w = p ∧
    -- 1.
    (⁅y, x⁆ = w ∧ (commutator G = zpowers w ∧ Nat.card (commutator G) = p) ∧
      (center G = zpowers (x ^ p) ∧ Nat.card (center G) = p ^ (n - 2) ∧
        (center G).index = p ^ 2) ∧ commutator G ≤ center G) ∧
    -- 2.
    (∀ (a : ℤ) (b : ℕ), (p ≠ 2 → (x ^ a * y ^ b) ^ p = x ^ (a * p)) ∧
      (p = 2 → (x ^ a * y ^ b) ^ 2 = x ^ (2 * a + a * b * 2 ^ (n - 2)) ∧
        (x ^ a * y ^ b) ^ 2 = x ^ (2 * a) * w ^ (a * b))) ∧
    -- 3.
    (∃ Ω : Subgroup G, (∀ g, g ∈ Ω ↔ g ^ p = 1) ∧
      (∀ g, g ∈ Ω ↔ ∃ i < p, ∃ b < p, g = w ^ i * y ^ b) ∧ Nat.card Ω = p ^ 2 ∧
      (Ω = zpowers w ⊔ zpowers y ∧ zpowers w ⊓ zpowers y = ⊥ ∧ Commute w y) ∧
      Nonempty (Ω ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))) ∧
    -- 4.
    (∃ φ : G ≃ zpowers x × zpowers y,
      (∀ a b : ℤ, ((φ (x ^ a * y ^ b)).1 : G) = x ^ a ∧ ((φ (x ^ a * y ^ b)).2 : G) = y ^ b) ∧
      ∀ g, orderOf (φ g) = orderOf g) ∧
    Nonempty (zpowers x × zpowers y ≃* Abelian p n) ∧
    (∀ m, Nat.card {g : G // orderOf g = m} = Nat.card {g : Abelian p n // orderOf g = m}) ∧
    Nat.card {g : G // orderOf g = p} = p ^ 2 - 1 ∧
    ∀ k, 2 ≤ k → k ≤ n - 1 → Nat.card {g : G // orderOf g = p ^ k} = p ^ (k + 1) - p ^ k := by
  intro w
  obtain ⟨φ, h1, h3⟩ := exists_bijection hn h2 card h
  have c (m : ℕ) [NeZero m] : Nat.card (Multiplicative (ZMod m)) = m := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have : NeZero (p ^ (n - 1)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  let e : zpowers x × zpowers y ≃* Abelian p n := MulEquiv.prodCongr
    (mulEquivOfCyclicCardEq (by rw [Nat.card_zpowers, h.order, c]))
    (mulEquivOfCyclicCardEq (by rw [Nat.card_zpowers, order_y h, c]))
  have eq (m : ℕ) : Nat.card {g : G // orderOf g = m} =
      Nat.card {g : Abelian p n // orderOf g = m} :=
    Nat.card_congr ((φ.trans e.toEquiv).subtypeEquiv fun g => by
      change _ ↔ orderOf (e (φ g)) = m
      rw [e.orderOf_eq, h3])
  refine ⟨order_w hn h.order, part_one hn card h, power_by_central_commutators hn card h,
    part_three hn h2 card h, ⟨φ, h1, h3⟩, ⟨e⟩, eq, ?_, fun k hk hk' => ?_⟩
  · rw [eq, card_order_abelian.1 (by omega)]
  · rw [eq, card_order_abelian.2 k hk hk']

/-- The group `M_(p^n)`, built as a central quotient of a semidirect product, has such a pair. -/
theorem exists_pair {p n : ℕ} [Fact p.Prime] (hn : 3 ≤ n) :
    Nat.card (Modular p n hn) = p ^ n ∧
      ∃ x y : Modular p n hn, IsPair p n x y (1 + (p : ℤ) ^ (n - 2)) 0 :=
  ⟨card_model (by omega) _, _, _, isPair_model _⟩

end Arche.Lessons.PGroups.ModularGroupProperties

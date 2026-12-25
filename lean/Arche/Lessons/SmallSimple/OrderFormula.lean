import Arche.Lessons.CountingInvolutions.BrauerFowler

/-! Certificate for grp.small-simple.order-formula.proof: Thompson's formula for the order of a
finite group with two involutions that are not conjugate. -/

namespace Arche.Lessons.SmallSimple.OrderFormula
open Subgroup CountingInvolutions
variable {G : Type*} [Group G]

/-- The pairs `(u, v)` with `u` conjugate to `x`, `v` conjugate to `y`, and `z` a power of `uv`. -/
def Pairs (x y z : G) : Set (G × G) :=
  {p | IsConj x p.1 ∧ IsConj y p.2 ∧ z ∈ zpowers (p.1 * p.2)}

/-- The number `a(z)`. -/
noncomputable def a (x y z : G) : ℕ := Nat.card (Pairs x y z)

lemma self_inv {u : G} (hu : orderOf u = 2) : u⁻¹ = u :=
  inv_eq_of_mul_eq_one_left (by rw [← pow_two, ← hu, pow_orderOf_eq_one])

/-- `u` carries every power of `uv` to its inverse. -/
lemma turn {u v : G} (hu : orderOf u = 2) (hv : orderOf v = 2) (k : ℤ) :
    u * (u * v) ^ k * u⁻¹ = ((u * v) ^ k)⁻¹ := by
  rw [← conj_zpow, ← inv_zpow]
  congr 1
  rw [mul_inv_rev, self_inv hu, self_inv hv, mul_assoc, mul_assoc, ← mul_assoc u u,
    ← pow_two u, ← hu, pow_orderOf_eq_one, one_mul]

/-- `v` carries every power of `uv` to its inverse. -/
lemma turn' {u v : G} (hu : orderOf u = 2) (hv : orderOf v = 2) (k : ℤ) :
    v * (u * v) ^ k * v⁻¹ = ((u * v) ^ k)⁻¹ := by
  rw [← conj_zpow, ← inv_zpow]
  congr 1
  rw [mul_inv_rev, self_inv hu, self_inv hv, mul_assoc, mul_assoc, ← pow_two v, ← hv,
    pow_orderOf_eq_one, mul_one]

/-- Step 1, second part. An involution among the powers of `uv` commutes with `u` and `v`. -/
lemma commutes {u v z : G} (hu : orderOf u = 2) (hv : orderOf v = 2) (hz : orderOf z = 2)
    (h : z ∈ zpowers (u * v)) : u ∈ centralizer {z} ∧ v ∈ centralizer {z} := by
  obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp h
  have s := self_inv hz
  constructor <;> rw [mem_centralizer_singleton_iff]
  · exact mul_inv_eq_iff_eq_mul.mp ((turn hu hv k).trans s)
  · exact mul_inv_eq_iff_eq_mul.mp ((turn' hu hv k).trans s)

/-- If `uv` has an odd order, `u` and `v` are conjugate, by a power of `uv`. -/
lemma conj_of_odd {u v : G} (hu : orderOf u = 2) (hv : orderOf v = 2)
    (odd : Odd (orderOf (u * v))) : IsConj v u := by
  obtain ⟨j, hj⟩ := odd
  refine isConj_iff.mpr ⟨(u * v) ^ (j + 1), ?_⟩
  have t := turn' hu hv ((j + 1 : ℕ) : ℤ)
  rw [zpow_natCast] at t
  have t2 : v * ((u * v) ^ (j + 1))⁻¹ = (u * v) ^ (j + 1) * v := by
    rw [← t, self_inv hv]
    simp only [← mul_assoc]
    rw [← pow_two v, ← hv, pow_orderOf_eq_one, one_mul]
  have g : (u * v) ^ (j + 1) * (u * v) ^ (j + 1) = u * v := by
    rw [← pow_add, show j + 1 + (j + 1) = orderOf (u * v) + 1 by omega, pow_succ,
      pow_orderOf_eq_one, one_mul]
  rw [mul_assoc, t2, ← mul_assoc, g, mul_assoc, ← pow_two, ← hv, pow_orderOf_eq_one, mul_one]

/-- Step 1. If the involutions `u` and `v` are not conjugate, exactly one involution is a power of
`uv`. -/
lemma between [Finite G] {u v : G} (hu : orderOf u = 2) (hv : orderOf v = 2)
    (h : ¬ IsConj u v) : ∃! z, orderOf z = 2 ∧ z ∈ zpowers (u * v) := by
  have even : Even (orderOf (u * v)) :=
    Nat.not_odd_iff_even.mp fun o => h (conj_of_odd hu hv o).symm
  obtain ⟨m, hm⟩ := even
  have pos := orderOf_pos (u * v)
  refine ⟨(u * v) ^ m, ⟨?_, npow_mem_zpowers _ _⟩, ?_⟩
  · rw [orderOf_pow_of_dvd (by omega) ⟨2, by omega⟩, hm]
    exact Nat.div_eq_of_eq_mul_left (by omega) (by omega)
  · rintro z ⟨hz, k, rfl⟩
    -- `g ^ (2k) = 1`, so `m` divides `k`, and the quotient is odd
    have sq : (u * v) ^ (k * 2) = 1 := by
      rw [zpow_mul]; exact_mod_cast hz ▸ pow_orderOf_eq_one ((u * v) ^ k)
    obtain ⟨t, ht⟩ := orderOf_dvd_iff_zpow_eq_one.mpr sq
    have hk : k = m * t := by rw [hm] at ht; push_cast at ht; linarith
    have one : ((u * v) ^ m) ^ 2 = 1 := by
      rw [← pow_mul, show m * 2 = orderOf (u * v) by omega, pow_orderOf_eq_one]
    have ne : (u * v) ^ k ≠ 1 := fun e => by
      simp only [e, orderOf_one] at hz; omega
    change (u * v) ^ k = _
    rw [hk, zpow_mul, zpow_natCast] at ne ⊢
    rcases Int.even_or_odd' t with ⟨s, rfl | rfl⟩
    · exact (ne (by rw [zpow_mul]; norm_cast; rw [one]; simp)).elim
    · rw [zpow_add, zpow_mul]; norm_cast; rw [one]; simp

lemma ord_conj {s t : G} (st : IsConj s t) (hs : orderOf s = 2) : orderOf t = 2 := by
  obtain ⟨c, rfl⟩ := isConj_iff.mp st
  rw [← hs]; exact orderOf_injective (MulAut.conj c).toMonoidHom (MulAut.conj c).injective s

/-- Conjugate elements `z` have the same number `a(z)`. -/
lemma a_conj {x y z w : G} (h : IsConj z w) : a x y w = a x y z := by
  obtain ⟨c, rfl⟩ := isConj_iff.mp h
  symm
  refine Nat.card_congr (((MulAut.conj c).toEquiv.prodCongr (MulAut.conj c).toEquiv).subtypeEquiv ?_)
  rintro ⟨u, v⟩
  have cj : ∀ s t : G, IsConj s (c * t * c⁻¹) ↔ IsConj s t := fun s t =>
    ⟨fun h => h.trans (isConj_iff.mpr ⟨c, rfl⟩).symm, fun h => h.trans (isConj_iff.mpr ⟨c, rfl⟩)⟩
  have zp : c * z * c⁻¹ ∈ zpowers (c * u * c⁻¹ * (c * v * c⁻¹)) ↔ z ∈ zpowers (u * v) := by
    rw [show c * u * c⁻¹ * (c * v * c⁻¹) = c * (u * v) * c⁻¹ by group]
    simp only [mem_zpowers_iff, conj_zpow, mul_left_inj, mul_right_inj]
  change IsConj x u ∧ IsConj y v ∧ z ∈ zpowers (u * v) ↔ IsConj x (c * u * c⁻¹) ∧
    IsConj y (c * v * c⁻¹) ∧ c * z * c⁻¹ ∈ zpowers (c * u * c⁻¹ * (c * v * c⁻¹))
  rw [cj, cj, zp]

/-- Step 2, the count. Each pair is counted for exactly one involution, and the involutions are
sorted by their classes. -/
lemma count [Finite G] {x y : G} (hx : orderOf x = 2) (hy : orderOf y = 2) (h : ¬ IsConj x y)
    {ι : Type*} [Fintype ι] (z : ι → G) (hz : ∀ i, orderOf (z i) = 2)
    (rep : ∀ w : G, orderOf w = 2 → ∃! i, IsConj (z i) w) :
    Nat.card (BrauerFowler.K x) * Nat.card (BrauerFowler.K y) =
      ∑ i, Nat.card (BrauerFowler.K (z i)) * a x y (z i) := by
  classical
  -- a pair is the same as an index, a conjugate of `z i`, and a pair counted by it
  have e : (Σ i, Σ w : BrauerFowler.K (z i), Pairs x y w.1) ≃
      BrauerFowler.K x × BrauerFowler.K y := by
    refine Equiv.ofBijective (fun t => (⟨t.2.2.1.1, isConj_iff.mp t.2.2.2.1⟩,
      ⟨t.2.2.1.2, isConj_iff.mp t.2.2.2.2.1⟩)) ⟨?_, ?_⟩
    · rintro ⟨i, ⟨w, hw⟩, ⟨⟨u, v⟩, p1, p2, p3⟩⟩ ⟨j, ⟨w', hw'⟩, ⟨⟨u', v'⟩, q1, q2, q3⟩⟩ eq
      obtain rfl : u = u' := congrArg (fun t => t.1.1) eq
      obtain rfl : v = v' := congrArg (fun t => t.2.1) eq
      have cw : IsConj (z i) w := isConj_iff.mpr hw
      have cw' : IsConj (z j) w' := isConj_iff.mpr hw'
      have nc : ¬ IsConj u v := fun c => h ((p1.trans c).trans p2.symm)
      obtain rfl := (between (ord_conj p1 hx) (ord_conj p2 hy) nc).unique ⟨ord_conj cw (hz i), p3⟩
        ⟨ord_conj cw' (hz j), q3⟩
      obtain rfl := (rep w (ord_conj cw (hz i))).unique cw cw'
      rfl
    · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
      have cu : IsConj x u := isConj_iff.mpr hu
      have cv : IsConj y v := isConj_iff.mpr hv
      obtain ⟨w, ⟨w2, wp⟩, -⟩ := between (ord_conj cu hx) (ord_conj cv hy)
        fun c => h ((cu.trans c).trans cv.symm)
      obtain ⟨i, hi, -⟩ := rep w w2
      exact ⟨⟨i, ⟨w, isConj_iff.mp hi⟩, ⟨(u, v), cu, cv, wp⟩⟩, rfl⟩
  rw [← Nat.card_prod, ← Nat.card_congr e, Nat.card_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := Fintype.ofFinite (BrauerFowler.K (z i))
  have same : ∀ w : BrauerFowler.K (z i), Nat.card (Pairs x y w.1) = a x y (z i) :=
    fun w => a_conj (isConj_iff.mpr w.2)
  rw [Nat.card_sigma, Finset.sum_congr rfl fun w _ => same w,
    Finset.sum_const, smul_eq_mul, Finset.card_univ, Nat.card_eq_fintype_card]

/-- The formula. -/
lemma formula [Finite G] {x y : G} (hx : orderOf x = 2) (hy : orderOf y = 2) (h : ¬ IsConj x y)
    {ι : Type*} [Fintype ι] (z : ι → G) (hz : ∀ i, orderOf (z i) = 2)
    (rep : ∀ w : G, orderOf w = 2 → ∃! i, IsConj (z i) w) :
    (Nat.card G : ℚ) = Nat.card (centralizer {x}) * Nat.card (centralizer {y}) *
      ∑ i, (a x y (z i) : ℚ) / Nat.card (centralizer {z i}) := by
  have pos : ∀ t : G, (Nat.card (centralizer ({t} : Set G)) : ℚ) ≠ 0 := fun t =>
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have size : ∀ t : G, (Nat.card (BrauerFowler.K t) : ℚ) =
      Nat.card G / Nat.card (centralizer ({t} : Set G)) := fun t => by
    rw [eq_div_iff (pos t)]; exact_mod_cast BrauerFowler.card_K t
  have g : (Nat.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have c : (Nat.card (BrauerFowler.K x) : ℚ) * Nat.card (BrauerFowler.K y) =
      ∑ i, (Nat.card (BrauerFowler.K (z i)) : ℚ) * a x y (z i) := by
    exact_mod_cast count hx hy h z hz rep
  simp only [size] at c
  have s : ∑ i, (Nat.card G : ℚ) / Nat.card (centralizer ({z i} : Set G)) * a x y (z i) =
      Nat.card G * ∑ i, (a x y (z i) : ℚ) / Nat.card (centralizer {z i}) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [s] at c
  have := pos x
  have := pos y
  field_simp at c
  linarith

open Equiv
section example_S4
/-- The transposition `(1 2)` and the product `(1 2)(3 4)`, on the numbers 0 to 3. -/
abbrev s : Perm (Fin 4) := swap 0 1
abbrev d : Perm (Fin 4) := swap 0 1 * swap 2 3

lemma conj_s : ∀ u : Perm (Fin 4), IsConj s u ↔ u ∈ ({swap 0 1, swap 0 2, swap 0 3, swap 1 2,
    swap 1 3, swap 2 3} : Finset (Perm (Fin 4))) := by
  simp only [isConj_iff]; decide +kernel

lemma conj_d : ∀ u : Perm (Fin 4), IsConj d u ↔ u ∈ ({swap 0 1 * swap 2 3, swap 0 2 * swap 1 3,
    swap 0 3 * swap 1 2} : Finset (Perm (Fin 4))) := by
  simp only [isConj_iff]; decide +kernel

lemma mem_powers (g z : Perm (Fin 4)) : z ∈ zpowers g ↔ ∃ k : Fin 12, g ^ (k : ℕ) = z := by
  have e : ∀ g : Perm (Fin 4), g ^ 12 = 1 := by decide +kernel
  constructor
  · intro h
    obtain ⟨k, rfl⟩ := (isOfFinOrder_of_finite g).mem_zpowers_iff_mem_range_orderOf.mp h |>
      Finset.mem_image.mp |>.imp fun _ h => h.2
    exact ⟨⟨k % 12, Nat.mod_lt _ (by norm_num)⟩, (pow_eq_pow_mod k (e g)).symm⟩
  · rintro ⟨k, rfl⟩; exact npow_mem_zpowers _ _

/-- The pairs counted by `a(z)` in the example, as a finite set. -/
def pairs (z : Perm (Fin 4)) : Finset (Perm (Fin 4) × Perm (Fin 4)) :=
  (({swap 0 1, swap 0 2, swap 0 3, swap 1 2, swap 1 3, swap 2 3} : Finset (Perm (Fin 4))) ×ˢ
    ({swap 0 1 * swap 2 3, swap 0 2 * swap 1 3, swap 0 3 * swap 1 2} : Finset (Perm (Fin 4)))).filter
    fun p => ∃ k : Fin 12, (p.1 * p.2) ^ (k : ℕ) = z

lemma pairs_eq (z : Perm (Fin 4)) : Pairs s d z = pairs z := by
  ext p
  simp only [Pairs, pairs, Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_product, conj_s, conj_d,
    mem_powers, and_assoc]

lemma pairs_s : pairs s = {(swap 2 3, d)} := by decide +kernel

lemma pairs_d : pairs d = {(swap 0 1, swap 0 2 * swap 1 3), (swap 0 1, swap 0 3 * swap 1 2),
    (swap 2 3, swap 0 2 * swap 1 3), (swap 2 3, swap 0 3 * swap 1 2)} := by decide +kernel

lemma card_centralizer (t : Perm (Fin 4)) : Nat.card (centralizer {t}) =
    (Finset.univ.filter fun g : Perm (Fin 4) => g * t = t * g).card := by
  rw [← Nat.card_eq_card_toFinset (s := {g : Perm (Fin 4) | g * t = t * g}) |>.trans
    (congrArg _ (by ext; simp))]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun g => mem_centralizer_singleton_iff)

/-- The example: `(1 2)` and `(1 2)(3 4)` are involutions of `S₄` that are not conjugate, every
involution is conjugate to exactly one of them, their centralisers have the orders 4 and 8, the
pairs are those of the prose, and the formula gives 24. -/
lemma example_S4 : orderOf s = 2 ∧ orderOf d = 2 ∧ ¬ IsConj s d ∧
    (∀ w : Perm (Fin 4), orderOf w = 2 → ∃! i : Fin 2, IsConj (![s, d] i) w) ∧
    Nat.card (centralizer {s}) = 4 ∧ Nat.card (centralizer {d}) = 8 ∧
    Pairs s d s = {(swap 2 3, d)} ∧
    Pairs s d d = {(swap 0 1, swap 0 2 * swap 1 3), (swap 0 1, swap 0 3 * swap 1 2),
      (swap 2 3, swap 0 2 * swap 1 3), (swap 2 3, swap 0 3 * swap 1 2)} ∧
    a s d s = 1 ∧ a s d d = 4 ∧
    (Nat.card (Perm (Fin 4)) : ℚ) = 4 * 8 * (1 / 4 + 4 / 8) := by
  have two : ∀ w : Perm (Fin 4), orderOf w = 2 ↔ w * w = 1 ∧ w ≠ 1 := fun w => by
    rw [orderOf_eq_prime_iff, pow_two]
  refine ⟨(two _).mpr (by decide +kernel), (two _).mpr (by decide +kernel), ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · rw [conj_s]; decide +kernel
  · have key : ∀ w : Perm (Fin 4), w * w = 1 ∧ w ≠ 1 →
        (IsConj s w ∧ ¬ IsConj d w) ∨ (IsConj d w ∧ ¬ IsConj s w) := by
      simp only [conj_s, conj_d]; decide +kernel
    intro w hw
    rcases key w ((two w).mp hw) with ⟨h, n⟩ | ⟨h, n⟩
    · exact ⟨0, h, fun i hi => by fin_cases i; · rfl
                                  · exact (n hi).elim⟩
    · exact ⟨1, h, fun i hi => by fin_cases i; · exact (n hi).elim
                                  · rfl⟩
  · rw [card_centralizer]; decide +kernel
  · rw [card_centralizer]; decide +kernel
  · rw [pairs_eq, pairs_s]; simp
  · rw [pairs_eq, pairs_d]; simp
  · rw [a, pairs_eq, Nat.card_coe_set_eq, Set.ncard_coe_finset]; decide +kernel
  · rw [a, pairs_eq, Nat.card_coe_set_eq, Set.ncard_coe_finset]; decide +kernel
  · rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; norm_num [Nat.factorial]

end example_S4

/-- grp.small-simple.order-formula.proof. Let `x` and `y` be involutions of the finite group `G`
that are not conjugate, and let the `z i` contain exactly one involution from each class. (a) The
formula for the order of `G`. (b) Two involutions that are not conjugate have exactly one involution
among the powers of their product. (c) The pairs counted by `a(z)` lie in the centraliser of `z`.
(d) The example in `S₄`. -/
theorem orderFormula :
    (∀ (G : Type*) [Group G] [Finite G] (x y : G), orderOf x = 2 → orderOf y = 2 → ¬ IsConj x y →
      (∀ (ι : Type*) [Fintype ι] (z : ι → G), (∀ i, orderOf (z i) = 2) →
        (∀ w : G, orderOf w = 2 → ∃! i, IsConj (z i) w) →
        (Nat.card G : ℚ) = Nat.card (centralizer {x}) * Nat.card (centralizer {y}) *
          ∑ i, (a x y (z i) : ℚ) / Nat.card (centralizer {z i})) ∧
      (∃! z, orderOf z = 2 ∧ z ∈ zpowers (x * y)) ∧
      ∀ z : G, orderOf z = 2 → ∀ p ∈ Pairs x y z,
        p.1 ∈ centralizer {z} ∧ p.2 ∈ centralizer {z}) ∧
    (orderOf s = 2 ∧ orderOf d = 2 ∧ ¬ IsConj s d ∧
      (∀ w : Perm (Fin 4), orderOf w = 2 → ∃! i : Fin 2, IsConj (![s, d] i) w) ∧
      Nat.card (centralizer {s}) = 4 ∧ Nat.card (centralizer {d}) = 8 ∧
      Pairs s d s = {(swap 2 3, d)} ∧
      Pairs s d d = {(swap 0 1, swap 0 2 * swap 1 3), (swap 0 1, swap 0 3 * swap 1 2),
        (swap 2 3, swap 0 2 * swap 1 3), (swap 2 3, swap 0 3 * swap 1 2)} ∧
      a s d s = 1 ∧ a s d d = 4 ∧
      (Nat.card (Perm (Fin 4)) : ℚ) = 4 * 8 * (1 / 4 + 4 / 8)) := by
  refine ⟨fun G _ _ x y hx hy h => ⟨fun ι _ z hz rep => formula hx hy h z hz rep,
    between hx hy h, ?_⟩, example_S4⟩
  rintro z hz ⟨u, v⟩ ⟨cu, cv, hp⟩
  exact commutes (ord_conj cu hx) (ord_conj cv hy) hz hp

end Arche.Lessons.SmallSimple.OrderFormula

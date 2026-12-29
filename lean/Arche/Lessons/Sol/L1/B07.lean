import Mathlib

/-!
Certificates for witnesses of false claims about orders of elements and powers.
-/

namespace Arche.Lessons.Sol.L1.B07

/-- In a finite group of order at most 3, two subgroups of the same order are equal,
and the group is cyclic. -/
theorem small_group {G : Type*} [Group G] [Finite G] (hG : Nat.card G ≤ 3) :
    IsCyclic G ∧ ∀ H K : Subgroup G, Nat.card H = Nat.card K → H = K := by
  have hpos : 0 < Nat.card G := Nat.card_pos
  have hcases : Nat.card G = 1 ∨ (Nat.card G).Prime := by
    have : Nat.card G = 1 ∨ Nat.card G = 2 ∨ Nat.card G = 3 := by omega
    rcases this with h | h | h
    · exact Or.inl h
    · exact Or.inr (h ▸ Nat.prime_two)
    · exact Or.inr (h ▸ Nat.prime_three)
  rcases hcases with h1 | hp
  · have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp h1).1
    exact ⟨inferInstance, fun H K _ => Subsingleton.elim _ _⟩
  · have : Fact (Nat.card G).Prime := ⟨hp⟩
    refine ⟨isCyclic_of_prime_card rfl, fun H K hHK => ?_⟩
    rcases H.eq_bot_or_eq_top_of_prime_card with rfl | rfl <;>
      rcases K.eq_bot_or_eq_top_of_prime_card with rfl | rfl
    · rfl
    · rw [Subgroup.card_bot, Subgroup.card_top] at hHK
      exact absurd hHK.symm hp.ne_one
    · rw [Subgroup.card_bot, Subgroup.card_top] at hHK
      exact absurd hHK hp.ne_one
    · rfl

/-- The Klein four-group, as the sign changes of the two coordinates. -/
abbrev V := ℤˣ × ℤˣ

def va : V := (-1, 1)
def vb : V := (1, -1)
def vc : V := (-1, -1)

theorem V_card : Nat.card V = 4 := by
  rw [Nat.card_eq_fintype_card]; decide

theorem V_sq (x : V) : x ^ 2 = 1 := by
  revert x; decide

theorem V_order (x : V) (hx : x ≠ 1) : orderOf x = 2 :=
  orderOf_eq_prime (V_sq x) hx

theorem V_zpowers_card (x : V) (hx : x ≠ 1) : Nat.card (Subgroup.zpowers x) = 2 := by
  rw [Nat.card_zpowers, V_order x hx]

theorem V_mem_zpowers (x y : V) (h : y ∈ Subgroup.zpowers x) : y = 1 ∨ y = x := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp h
  have hsq : x ^ (2 : ℤ) = 1 := by
    rw [zpow_two, ← pow_two, V_sq]
  rcases Int.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · left
    rw [hm, ← two_mul, zpow_mul, hsq, one_zpow]
  · right
    rw [hm, zpow_add, zpow_mul, hsq, one_zpow, one_mul, zpow_one]

theorem V_subgroups_two (H : Subgroup V) :
    Nat.card H = 2 ↔
      H = Subgroup.zpowers va ∨ H = Subgroup.zpowers vb ∨ H = Subgroup.zpowers vc := by
  constructor
  · intro h
    have hne : H ≠ ⊥ := by
      rintro rfl
      rw [Subgroup.card_bot] at h
      omega
    obtain ⟨⟨x, hxH⟩, hx⟩ := H.ne_bot_iff_exists_ne_one.mp hne
    have hx1 : x ≠ 1 := fun h => hx (Subtype.ext h)
    have hle : Subgroup.zpowers x ≤ H := Subgroup.zpowers_le.mpr hxH
    have heq : Subgroup.zpowers x = H :=
      Subgroup.eq_of_le_of_card_ge hle (by rw [h, V_zpowers_card _ hx1])
    have : x = va ∨ x = vb ∨ x = vc := by
      have key : ∀ y : V, y ≠ 1 → y = va ∨ y = vb ∨ y = vc := by
        unfold va vb vc; decide
      exact key _ hx1
    rcases this with h' | h' | h' <;> rw [h'] at heq
    · exact Or.inl heq.symm
    · exact Or.inr (Or.inl heq.symm)
    · exact Or.inr (Or.inr heq.symm)
  · rintro (rfl | rfl | rfl)
    · exact V_zpowers_card _ (by unfold va; decide)
    · exact V_zpowers_card _ (by unfold vb; decide)
    · exact V_zpowers_card _ (by unfold vc; decide)

theorem V_not_le (x y : V) (hx : x ≠ 1) (hxy : x ≠ y) :
    ¬ Subgroup.zpowers x ≤ Subgroup.zpowers y := by
  intro h
  rcases V_mem_zpowers y x (h (Subgroup.mem_zpowers x)) with h' | h'
  · exact hx h'
  · exact hxy h'

/-- grp.foundations.false-one-subgroup-per-order-abelian.witness -/
theorem one_subgroup_per_order_witness :
    (∀ x y : V, x * y = y * x) ∧
    (∀ H : Subgroup V, Nat.card H = 2 ↔
      H = Subgroup.zpowers va ∨ H = Subgroup.zpowers vb ∨ H = Subgroup.zpowers vc) ∧
    (Subgroup.zpowers va ≠ Subgroup.zpowers vb ∧ Subgroup.zpowers va ≠ Subgroup.zpowers vc ∧
      Subgroup.zpowers vb ≠ Subgroup.zpowers vc) ∧
    (∀ x : V, x ^ 2 = 1) ∧ Nat.card {x : V | x ^ 2 = 1} = 4 ∧
    (∀ (H : Subgroup V) (x : V), x ∈ H → x ^ Nat.card H = 1) ∧
    (Nat.card (Subgroup.zpowers va) ∣ Nat.card (Subgroup.zpowers vb) ∧
      Nat.card (Subgroup.zpowers vb) ∣ Nat.card (Subgroup.zpowers va) ∧
      ¬ Subgroup.zpowers va ≤ Subgroup.zpowers vb ∧
      ¬ Subgroup.zpowers vb ≤ Subgroup.zpowers va) ∧
    (∀ (G : Type) [Group G] [Finite G], Nat.card G ≤ 3 →
      IsCyclic G ∧ ∀ H K : Subgroup G, Nat.card H = Nat.card K → H = K) ∧
    ¬ (∀ (G : Type) [CommGroup G] (H K : Subgroup G), Nat.card H = Nat.card K → H = K) := by
  have ha : va ≠ 1 := by unfold va; decide
  have hb : vb ≠ 1 := by unfold vb; decide
  have hc : vc ≠ 1 := by unfold vc; decide
  have hab : va ≠ vb := by unfold va vb; decide
  have hac : va ≠ vc := by unfold va vc; decide
  have hbc : vb ≠ vc := by unfold vb vc; decide
  have nab : Subgroup.zpowers va ≠ Subgroup.zpowers vb :=
    fun h => V_not_le va vb ha hab h.le
  refine ⟨mul_comm, V_subgroups_two, ⟨nab, fun h => V_not_le va vc ha hac h.le,
    fun h => V_not_le vb vc hb hbc h.le⟩, V_sq, ?_, ?_, ?_, fun G _ _ h => small_group h, ?_⟩
  · have : {x : V | x ^ 2 = 1} = Set.univ := Set.eq_univ_of_forall V_sq
    rw [this, Nat.card_congr (Equiv.Set.univ V), V_card]
  · intro H x hx
    exact congrArg Subtype.val (pow_card_eq_one' (G := H) (x := ⟨x, hx⟩))
  · rw [V_zpowers_card _ ha, V_zpowers_card _ hb]
    exact ⟨dvd_rfl, dvd_rfl, V_not_le va vb ha hab, V_not_le vb va hb hab.symm⟩
  · intro h
    exact nab (h V _ _ (by rw [V_zpowers_card _ ha, V_zpowers_card _ hb]))

/-- grp.foundations.false-order-divisible-by-four-gives-order-four.witness -/
theorem order_four_witness :
    Nat.card V = 4 ∧ (∀ x : V, x ≠ 1 → orderOf x = 2) ∧ (∀ x : V, orderOf x ≠ 4) ∧
    (∀ x : V, x ^ 4 = 1) ∧
    (∀ (G : Type) [Group G] (g : G), g ^ 4 = 1 →
      orderOf g = 1 ∨ orderOf g = 2 ∨ orderOf g = 4) ∧
    Nat.card (ZMod 15)ˣ = 8 ∧ (∀ x : (ZMod 15)ˣ, orderOf x ≠ 8) ∧
    ¬ (∀ (G : Type) [Group G] [Finite G], 4 ∣ Nat.card G → ∃ g : G, orderOf g = 4) := by
  have h4 : ∀ x : V, orderOf x ≠ 4 := by
    intro x h
    have := Nat.le_of_dvd two_pos (orderOf_dvd_of_pow_eq_one (V_sq x))
    omega
  refine ⟨V_card, V_order, h4, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    have e : x ^ 4 = (x ^ 2) ^ 2 := by rw [← pow_mul]
    rw [e, V_sq x, V_sq]
  · intro G _ g hg
    have hd : orderOf g ∣ 4 := orderOf_dvd_of_pow_eq_one hg
    have hle := Nat.le_of_dvd (by norm_num) hd
    interval_cases h : orderOf g <;> omega
  · rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]; decide
  · intro x h
    have key : ∀ y : (ZMod 15)ˣ, y ^ 4 = 1 := by decide
    have := Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one (key x))
    omega
  · intro h
    obtain ⟨g, hg⟩ := h V (by rw [V_card])
    exact h4 g hg

/-- grp.foundations.false-order-lcm-forces-trivial-intersection.witness -/
theorem lcm_intersection_witness :
    let a : Multiplicative (ZMod 4) := Multiplicative.ofAdd 1
    let b : Multiplicative (ZMod 4) := Multiplicative.ofAdd 2
    orderOf a = 4 ∧ orderOf b = 2 ∧ a * b = Multiplicative.ofAdd 3 ∧
    orderOf (a * b) = 4 ∧ Nat.lcm (orderOf a) (orderOf b) = 4 ∧
    (∀ x, x ∈ Subgroup.zpowers a ⊓ Subgroup.zpowers b ↔
      x = Multiplicative.ofAdd 0 ∨ x = Multiplicative.ofAdd 2) ∧
    Nat.lcm (orderOf a) (orderOf b) /
      Nat.card (Subgroup.zpowers a ⊓ Subgroup.zpowers b : Subgroup (Multiplicative (ZMod 4)))
      = 2 ∧
    ¬ (∀ (G : Type) [Group G] (a b : G), a * b = b * a →
      orderOf (a * b) = Nat.lcm (orderOf a) (orderOf b) →
      Subgroup.zpowers a ⊓ Subgroup.zpowers b = ⊥) := by
  intro a b
  have ha : orderOf a = 4 := by
    simp only [a, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
  have hb : orderOf b = 2 :=
    orderOf_eq_prime (by decide) (by decide)
  have hab : orderOf (a * b) = 4 := by
    have : orderOf (a * b) = 2 ^ (1 + 1) :=
      orderOf_eq_prime_pow (by decide) (by decide)
    simpa using this
  have hl : Nat.lcm (orderOf a) (orderOf b) = 4 := by rw [ha, hb]; decide
  have htop : Subgroup.zpowers a = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, ha, Nat.card_eq_fintype_card]; rfl
  have hmem : ∀ x : Multiplicative (ZMod 4), x ∈ Subgroup.zpowers b ↔
      x = Multiplicative.ofAdd 0 ∨ x = Multiplicative.ofAdd 2 := by
    intro x
    constructor
    · intro hx
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
      have hsq : b ^ (2 : ℤ) = 1 := by
        rw [zpow_two]; decide
      rcases Int.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
      · left
        rw [hm, ← two_mul, zpow_mul, hsq, one_zpow]; rfl
      · right
        rw [hm, zpow_add, zpow_mul, hsq, one_zpow, one_mul, zpow_one]
    · rintro (rfl | rfl)
      · exact one_mem _
      · exact Subgroup.mem_zpowers b
  have hinf : Subgroup.zpowers a ⊓ Subgroup.zpowers b = Subgroup.zpowers b := by
    rw [htop, top_inf_eq]
  refine ⟨ha, hb, by decide, hab, hl, ?_, ?_, ?_⟩
  · intro x
    rw [hinf, hmem]
  · rw [hl, hinf, Nat.card_zpowers, hb]
  · intro h
    have h0 := h (Multiplicative (ZMod 4)) a b (mul_comm a b) (by rw [hab, hl])
    rw [hinf, Subgroup.zpowers_eq_bot] at h0
    rw [h0, orderOf_one] at hb
    omega

/-- grp.foundations.false-order-of-power-is-n-over-k.witness -/
theorem n_over_k_witness :
    addOrderOf (1 : ZMod 6) = 6 ∧ (4 : ℕ) • (1 : ZMod 6) = 4 ∧
    addOrderOf (4 : ZMod 6) = 3 ∧ ¬ (4 ∣ 6) ∧ 6 / Nat.gcd 6 4 = 3 ∧
    (∀ (G : Type) [Group G] (g : G) (n k : ℕ), orderOf g = n → 0 < n → 1 ≤ k →
      (∀ m : ℕ, (g ^ k) ^ m = 1 ↔ n ∣ m * k) ∧
      orderOf (g ^ k) = n / Nat.gcd n k ∧ (Nat.gcd n k = k ↔ k ∣ n) ∧
      ((orderOf (g ^ k) : ℚ) = (n : ℚ) / (k : ℚ) ↔ k ∣ n)) ∧
    (∀ (G : Type) [Group G] (g : G), orderOf (g ^ (-1 : ℤ)) = orderOf g ∧
      orderOf (g ^ 0) = 1) ∧
    ¬ (∀ (G : Type) [Group G] (g : G) (n k : ℕ), orderOf g = n →
      (orderOf (g ^ k) : ℚ) = (n : ℚ) / (k : ℚ)) := by
  have h1 : addOrderOf (1 : ZMod 6) = 6 := ZMod.addOrderOf_one 6
  have h4 : addOrderOf (4 : ZMod 6) = 3 :=
    addOrderOf_eq_prime (by decide) (by decide)
  refine ⟨h1, by decide, h4, by decide, by decide, ?_, ?_, ?_⟩
  · intro G _ g n k hg hn hk
    have quot : ((n / Nat.gcd n k : ℕ) : ℚ) = (n : ℚ) / (k : ℚ) ↔ k ∣ n := by
      have hd : ((Nat.gcd n k : ℕ) : ℚ) ≠ 0 := by
        exact_mod_cast (Nat.gcd_pos_of_pos_left k hn).ne'
      have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
      have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
      rw [← Nat.gcd_eq_right_iff_dvd, Nat.cast_div (Nat.gcd_dvd_left n k) hd,
        div_eq_div_iff hd hk0, mul_right_inj' hn0, Nat.cast_inj]
      exact eq_comm
    refine ⟨fun m => ?_, ?_, Nat.gcd_eq_right_iff_dvd, ?_⟩
    rotate_left 2
    · rw [orderOf_pow' g (by omega), hg]; exact quot
    · rw [← pow_mul, mul_comm, ← hg, orderOf_dvd_iff_pow_eq_one]
    · rw [orderOf_pow' g (by omega), hg]
  · intro G _ g
    rw [zpow_neg_one, orderOf_inv, pow_zero, orderOf_one]
    exact ⟨rfl, rfl⟩
  · intro h
    have h' := h (Multiplicative (ZMod 6)) (Multiplicative.ofAdd 1) 6 4
      (by rw [orderOf_ofAdd_eq_addOrderOf, h1])
    have e : (Multiplicative.ofAdd (1 : ZMod 6)) ^ 4 = Multiplicative.ofAdd 4 := by decide
    rw [e, orderOf_ofAdd_eq_addOrderOf, h4] at h'
    norm_num at h'

/-- grp.foundations.false-order-of-power-is-quotient.witness -/
theorem power_same_order_witness :
    addOrderOf (1 : ZMod 4) = 4 ∧ (2 : ℕ) • (1 : ZMod 4) = 2 ∧ addOrderOf (2 : ZMod 4) = 2 ∧
    (∀ n : ℕ, 0 < n →
      ((∀ k m : ℤ, (n : ℤ) ∣ k * m → ¬ (n : ℤ) ∣ k → (n : ℤ) ∣ m) ↔ n = 1 ∨ n.Prime)) ∧
    (∀ n : ℕ, 0 < n →
      ((∀ (G : Type) [Group G] (g : G), orderOf g = n → ∀ k, 0 < k → k < n →
        orderOf (g ^ k) = n) ↔ ∀ k, 0 < k → k < n → Nat.Coprime n k)) ∧
    (∀ n : ℕ, 0 < n → ((∀ k, 0 < k → k < n → Nat.Coprime n k) ↔ n = 1 ∨ n.Prime)) ∧
    ¬ (∀ (G : Type) [Group G] (g : G) (n : ℕ), orderOf g = n → ∀ k, 0 < k → k < n →
      orderOf (g ^ k) = n) := by
  have h1 : addOrderOf (1 : ZMod 4) = 4 := ZMod.addOrderOf_one 4
  have h2 : addOrderOf (2 : ZMod 4) = 2 :=
    addOrderOf_eq_prime (by decide) (by decide)
  have hcop : ∀ n : ℕ, 0 < n →
      ((∀ k, 0 < k → k < n → Nat.Coprime n k) ↔ n = 1 ∨ n.Prime) := by
    intro n hn
    constructor
    · intro h
      by_cases h1' : n = 1
      · exact Or.inl h1'
      right
      rw [Nat.prime_def_lt]
      refine ⟨by omega, fun m hm hmn => ?_⟩
      have hm0 : 0 < m := Nat.pos_of_dvd_of_pos hmn hn
      have := h m hm0 hm
      rwa [Nat.Coprime, Nat.gcd_eq_right hmn] at this
    · rintro (rfl | hp) k hk hkn
      · omega
      · exact (hp.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt hk hkn)
  refine ⟨h1, by decide, h2, ?_, ?_, hcop, ?_⟩
  · intro n hn
    constructor
    · intro h
      rw [← hcop n hn]
      intro k hk hkn
      have hd : Nat.gcd n k ∣ n := Nat.gcd_dvd_left n k
      have hnk : ¬ (n : ℤ) ∣ (k : ℤ) := by
        rw [Int.natCast_dvd_natCast]
        exact Nat.not_dvd_of_pos_of_lt hk hkn
      have hmul : (n : ℤ) ∣ (k : ℤ) * ((n / Nat.gcd n k : ℕ) : ℤ) := by
        rw [← Nat.cast_mul, Int.natCast_dvd_natCast]
        refine ⟨k / Nat.gcd n k, ?_⟩
        rw [← Nat.mul_div_assoc _ hd, ← Nat.mul_div_assoc _ (Nat.gcd_dvd_right n k),
          mul_comm k n]
      have hm := h k _ hmul hnk
      rw [Int.natCast_dvd_natCast] at hm
      have hg0 : 0 < Nat.gcd n k := Nat.gcd_pos_of_pos_left k hn
      have hq : 0 < n / Nat.gcd n k :=
        Nat.div_pos (Nat.le_of_dvd hn hd) hg0
      have hle := Nat.le_of_dvd hq hm
      by_contra hc
      have : 1 < Nat.gcd n k := by
        unfold Nat.Coprime at hc; omega
      have := Nat.div_lt_self hn this
      omega
    · rintro (rfl | hp) k m hkm hk
      · exact one_dvd _
      · exact ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hkm).resolve_left hk
  · intro n hn
    constructor
    · intro h k hk hkn
      have : NeZero n := ⟨by omega⟩
      have hg : orderOf (Multiplicative.ofAdd (1 : ZMod n)) = n := by
        rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
      have := h (Multiplicative (ZMod n)) _ hg k hk hkn
      rw [orderOf_pow' _ (by omega), hg, Nat.div_eq_self] at this
      rcases this with h0 | h0
      · omega
      · exact h0
    · intro h G _ g hg k hk hkn
      rw [orderOf_pow' _ (by omega), hg, h k hk hkn, Nat.div_one]
  · intro h
    have h' := h (Multiplicative (ZMod 4)) (Multiplicative.ofAdd 1) 4
      (by rw [orderOf_ofAdd_eq_addOrderOf, h1]) 2 (by norm_num) (by norm_num)
    have e : (Multiplicative.ofAdd (1 : ZMod 4)) ^ 2 = Multiplicative.ofAdd 2 := by decide
    rw [e, orderOf_ofAdd_eq_addOrderOf, h2] at h'
    omega

/-- grp.foundations.false-order-of-product-divides-lcm.witness -/
theorem product_lcm_witness :
    let a : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let b : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    orderOf a = 2 ∧ orderOf b = 2 ∧
    ((a * b) 0 = 1 ∧ (a * b) 1 = 2 ∧ (a * b) 2 = 0) ∧ orderOf (a * b) = 3 ∧
    Nat.lcm (orderOf a) (orderOf b) = 2 ∧ ¬ (3 ∣ 2) ∧ a * b ≠ b * a ∧
    (((a * b) ^ 2) 0 = 2 ∧ ((a * b) ^ 2) 2 = 1 ∧ ((a * b) ^ 2) 1 = 0) ∧
    (a * b) ^ 2 ≠ 1 ∧ a ^ 2 * b ^ 2 = 1 ∧
    ¬ (∀ (G : Type) [Group G] (a b : G),
      orderOf (a * b) ∣ Nat.lcm (orderOf a) (orderOf b)) := by
  intro a b
  have ha : orderOf a = 2 := orderOf_eq_prime (by decide) (by decide)
  have hb : orderOf b = 2 := orderOf_eq_prime (by decide) (by decide)
  have hab : orderOf (a * b) = 3 := orderOf_eq_prime (by decide) (by decide)
  have hl : Nat.lcm (orderOf a) (orderOf b) = 2 := by rw [ha, hb]; decide
  refine ⟨ha, hb, by decide, hab, hl, by decide, by decide, by decide, by decide,
    by decide, ?_⟩
  intro h
  have := h (Equiv.Perm (Fin 3)) a b
  rw [hab, hl] at this
  omega

/-- grp.foundations.false-order-of-root.witness -/
theorem order_of_root_witness :
    addOrderOf (1 : ZMod 3) = 3 ∧ (2 : ℕ) • (1 : ZMod 3) = 2 ∧ addOrderOf (2 : ZMod 3) = 3 ∧
    (∀ (G : Type) [Group G] (g : G) (k m : ℕ), 1 ≤ k → 0 < m → orderOf (g ^ k) = m →
      g ^ (k * m) = 1 ∧ 0 < orderOf g ∧ orderOf g ∣ k * m ∧
      m = orderOf g / Nat.gcd (orderOf g) k ∧ orderOf g = m * Nat.gcd (orderOf g) k ∧
      (orderOf g = k * m ↔ Nat.gcd (orderOf g) k = k) ∧
      (Nat.gcd (orderOf g) k = k ↔ k ∣ orderOf g)) ∧
    ¬ (∀ (G : Type) [Group G] (g : G) (k m : ℕ), 1 ≤ k → 0 < m → orderOf (g ^ k) = m →
      orderOf g = k * m) := by
  have h1 : addOrderOf (1 : ZMod 3) = 3 := ZMod.addOrderOf_one 3
  have h2 : addOrderOf (2 : ZMod 3) = 3 :=
    addOrderOf_eq_prime (by decide) (by decide)
  refine ⟨h1, by decide, h2, ?_, ?_⟩
  · intro G _ g k m hk hm h
    have hpow : g ^ (k * m) = 1 := by rw [pow_mul, ← h, pow_orderOf_eq_one]
    have hdvd : orderOf g ∣ k * m := orderOf_dvd_of_pow_eq_one hpow
    have hpos : 0 < orderOf g := by
      refine Nat.pos_of_ne_zero fun h0 => ?_
      rw [h0, zero_dvd_iff] at hdvd
      rcases Nat.mul_eq_zero.mp hdvd with h' | h' <;> omega
    have hq : m = orderOf g / Nat.gcd (orderOf g) k := by
      rw [← h, orderOf_pow' g (by omega)]
    have hmul : orderOf g = m * Nat.gcd (orderOf g) k := by
      rw [hq, Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
    refine ⟨hpow, hpos, hdvd, hq, hmul, ?_, Nat.gcd_eq_right_iff_dvd⟩
    constructor
    · intro e
      have : m * Nat.gcd (orderOf g) k = m * k := by
        rw [← hmul, e, mul_comm]
      exact Nat.eq_of_mul_eq_mul_left hm this
    · intro e
      rw [e, mul_comm] at hmul
      exact hmul
  · intro h
    have e : (Multiplicative.ofAdd (1 : ZMod 3)) ^ 2 = Multiplicative.ofAdd 2 := by decide
    have := h (Multiplicative (ZMod 3)) (Multiplicative.ofAdd 1) 2 3 (by norm_num) (by norm_num)
      (by rw [e, orderOf_ofAdd_eq_addOrderOf, h2])
    rw [orderOf_ofAdd_eq_addOrderOf, h1] at this
    omega

/-- grp.foundations.false-phi-d-elements-in-any-group.witness -/
theorem phi_elements_witness :
    Nat.card V = 4 ∧ (∀ x : V, x ^ 2 = 1) ∧ (∀ x y : V, x * y = y * x) ∧
    Nat.card {x : V // orderOf x = 2} = 3 ∧ Nat.totient 2 = 1 ∧
    Nat.card {x : V // orderOf x = 4} = 0 ∧ Nat.totient 4 = 2 ∧
    3 = Nat.totient 2 * 3 ∧
    (Subgroup.zpowers va ≠ Subgroup.zpowers vb ∧ Subgroup.zpowers va ≠ Subgroup.zpowers vc ∧
      Subgroup.zpowers vb ≠ Subgroup.zpowers vc ∧ Nat.card (Subgroup.zpowers va) = 2 ∧
      Nat.card (Subgroup.zpowers vb) = 2 ∧ Nat.card (Subgroup.zpowers vc) = 2) ∧
    (∀ H : Subgroup V, Nat.card H = 2 ↔
      H = Subgroup.zpowers va ∨ H = Subgroup.zpowers vb ∨ H = Subgroup.zpowers vc) ∧
    (∀ (G : Type) [Group G] [Finite G], Nat.card G ≤ 3 → IsCyclic G ∧
      ∀ d, d ∣ Nat.card G → Nat.card {x : G // orderOf x = d} = Nat.totient d) ∧
    Nat.card {x : Equiv.Perm (Fin 3) // orderOf x = 2} = 3 ∧
    (∀ x : Equiv.Perm (Fin 3), orderOf x ≠ 6) ∧
    ¬ (∀ (G : Type) [Group G] [Finite G] (d : ℕ), d ∣ Nat.card G →
      Nat.card {x : G // orderOf x = d} = Nat.totient d) := by
  have hV2 : Nat.card {x : V // orderOf x = 2} = 3 := by
    have e : ∀ x : V, orderOf x = 2 ↔ x ≠ 1 := by
      intro x
      refine ⟨fun h h1 => ?_, V_order x⟩
      rw [h1, orderOf_one] at h
      omega
    rw [Nat.card_congr (Equiv.subtypeEquivRight e), Nat.card_eq_fintype_card]
    decide
  have hV4 : Nat.card {x : V // orderOf x = 4} = 0 := by
    have : IsEmpty {x : V // orderOf x = 4} :=
      ⟨fun x => order_four_witness.2.2.1 x.1 x.2⟩
    exact Nat.card_of_isEmpty
  have hS2 : Nat.card {x : Equiv.Perm (Fin 3) // orderOf x = 2} = 3 := by
    have e : ∀ x : Equiv.Perm (Fin 3), orderOf x = 2 ↔ x ^ 2 = 1 ∧ x ≠ 1 := by
      intro x
      refine ⟨fun h => ⟨?_, fun h1 => ?_⟩, fun h => orderOf_eq_prime h.1 h.2⟩
      · rw [← h, pow_orderOf_eq_one]
      · rw [h1, orderOf_one] at h
        omega
    rw [Nat.card_congr (Equiv.subtypeEquivRight e), Nat.card_eq_fintype_card]
    decide
  have hS6 : ∀ x : Equiv.Perm (Fin 3), orderOf x ≠ 6 := by
    intro x h
    have key : ∀ y : Equiv.Perm (Fin 3), y ^ 2 = 1 ∨ y ^ 3 = 1 := by decide
    rcases key x with k | k
    · have := Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one k)
      omega
    · have := Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one k)
      omega
  have hab : va ≠ 1 ∧ vb ≠ 1 ∧ vc ≠ 1 := by unfold va vb vc; decide
  refine ⟨V_card, V_sq, mul_comm, hV2, by decide, hV4, by decide, by decide,
    ⟨one_subgroup_per_order_witness.2.2.1.1, one_subgroup_per_order_witness.2.2.1.2.1,
      one_subgroup_per_order_witness.2.2.1.2.2, V_zpowers_card _ hab.1,
      V_zpowers_card _ hab.2.1, V_zpowers_card _ hab.2.2⟩, V_subgroups_two, ?_, hS2, hS6, ?_⟩
  · intro G _ _ h
    have hc := (small_group h).1
    refine ⟨hc, fun d hd => ?_⟩
    have := Fintype.ofFinite G
    classical
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact IsCyclic.card_orderOf_eq_totient (by rwa [← Nat.card_eq_fintype_card])
  · intro h
    have := h V 2 (by rw [V_card]; norm_num)
    rw [hV2, Nat.totient_two] at this
    omega

/-- grp.foundations.false-power-subgroup-order.witness -/
theorem power_subgroup_order_witness :
    (∀ (G : Type) [Group G] (g : G), (∀ x, x ∈ Subgroup.zpowers g) → orderOf g = 3 →
      orderOf (g ^ 2) = 3 ∧ Subgroup.zpowers (g ^ 2) = ⊤ ∧
      Nat.card (Subgroup.zpowers (g ^ 2)) * 2 ≠ 3) ∧
    (∀ (G : Type) [Group G] (g : G) (n a : ℕ), orderOf g = n → (n = 1 ∨ n = 2) → 1 ≤ a → a ≤ n →
      a ∣ n ∧ Nat.card (Subgroup.zpowers (g ^ a)) * a = n) ∧
    (∀ (G : Type) [Group G] (g : G) (n : ℕ), orderOf g = n → 0 < n →
      Nat.card (Subgroup.zpowers (g ^ (2 * n))) * (2 * n) ≠ n) ∧
    (∀ (G : Type) [Group G] (g : G), orderOf g = 12 →
      orderOf (g ^ 8) = 3 ∧ g ^ 16 = g ^ 4 ∧
      (∀ x, x ∈ Subgroup.zpowers (g ^ 8) ↔ x = 1 ∨ x = g ^ 8 ∨ x = g ^ 4) ∧
      Subgroup.zpowers (g ^ 8) = Subgroup.zpowers (g ^ 4) ∧
      Subgroup.zpowers (g ^ 8) ≠ Subgroup.zpowers g ∧ Subgroup.zpowers (g ^ 8) ≠ ⊤) ∧
    (∀ (G : Type) [Group G] (g : G) (n a : ℕ), orderOf g = n → 0 < a →
      Nat.card (Subgroup.zpowers (g ^ a)) = n / Nat.gcd n a) ∧
    (∀ (G : Type) [Group G] (g : G) (n a : ℕ), orderOf g = n →
      Subgroup.zpowers (g ^ a) = Subgroup.zpowers (g ^ Nat.gcd n a)) ∧
    ¬ (∀ (G : Type) [Group G] (g : G), (∀ x, x ∈ Subgroup.zpowers g) → ∀ n a : ℕ,
      orderOf g = n → 1 ≤ a → a ≤ n → Nat.card (Subgroup.zpowers (g ^ a)) * a = n) := by
  have gen : ∀ (G : Type) [Group G] (g : G) (n a : ℕ), orderOf g = n → 0 < a →
      Nat.card (Subgroup.zpowers (g ^ a)) = n / Nat.gcd n a := by
    intro G _ g n a hg ha
    rw [Nat.card_zpowers, orderOf_pow' g (by omega), hg]
  have three : ∀ (G : Type) [Group G] (g : G), (∀ x, x ∈ Subgroup.zpowers g) → orderOf g = 3 →
      orderOf (g ^ 2) = 3 ∧ Subgroup.zpowers (g ^ 2) = ⊤ ∧
      Nat.card (Subgroup.zpowers (g ^ 2)) * 2 ≠ 3 := by
    intro G _ g hgen hg
    have ho : orderOf (g ^ 2) = 3 := by
      rw [orderOf_pow' g two_ne_zero, hg]
      decide
    refine ⟨ho, ?_, ?_⟩
    · rw [eq_top_iff]
      intro x _
      have hgm : g ∈ Subgroup.zpowers (g ^ 2) := by
        have e : (g ^ 2) ^ 2 = g := by
          rw [← pow_mul, show 2 * 2 = 3 + 1 from rfl, pow_add, ← hg, pow_orderOf_eq_one,
            one_mul, pow_one]
        have := Subgroup.npow_mem_zpowers (g ^ 2) 2
        rwa [e] at this
      exact (Subgroup.zpowers_le.mpr hgm) (hgen x)
    · rw [Nat.card_zpowers, ho]
      omega
  have pg : ∀ (G : Type) [Group G] (g : G) (n a : ℕ), orderOf g = n →
      Subgroup.zpowers (g ^ a) = Subgroup.zpowers (g ^ Nat.gcd n a) := by
    intro G _ g n a hg
    apply le_antisymm
    · rw [Subgroup.zpowers_le]
      have e : (g ^ Nat.gcd n a) ^ (a / Nat.gcd n a) = g ^ a := by
        rw [← pow_mul, Nat.mul_div_cancel' (Nat.gcd_dvd_right n a)]
      rw [← e]
      exact Subgroup.npow_mem_zpowers _ _
    · rw [Subgroup.zpowers_le]
      have hn : g ^ (n : ℤ) = 1 := by rw [zpow_natCast, ← hg, pow_orderOf_eq_one]
      have e : (g ^ a) ^ (Nat.gcdB n a) = g ^ Nat.gcd n a := by
        rw [← zpow_natCast g (Nat.gcd n a), Nat.gcd_eq_gcd_ab, zpow_add, zpow_mul, hn,
          one_zpow, one_mul, zpow_mul, zpow_natCast]
      rw [← e]
      exact Subgroup.zpow_mem_zpowers _ _
  refine ⟨three, ?_, ?_, ?_, gen, pg, ?_⟩
  · intro G _ g n a hg hn ha han
    have hd : a ∣ n := by
      have : a = 1 ∨ a = n := by omega
      rcases this with rfl | rfl
      · exact one_dvd _
      · exact dvd_rfl
    refine ⟨hd, ?_⟩
    rw [gen G g n a hg (by omega), Nat.gcd_eq_right hd, Nat.div_mul_cancel hd]
  · intro G _ g n hg hn
    rw [gen G g n (2 * n) hg (by omega), Nat.gcd_eq_left (dvd_mul_left n 2),
      Nat.div_self hn]
    omega
  · intro G _ g hg
    have ho : orderOf (g ^ 8) = 3 := by
      rw [orderOf_pow' g (by norm_num), hg]
      decide
    have h12 : g ^ 12 = 1 := by rw [← hg, pow_orderOf_eq_one]
    have h16 : g ^ 16 = g ^ 4 := by
      rw [show 16 = 12 + 4 from rfl, pow_add, h12, one_mul]
    have e2 : (g ^ 8) ^ 2 = g ^ 4 := by rw [← pow_mul]; exact h16
    have e4 : (g ^ 4) ^ 2 = g ^ 8 := by rw [← pow_mul]
    have heq : Subgroup.zpowers (g ^ 8) = Subgroup.zpowers (g ^ 4) := by
      apply le_antisymm
      · rw [Subgroup.zpowers_le, ← e4]
        exact Subgroup.npow_mem_zpowers _ _
      · rw [Subgroup.zpowers_le, ← e2]
        exact Subgroup.npow_mem_zpowers _ _
    have hne : Subgroup.zpowers (g ^ 8) ≠ Subgroup.zpowers g := by
      intro h
      have := congrArg (fun H : Subgroup G => Nat.card H) h
      simp only [Nat.card_zpowers, ho, hg] at this
      omega
    have hntop : Subgroup.zpowers (g ^ 8) ≠ ⊤ := by
      intro h
      apply hne
      refine le_antisymm (Subgroup.zpowers_le.mpr (Subgroup.npow_mem_zpowers _ _)) ?_
      rw [h]; exact le_top
    refine ⟨ho, h16, fun x => ?_, heq, hne, hntop⟩
    constructor
    · intro hx
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
      have h3 : (g ^ 8) ^ (3 : ℤ) = 1 := by
        rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast, ← ho, pow_orderOf_eq_one]
      have hk : (g ^ 8) ^ k = (g ^ 8) ^ (k % 3) := by
        conv_lhs => rw [← Int.mul_ediv_add_emod k 3]
        rw [zpow_add, zpow_mul, h3, one_zpow, one_mul]
      have h0 : 0 ≤ k % 3 := Int.emod_nonneg _ (by norm_num)
      have h1 : k % 3 < 3 := Int.emod_lt_of_pos _ (by norm_num)
      have : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
      rcases this with h | h | h <;> rw [hk, h]
      · exact Or.inl (zpow_zero _)
      · exact Or.inr (Or.inl (zpow_one _))
      · right; right
        rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, e2]
    · rintro (rfl | rfl | rfl)
      · exact one_mem _
      · exact Subgroup.mem_zpowers _
      · rw [← e2]
        exact Subgroup.npow_mem_zpowers _ _
  · intro h
    have hg : orderOf (Multiplicative.ofAdd (1 : ZMod 3)) = 3 := by
      rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
    have hgen : ∀ x, x ∈ Subgroup.zpowers (Multiplicative.ofAdd (1 : ZMod 3)) := by
      have : Subgroup.zpowers (Multiplicative.ofAdd (1 : ZMod 3)) = ⊤ := by
        apply Subgroup.eq_top_of_card_eq
        rw [Nat.card_zpowers, hg, Nat.card_eq_fintype_card]; rfl
      intro x
      rw [this]; exact Subgroup.mem_top x
    exact (three _ _ hgen hg).2.2 (h _ _ hgen 3 2 hg (by norm_num) (by norm_num))

/-- The swap of the two points. -/
def ma : Function.End (Fin 2) := fun i => if i = 0 then 1 else 0
/-- The constant map with value the first point. -/
def mb : Function.End (Fin 2) := fun _ => 0
/-- The constant map with value the second point. -/
def mc : Function.End (Fin 2) := fun _ => 1
/-- The constant map with value the first point. -/
def md : Function.End (Fin 2) := fun _ => 0

/-- grp.foundations.false-powers-of-a-product-split.witness -/
theorem powers_split_witness :
    ma * mb = mc ∧ (ma * mb) ^ 2 = mc ∧
    ma ^ 2 = 1 ∧ mb ^ 2 = mb ∧ ma ^ 2 * mb ^ 2 = md ∧
    (ma * mb) ^ 2 ≠ ma ^ 2 * mb ^ 2 ∧ mb * ma = md ∧ mb * ma ≠ ma * mb ∧
    (∀ (X : Type) [Subsingleton X] (f g : Function.End X), f * g = g * f) ∧
    (∀ (G : Type) [Group G] (x y : G), (x * y) ^ 2 = x ^ 2 * y ^ 2 → x * y = y * x) ∧
    ¬ (∀ (M : Type) [Monoid M] (x y : M) (n : ℕ), (x * y) ^ n = x ^ n * y ^ n) := by
  have ext2 : ∀ f g : Function.End (Fin 2), (∀ i : Fin 2, f i = g i) → f = g :=
    fun f g h => funext h
  have h1 : ma * mb = mc := ext2 _ _ (fun i => by fin_cases i <;> rfl)
  have h2 : (ma * mb) ^ 2 = mc := by
    rw [pow_two]; exact ext2 _ _ (fun i => by fin_cases i <;> rfl)
  have h3 : ma ^ 2 = 1 := by rw [pow_two]; exact ext2 _ _ (fun i => by fin_cases i <;> rfl)
  have h4 : mb ^ 2 = mb := by rw [pow_two]; exact ext2 _ _ (fun i => by fin_cases i <;> rfl)
  have h5 : ma ^ 2 * mb ^ 2 = md := by
    rw [h3, h4, one_mul]; rfl
  have h6 : (ma * mb) ^ 2 ≠ ma ^ 2 * mb ^ 2 := by
    rw [h2, h5]
    intro h
    exact absurd (congrFun h 0) (by decide)
  have h7 : mb * ma = md := ext2 _ _ (fun i => by fin_cases i <;> rfl)
  refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_, ?_, ?_, ?_⟩
  · rw [h1, h7]
    intro h
    exact absurd (congrFun h 0) (by decide)
  · intro X _ f g
    funext x
    exact Subsingleton.elim _ _
  · intro G _ x y h
    rw [pow_two, pow_two, pow_two, mul_assoc, mul_assoc] at h
    have h' := mul_left_cancel h
    rw [← mul_assoc, ← mul_assoc] at h'
    exact (mul_right_cancel h').symm
  · intro h
    exact h6 (h (Function.End (Fin 2)) ma mb 2)

end Arche.Lessons.Sol.L1.B07

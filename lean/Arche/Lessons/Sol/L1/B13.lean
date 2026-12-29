import Mathlib

/-!
# Worked solutions: cyclic groups and the counting criterion
-/

namespace Arche.Lessons.Sol.L1.B13

open scoped Quaternion

/-! ## Exercise 3: true or false -/

theorem q8_pow_one (x : QuaternionGroup 2) (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (h : x ^ p = 1) : x = 1 := by
  have h8 : x ^ 8 = 1 := by
    have := pow_card_eq_one (x := x)
    rwa [show Fintype.card (QuaternionGroup 2) = 8 by decide] at this
  have hco : Nat.Coprime p 8 := by
    have h2 : Nat.Coprime p 2 := (Nat.coprime_primes hp Nat.prime_two).2 hp2
    simpa using h2.pow_right 3
  have : orderOf x ∣ Nat.gcd p 8 :=
    Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h) (orderOf_dvd_of_pow_eq_one h8)
  rw [hco.gcd_eq_one, Nat.dvd_one, orderOf_eq_one_iff] at this
  exact this

theorem card_sol_le_of_cyclic {G : Type*} [Group G] [Fintype G] [DecidableEq G] [IsCyclic G]
    (d : ℕ) (hd : 0 < d) : (Finset.univ.filter (fun x : G => x ^ d = 1)).card ≤ d :=
  IsCyclic.card_pow_eq_one_le hd

/-- Atom `x.grp.foundations.cyclic-by-counting.03.solution`. -/
theorem sol03 :
    -- (a) false, with Q8
    ((Finset.univ.filter (fun x : QuaternionGroup 2 => x ^ 2 = 1)).card = 2 ∧
      (∀ p : ℕ, p.Prime → p ≠ 2 →
        (Finset.univ.filter (fun x : QuaternionGroup 2 => x ^ p = 1)).card = 1) ∧
      (∀ x : QuaternionGroup 2, orderOf x ≠ 8) ∧
      (∀ p : ℕ, p.Prime →
        (Finset.univ.filter (fun x : QuaternionGroup 2 => x ^ p = 1)).card ≤ p) ∧
      ¬ IsCyclic (QuaternionGroup 2)) ∧
    -- (b) true
    (∀ (G : Type*) [Group G] [Fintype G] [DecidableEq G],
      (∀ d, d ∣ Fintype.card G →
        (Finset.univ.filter (fun x : G => x ^ d = 1)).card ≤ d) → IsCyclic G) ∧
    -- (c) true
    (∀ (G : Type*) [Group G] [Fintype G] [IsCyclic G] (d : ℕ), 1 ≤ d →
      Nat.card {x : G // x ^ d = 1} = Nat.gcd d (Fintype.card G)) ∧
    -- (d) true
    (∀ (G : Type*) [Group G] [Fintype G] [DecidableEq G],
      (∀ d, d ∣ Fintype.card G →
        (Finset.univ.filter (fun x : G => orderOf x = d)).card = d.totient) → IsCyclic G) ∧
    -- (e) false, with a transposition of S3
    ((orderOf (Equiv.swap (0 : Fin 3) 1) = 2 ∧
      (Finset.univ.filter (fun x : Equiv.Perm (Fin 3) => x ^ 2 = 1)).card = 4) ∧
      (∀ (G : Type*) [Group G] [Fintype G] [DecidableEq G] (g : G),
        orderOf g ≤ (Finset.univ.filter (fun x : G => x ^ orderOf g = 1)).card)) ∧
    -- (f) false, with V4
    ((∀ a b : Multiplicative (ZMod 2 × ZMod 2), a * b = b * a) ∧
      (Finset.univ.filter (fun x : Multiplicative (ZMod 2 × ZMod 2) => x ^ 2 = 1)).card = 4 ∧
      (∀ (G : Type*) [Group G] [Fintype G] [DecidableEq G] (d : ℕ), 0 < d →
        d < (Finset.univ.filter (fun x : G => x ^ d = 1)).card → ¬ IsCyclic G)) := by
  have hodd : ∀ p : ℕ, p.Prime → p ≠ 2 →
      (Finset.univ.filter (fun x : QuaternionGroup 2 => x ^ p = 1)).card = 1 := by
    intro p hp hp2
    rw [Finset.card_eq_one]
    refine ⟨1, ?_⟩
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨q8_pow_one x p hp hp2, fun h => by rw [h, one_pow]⟩
  have h2 : (Finset.univ.filter (fun x : QuaternionGroup 2 => x ^ 2 = 1)).card = 2 := by decide
  have h8 : ∀ x : QuaternionGroup 2, orderOf x ≠ 8 := by
    intro x h
    have h4 : ∀ y : QuaternionGroup 2, y ^ 4 = 1 := by decide
    have := orderOf_dvd_of_pow_eq_one (h4 x)
    rw [h] at this
    exact absurd this (by decide)
  refine ⟨⟨h2, hodd, h8, ?_, ?_⟩, ?_, ?_, ?_, ⟨⟨?_, by decide⟩, ?_⟩,
    ⟨fun a b => mul_comm a b, by decide, ?_⟩⟩
  · intro p hp
    by_cases hp2 : p = 2
    · subst hp2; omega
    · rw [hodd p hp hp2]; exact hp.pos
  · intro h
    obtain ⟨g, hg⟩ := h.exists_ofOrder_eq_natCard
    rw [Nat.card_eq_fintype_card, show Fintype.card (QuaternionGroup 2) = 8 by decide] at hg
    exact h8 g hg
  · intro G _ _ _ h
    apply isCyclic_of_card_pow_eq_one_le
    intro n hn
    have hcard : 0 < Fintype.card G := Fintype.card_pos
    have heq : (Finset.univ.filter (fun x : G => x ^ n = 1)) =
        Finset.univ.filter (fun x : G => x ^ (Nat.gcd n (Fintype.card G)) = 1) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hx
        rw [← orderOf_dvd_iff_pow_eq_one]
        exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hx) orderOf_dvd_card
      · intro hx
        rw [← orderOf_dvd_iff_pow_eq_one] at hx ⊢
        exact hx.trans (Nat.gcd_dvd_left _ _)
    rw [heq]
    exact (h _ (Nat.gcd_dvd_right _ _)).trans (Nat.le_of_dvd hn (Nat.gcd_dvd_left _ _))
  · intro G _ _ _ d _
    let _ : CommGroup G := IsCyclic.commGroup
    have := IsCyclic.card_powMonoidHom_ker G d
    rw [Nat.card_eq_fintype_card (α := G), Nat.gcd_comm] at this
    rw [← this]
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun x => by simp [MonoidHom.mem_ker]))
  · intro G _ _ _ h
    have hφ := h _ dvd_rfl
    have hpos : 0 < (Fintype.card G).totient := Nat.totient_pos.2 Fintype.card_pos
    rw [← hφ, Finset.card_pos] at hpos
    obtain ⟨g, hg⟩ := hpos
    rw [Finset.mem_filter, ← Nat.card_eq_fintype_card] at hg
    exact isCyclic_of_orderOf_eq_card g hg.2
  · exact orderOf_eq_prime (by decide) (by decide)
  · intro G _ _ _ g
    classical
    refine le_of_eq_of_le (Fintype.card_zpowers (x := g)).symm ?_
    refine le_of_eq_of_le (Set.toFinset_card (Subgroup.zpowers g : Set G)).symm ?_
    apply Finset.card_le_card
    intro x hx
    rw [Set.mem_toFinset, SetLike.mem_coe, Subgroup.mem_zpowers_iff] at hx
    obtain ⟨k, rfl⟩ := hx
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow]
  · intro G _ _ _ d hd hlt hc
    exact absurd (card_sol_le_of_cyclic (G := G) d hd) (not_le.2 hlt)

/-! ## Exercise 4: orders mod p -/

theorem order_in_units {p d : ℕ} [Fact p.Prime] (g : (ZMod p)ˣ) (hg : orderOf g = p - 1)
    (hd : d ∣ p - 1) : orderOf (g ^ ((p - 1) / d)) = d := by
  have hp : 0 < p - 1 := by have := (Fact.out : p.Prime).two_le; omega
  have hk : (p - 1) / d ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd hp hd) (Nat.pos_of_dvd_of_pos hd hp)).ne'
  rw [orderOf_pow_of_dvd hk (by rw [hg]; exact Nat.div_dvd_of_dvd hd), hg, Nat.div_div_self hd hp.ne']

/-- Atom `x.grp.foundations.cyclic-by-counting.04.solution`. -/
theorem sol04 :
    -- (a)
    (orderOf (2 : ZMod 3) = 2 ∧ orderOf (2 : ZMod 5) = 4 ∧ orderOf (2 : ZMod 7) = 3 ∧
      orderOf (2 : ZMod 11) = 10 ∧ orderOf (2 : ZMod 13) = 12 ∧ orderOf (2 : ZMod 17) = 8 ∧
      orderOf (2 : ZMod 19) = 18 ∧ orderOf (2 : ZMod 23) = 11 ∧ orderOf (2 : ZMod 29) = 28 ∧
      orderOf (2 : ZMod 31) = 5) ∧
    -- (a), for which of these primes 2 is a primitive root
    ((∀ u : (ZMod 3)ˣ, (u : ZMod 3) = 2 → orderOf u = 3 - 1) ∧
      (∀ u : (ZMod 5)ˣ, (u : ZMod 5) = 2 → orderOf u = 5 - 1) ∧
      (∀ u : (ZMod 7)ˣ, (u : ZMod 7) = 2 → orderOf u ≠ 7 - 1) ∧
      (∀ u : (ZMod 11)ˣ, (u : ZMod 11) = 2 → orderOf u = 11 - 1) ∧
      (∀ u : (ZMod 13)ˣ, (u : ZMod 13) = 2 → orderOf u = 13 - 1) ∧
      (∀ u : (ZMod 17)ˣ, (u : ZMod 17) = 2 → orderOf u ≠ 17 - 1) ∧
      (∀ u : (ZMod 19)ˣ, (u : ZMod 19) = 2 → orderOf u = 19 - 1) ∧
      (∀ u : (ZMod 23)ˣ, (u : ZMod 23) = 2 → orderOf u ≠ 23 - 1) ∧
      (∀ u : (ZMod 29)ˣ, (u : ZMod 29) = 2 → orderOf u = 29 - 1) ∧
      (∀ u : (ZMod 31)ˣ, (u : ZMod 31) = 2 → orderOf u ≠ 31 - 1)) ∧
    -- (b), with all the correct answers
    ((∀ x : ZMod 19, orderOf x = 6 ↔ x = 8 ∨ x = 12) ∧
      (∀ x : ZMod 13, orderOf x = 4 ↔ x = 8 ∨ x = 5) ∧
      (∀ x : ZMod 31, orderOf x = 10 ↔ x = 27 ∨ x = 27 ^ 3 ∨ x = 27 ^ 7 ∨ x = 27 ^ 9) ∧
      (2 : ZMod 19) ^ (18 / 6) = 8 ∧ (2 : ZMod 13) ^ (12 / 4) = 8 ∧
      (3 : ZMod 31) ^ (30 / 10) = 27 ∧ orderOf (3 : ZMod 31) = 30) ∧
    -- (c)
    (∀ (p : ℕ) [Fact p.Prime] (d : ℕ), d ∣ p - 1 →
      (∃ g : (ZMod p)ˣ, orderOf g = p - 1) ∧
      Nat.card {x : (ZMod p)ˣ // orderOf x = d} = d.totient ∧
      ∀ g : (ZMod p)ˣ, orderOf g = p - 1 →
        orderOf (g ^ ((p - 1) / d)) = d ∧
        ∀ x : (ZMod p)ˣ, orderOf x = d ↔
          Subgroup.zpowers x = Subgroup.zpowers (g ^ ((p - 1) / d))) := by
  have key : ∀ {M : Type} [Monoid M] (x : M) (n : ℕ), 0 < n → x ^ n = 1 →
      (∀ m, m < n → 0 < m → x ^ m ≠ 1) → orderOf x = n :=
    fun x n hn h1 h2 => (orderOf_eq_iff hn).2 ⟨h1, h2⟩
  have o3 : orderOf (3 : ZMod 31) = 30 := key _ _ (by norm_num) (by decide) (by decide)
  have table : orderOf (2 : ZMod 3) = 2 ∧ orderOf (2 : ZMod 5) = 4 ∧ orderOf (2 : ZMod 7) = 3 ∧
      orderOf (2 : ZMod 11) = 10 ∧ orderOf (2 : ZMod 13) = 12 ∧ orderOf (2 : ZMod 17) = 8 ∧
      orderOf (2 : ZMod 19) = 18 ∧ orderOf (2 : ZMod 23) = 11 ∧ orderOf (2 : ZMod 29) = 28 ∧
      orderOf (2 : ZMod 31) = 5 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    iterate 10 exact key _ _ (by norm_num) (by decide) (by decide)
  have tr : ∀ (p n : ℕ), orderOf (2 : ZMod p) = n → ∀ u : (ZMod p)ˣ, (u : ZMod p) = 2 →
      orderOf u = n := by
    intro p n h u hu
    rw [← orderOf_units, hu, h]
  obtain ⟨t3, t5, t7, t11, t13, t17, t19, t23, t29, t31⟩ := table
  refine ⟨⟨t3, t5, t7, t11, t13, t17, t19, t23, t29, t31⟩,
    ⟨fun u hu => tr _ _ t3 u hu, fun u hu => tr _ _ t5 u hu,
      fun u hu => by rw [tr _ _ t7 u hu]; decide, fun u hu => tr _ _ t11 u hu,
      fun u hu => tr _ _ t13 u hu, fun u hu => by rw [tr _ _ t17 u hu]; decide,
      fun u hu => tr _ _ t19 u hu, fun u hu => by rw [tr _ _ t23 u hu]; decide,
      fun u hu => tr _ _ t29 u hu, fun u hu => by rw [tr _ _ t31 u hu]; decide⟩,
    ⟨?_, ?_, ?_, by decide, by decide, by decide, o3⟩, ?_⟩
  · intro x
    rw [orderOf_eq_iff (by norm_num)]
    revert x; decide
  · intro x
    rw [orderOf_eq_iff (by norm_num)]
    revert x; decide
  · intro x
    rw [orderOf_eq_iff (by norm_num)]
    revert x; decide
  · intro p _ d hd
    have hcard : Fintype.card (ZMod p)ˣ = p - 1 := ZMod.card_units p
    refine ⟨?_, ?_, fun g hg => ⟨order_in_units g hg hd, fun x => ?_⟩⟩
    · obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
      exact ⟨g, by rw [hg, Nat.card_eq_fintype_card, hcard]⟩
    · rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      exact IsCyclic.card_orderOf_eq_totient (hcard ▸ hd)
    have ho := order_in_units g hg hd
    constructor
    · intro hx
      have hgen : Subgroup.zpowers g = ⊤ := by
        apply Subgroup.eq_top_of_card_eq
        rw [Nat.card_zpowers, hg, Nat.card_eq_fintype_card, hcard]
      obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 (hgen ▸ Subgroup.mem_top x)
      have hp : 0 < p - 1 := by have := (Fact.out : p.Prime).two_le; omega
      have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd hp
      have hxd : g ^ (m * (d : ℤ)) = 1 := by
        rw [zpow_mul, hm, zpow_natCast, ← hx, pow_orderOf_eq_one]
      rw [← orderOf_dvd_iff_zpow_eq_one, hg] at hxd
      have hsplit : ((p - 1 : ℕ) : ℤ) = (((p - 1) / d : ℕ) : ℤ) * (d : ℤ) := by
        exact_mod_cast (Nat.div_mul_cancel hd).symm
      rw [hsplit] at hxd
      have hdiv : (((p - 1) / d : ℕ) : ℤ) ∣ m :=
        Int.dvd_of_mul_dvd_mul_right (by exact_mod_cast hd0.ne') hxd
      obtain ⟨t, ht⟩ := hdiv
      have hmem : x ∈ Subgroup.zpowers (g ^ ((p - 1) / d)) := by
        refine Subgroup.mem_zpowers_iff.2 ⟨t, ?_⟩
        rw [← zpow_natCast, ← zpow_mul, ← ht, hm]
      apply SetLike.coe_injective
      refine Set.eq_of_subset_of_ncard_le (Subgroup.zpowers_le.2 hmem) ?_ (Set.toFinite _)
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
      exact le_of_eq (by
        show Nat.card (Subgroup.zpowers (g ^ ((p - 1) / d))) = Nat.card (Subgroup.zpowers x)
        rw [Nat.card_zpowers, Nat.card_zpowers, ho, hx])
    · intro hx
      rw [← Nat.card_zpowers, hx, Nat.card_zpowers, ho]


/-! ## Exercise 5: the lines of the squeeze proof -/

/-- Atom `x.grp.foundations.cyclic-by-counting.05.solution`. -/
theorem sol05 :
    (∀ (G : Type*) [Group G] [Fintype G] [DecidableEq G],
      (∀ d, d ∣ Fintype.card G →
        (Finset.univ.filter (fun x : G => x ^ d = 1)).card ≤ d) →
      let N : ℕ → ℕ := fun d => (Finset.univ.filter (fun x : G => orderOf x = d)).card;
      let lineA : Prop := (∀ x : G, orderOf x ∣ Fintype.card G) ∧
        Fintype.card G = ∑ d ∈ (Fintype.card G).divisors, N d;
      let lineC : Prop := ∀ d, d ∣ Fintype.card G → ∀ a : G, orderOf a = d →
        ∀ x : G, x ^ d = 1 ↔ x ∈ Subgroup.zpowers a;
      let lineF : Prop :=
        (∀ d, d ∣ Fintype.card G → ∀ a : G, orderOf a = d →
          ∀ x : G, orderOf x = d → Subgroup.zpowers x = Subgroup.zpowers a) ∧
        ∀ d, d ∣ Fintype.card G → (N d = 0 ∨ N d = d.totient) ∧ N d ≤ d.totient;
      let lineE : Prop := Fintype.card G = ∑ d ∈ (Fintype.card G).divisors, N d ∧
        ∑ d ∈ (Fintype.card G).divisors, N d
          ≤ ∑ d ∈ (Fintype.card G).divisors, d.totient ∧
        ∑ d ∈ (Fintype.card G).divisors, d.totient = Fintype.card G;
      let lineB : Prop := (∀ d, d ∣ Fintype.card G → N d = d.totient) ∧
        N (Fintype.card G) = (Fintype.card G).totient ∧ 1 ≤ (Fintype.card G).totient;
      let lineG : Prop := ∀ a : G, orderOf a = Fintype.card G → ∀ x : G, x ∈ Subgroup.zpowers a;
      -- the order of the lines: C, then F; A on its own; F and A, then E; then B, then G
      lineC ∧ (lineC → lineF) ∧ lineA ∧ (lineA → lineF → lineE) ∧ (lineE → lineF → lineB) ∧
        lineG ∧ (lineB → lineG → IsCyclic G)) ∧
    -- line D is false
    ((∀ d : ℕ, d.totient ≤ d) ∧ (∀ d : ℕ, 1 ≤ d → d ≤ d.totient → d = 1)) ∧
    -- line H: the bound at d = n holds in every finite group, and V4 has no element of order 4
    ((∀ (G : Type*) [Group G] [Fintype G] [DecidableEq G],
        (Finset.univ.filter (fun x : G => x ^ Fintype.card G = 1)).card ≤ Fintype.card G) ∧
      Fintype.card (Multiplicative (ZMod 2 × ZMod 2)) = 4 ∧
      (Finset.univ.filter
        (fun x : Multiplicative (ZMod 2 × ZMod 2) => orderOf x = 4)).card = 0) := by
  refine ⟨?_, ⟨Nat.totient_le, ?_⟩, ?_, by decide, ?_⟩
  · intro G _ _ _ h N lineA lineC lineF lineE lineB lineG
    have hA : Fintype.card G = ∑ d ∈ (Fintype.card G).divisors,
        (Finset.univ.filter (fun x : G => orderOf x = d)).card := by
      rw [← Finset.card_univ]
      apply Finset.card_eq_sum_card_fiberwise
      intro x _
      exact Nat.mem_divisors.2 ⟨orderOf_dvd_card, Fintype.card_ne_zero⟩
    have hC : ∀ d, d ∣ Fintype.card G → ∀ a : G, orderOf a = d →
        ∀ x : G, x ^ d = 1 ↔ x ∈ Subgroup.zpowers a := by
      intro d hd a ha x
      classical
      have hsub : (Subgroup.zpowers a : Set G).toFinset ⊆
          Finset.univ.filter (fun x : G => x ^ d = 1) := by
        intro y hy
        rw [Set.mem_toFinset, SetLike.mem_coe, Subgroup.mem_zpowers_iff] at hy
        obtain ⟨k, rfl⟩ := hy
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← ha,
          pow_orderOf_eq_one, one_zpow]
      have heq := Finset.eq_of_subset_of_card_le hsub (by
        refine (h d hd).trans (le_of_eq ?_)
        rw [Set.toFinset_card, ← ha]
        exact (Fintype.card_zpowers (x := a)).symm)
      have := Finset.ext_iff.1 heq x
      rw [Set.mem_toFinset, Finset.mem_filter] at this
      simp only [Finset.mem_univ, true_and, SetLike.mem_coe] at this
      exact this.symm
    have hF : lineC → ∀ d, d ∣ Fintype.card G → ∀ a : G, orderOf a = d →
        ∀ x : G, orderOf x = d → Subgroup.zpowers x = Subgroup.zpowers a := by
      intro hC d hd a ha x hx
      have hmem : x ∈ Subgroup.zpowers a := (hC d hd a ha x).1 (hx ▸ pow_orderOf_eq_one x)
      apply SetLike.coe_injective
      refine Set.eq_of_subset_of_ncard_le (Subgroup.zpowers_le.2 hmem) ?_ (Set.toFinite _)
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
      exact le_of_eq (by
        show Nat.card (Subgroup.zpowers a) = Nat.card (Subgroup.zpowers x)
        rw [Nat.card_zpowers, Nat.card_zpowers, ha, hx])
    have hN : lineC → ∀ d, d ∣ Fintype.card G →
        (Finset.univ.filter (fun x : G => orderOf x = d)).card = 0 ∨
          (Finset.univ.filter (fun x : G => orderOf x = d)).card = d.totient := by
      intro hC d hd
      rcases (Finset.univ.filter (fun x : G => orderOf x = d)).eq_empty_or_nonempty with h0 | ⟨a, ha⟩
      · left; rw [h0, Finset.card_empty]
      right
      rw [Finset.mem_filter] at ha
      have ha := ha.2
      have hcz : Fintype.card (Subgroup.zpowers a) = d := by rw [Fintype.card_zpowers, ha]
      have := IsCyclic.card_orderOf_eq_totient (α := Subgroup.zpowers a) (d := d) (by rw [hcz])
      rw [← this]
      symm
      refine Finset.card_bij (fun x _ => (x : G)) ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_filter] at hx ⊢
        exact ⟨Finset.mem_univ _, by rw [Subgroup.orderOf_coe]; exact hx.2⟩
      · intro x _ y _ hxy
        exact Subtype.ext hxy
      · intro y hy
        rw [Finset.mem_filter] at hy
        have hmem : y ∈ Subgroup.zpowers a := (hC d hd a ha y).1 (hy.2 ▸ pow_orderOf_eq_one y)
        refine ⟨⟨y, hmem⟩, ?_, rfl⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by rw [Subgroup.orderOf_mk]; exact hy.2⟩
    have hCF : lineC → lineF := by
      intro hc
      refine ⟨hF hc, fun d hd => ⟨hN hc d hd, ?_⟩⟩
      rcases hN hc d hd with h0 | h0
      · exact h0.le.trans (Nat.zero_le _)
      · exact h0.le
    have hsum := Nat.sum_totient (Fintype.card G)
    have hE : lineA → lineF → lineE := fun ha hf =>
      ⟨ha.2, Finset.sum_le_sum (fun d hd => (hf.2 d (Nat.dvd_of_mem_divisors hd)).2), hsum⟩
    have hB : lineE → lineF → lineB := by
      intro he hf
      have all : ∀ d, d ∣ Fintype.card G → N d = d.totient := by
        intro d hd
        have := (Finset.sum_eq_sum_iff_of_le
          (fun e he => (hf.2 e (Nat.dvd_of_mem_divisors he)).2)).1 (by rw [← he.1, he.2.2])
        exact this d (Nat.mem_divisors.2 ⟨hd, Fintype.card_ne_zero⟩)
      exact ⟨all, all _ dvd_rfl, Nat.totient_pos.2 Fintype.card_pos⟩
    have hG : lineG := by
      intro a ha x
      have htop : Subgroup.zpowers a = ⊤ := by
        apply Subgroup.eq_top_of_card_eq
        rw [Nat.card_zpowers, ha, Nat.card_eq_fintype_card]
      rw [htop]; trivial
    have hcyc : lineB → lineG → IsCyclic G := by
      intro hb hg
      have h2 : 0 < (Finset.univ.filter (fun x : G => orderOf x = Fintype.card G)).card :=
        Nat.lt_of_lt_of_le hb.2.2 hb.2.1.ge
      obtain ⟨g, hgm⟩ := Finset.card_pos.1 h2
      rw [Finset.mem_filter] at hgm
      exact ⟨g, hg g hgm.2⟩
    exact ⟨hC, hCF, ⟨fun x => orderOf_dvd_card, hA⟩, hE, hB, hG, hcyc⟩
  · intro d hd h
    by_contra hne
    exact absurd (Nat.totient_lt d (by omega)) (not_lt.2 h)
  · intro G _ _ _
    exact Finset.card_le_univ _
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ h
    have h2 : ∀ y : Multiplicative (ZMod 2 × ZMod 2), y ^ 2 = 1 := by decide
    have := orderOf_dvd_of_pow_eq_one (h2 x)
    rw [h] at this
    exact absurd this (by decide)

/-! ## Exercise 6: the step that needs a prime modulus -/

theorem product_rule_iff_prime (m : ℕ) (hm : 1 < m) :
    (∀ a b : ℤ, (m : ℤ) ∣ a * b → (m : ℤ) ∣ a ∨ (m : ℤ) ∣ b) ↔ m.Prime := by
  constructor
  · intro h
    have h0 : (m : ℤ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    have h1 : ¬ IsUnit (m : ℤ) := by
      rw [Int.isUnit_iff_natAbs_eq]; simp; omega
    have hp : Prime (m : ℤ) := ⟨h0, h1, fun a b => h a b⟩
    exact Nat.prime_iff_prime_int.2 hp
  · intro h a b hab
    exact (Nat.prime_iff_prime_int.1 h).dvd_or_dvd hab

/-- Atom `x.grp.foundations.cyclic-by-counting.06.solution`. -/
theorem sol06 :
    -- step (3) fails at x = 3 and x = 5
    (((3 : ℤ) - 1) * (3 + 1) = 2 * 4 ∧ (8 : ℤ) ∣ (3 - 1) * (3 + 1) ∧
      ¬ (8 : ℤ) ∣ 3 - 1 ∧ ¬ (8 : ℤ) ∣ 3 + 1 ∧
      ((5 : ℤ) - 1) * (5 + 1) = 4 * 6 ∧ (8 : ℤ) ∣ (5 - 1) * (5 + 1) ∧
      ¬ (8 : ℤ) ∣ 5 - 1 ∧ ¬ (8 : ℤ) ∣ 5 + 1) ∧
    (∀ x : ZMod 8, x ^ 2 = 1 ↔ x = 1 ∨ x = 3 ∨ x = 5 ∨ x = 7) ∧
    -- steps (1), (2) and the passage from (3) to (4)
    (∀ x : ℤ, x ^ 2 ≡ 1 [ZMOD 8] → (8 : ℤ) ∣ x ^ 2 - 1) ∧
    (∀ x : ℤ, x ^ 2 - 1 = (x - 1) * (x + 1)) ∧
    (∀ x : ℤ, (8 : ℤ) ∣ x - 1 ∨ (8 : ℤ) ∣ x + 1 → x ≡ 1 [ZMOD 8] ∨ x ≡ -1 [ZMOD 8]) ∧
    -- the rule is valid exactly for prime moduli
    (∀ m : ℕ, 1 < m →
      ((∀ a b : ℤ, (m : ℤ) ∣ a * b → (m : ℤ) ∣ a ∨ (m : ℤ) ∣ b) ↔ m.Prime)) ∧
    (∀ m : ℕ, 1 < m → ¬ m.Prime → ∃ u v : ℕ, 1 < u ∧ u ≤ v ∧ v < m ∧ m = u * v ∧
      m ∣ u * v ∧ ¬ m ∣ u ∧ ¬ m ∣ v) ∧
    -- the modulus 9
    ((9 : ℤ) ∣ 3 * 3 ∧ ¬ (9 : ℤ) ∣ 3) ∧
    (∀ x : ℤ, (x + 1) - (x - 1) = 2 ∧ ¬ ((3 : ℤ) ∣ x - 1 ∧ (3 : ℤ) ∣ x + 1)) ∧
    (∀ x : ℤ, (9 : ℤ) ∣ (x - 1) * (x + 1) → (9 : ℤ) ∣ x - 1 ∨ (9 : ℤ) ∣ x + 1) ∧
    (∀ x : ℤ, x ^ 2 ≡ 1 [ZMOD 9] ↔ x ≡ 1 [ZMOD 9] ∨ x ≡ -1 [ZMOD 9]) ∧
    ¬ ((1 : ℤ) ≡ -1 [ZMOD 9]) ∧
    -- no such rescue mod 8
    (∀ x : ℤ, Odd x → (2 : ℤ) ∣ x - 1 ∧ (2 : ℤ) ∣ x + 1) := by
  have nine : ∀ x : ℤ, (9 : ℤ) ∣ (x - 1) * (x + 1) → (9 : ℤ) ∣ x - 1 ∨ (9 : ℤ) ∣ x + 1 := by
    intro x h
    have h3 : Prime (3 : ℤ) := Int.prime_three
    have h9 : (9 : ℤ) = 3 ^ 2 := by norm_num
    by_cases h1 : (3 : ℤ) ∣ x - 1
    · left
      have h2 : ¬ (3 : ℤ) ∣ x + 1 := by omega
      rw [h9] at h ⊢
      exact h3.pow_dvd_of_dvd_mul_right 2 h2 h
    · right
      rw [h9] at h ⊢
      exact h3.pow_dvd_of_dvd_mul_left 2 h1 h
  refine ⟨by norm_num, by decide, ?_, fun x => by ring, ?_, product_rule_iff_prime, ?_,
    by norm_num, fun x => ⟨by ring, by omega⟩, nine, ?_, by decide, ?_⟩
  · intro x h
    have := Int.ModEq.dvd h.symm
    exact this
  · intro x h
    rcases h with h | h
    · left; exact (Int.modEq_iff_dvd.2 h).symm
    · right
      refine (Int.modEq_iff_dvd.2 ?_).symm
      rwa [sub_neg_eq_add]
  · intro m hm hnp
    have hu := Nat.minFac_prime (show m ≠ 1 by omega)
    have huv : m = m.minFac * (m / m.minFac) := (Nat.mul_div_cancel' (Nat.minFac_dvd m)).symm
    have h1 : 1 < m.minFac := hu.one_lt
    have h2 : m.minFac ≤ m / m.minFac := Nat.minFac_le_div (by omega) hnp
    have h3 : m / m.minFac < m := Nat.div_lt_self (by omega) h1
    refine ⟨m.minFac, m / m.minFac, h1, h2, h3, huv, huv ▸ dvd_rfl, ?_, ?_⟩
    · intro h
      have := Nat.le_of_dvd (by omega) h
      omega
    · intro h
      have := Nat.le_of_dvd (by omega) h
      omega
  · intro x
    constructor
    · intro h
      have h' : (9 : ℤ) ∣ (x - 1) * (x + 1) := by
        have := Int.ModEq.dvd h.symm
        rwa [show x ^ 2 - 1 = (x - 1) * (x + 1) by ring] at this
      rcases nine x h' with h | h
      · left; exact (Int.modEq_iff_dvd.2 h).symm
      · right
        refine (Int.modEq_iff_dvd.2 ?_).symm
        rwa [sub_neg_eq_add]
    · rintro (h | h)
      · exact h.pow 2
      · exact h.pow 2
  · intro x hx
    obtain ⟨k, rfl⟩ := hx
    omega

/-! ## Exercise 7: the missing step -/

open scoped Classical in
/-- Atom `x.grp.foundations.cyclic-by-counting.07.solution`. -/
theorem sol07 (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (h : ∀ a b : G, orderOf a = orderOf b → Subgroup.zpowers a = Subgroup.zpowers b)
    (d : ℕ) (hd : 1 ≤ d) :
    -- the reason: each cyclic subgroup of order k holds phi(k) elements of order k
    (∀ a : G, (Finset.univ.filter
        (fun x : G => orderOf x = orderOf a ∧ Subgroup.zpowers x = Subgroup.zpowers a)).card
          = (orderOf a).totient) ∧
    -- step (1)
    (∀ x : G, x ^ d = 1 ↔ orderOf x ∣ d) ∧
    (Finset.univ.filter (fun x : G => x ^ d = 1)).card =
      ∑ k ∈ d.divisors, (Finset.univ.filter (fun x : G => orderOf x = k)).card ∧
    -- the reason for step (2): N_k is phi(k) times the number of cyclic subgroups of order k,
    -- and that number is 0 or 1
    (∀ k, 1 ≤ k → (Finset.univ.filter (fun x : G => orderOf x = k)).card =
        k.totient * Nat.card {H : Subgroup G // IsCyclic H ∧ Nat.card H = k} ∧
      Nat.card {H : Subgroup G // IsCyclic H ∧ Nat.card H = k} ≤ 1) ∧
    -- step (2), the missing one
    (∀ k, 1 ≤ k → (Finset.univ.filter (fun x : G => orderOf x = k)).card ≤ k.totient) ∧
    -- steps (3) and (4)
    (Finset.univ.filter (fun x : G => x ^ d = 1)).card ≤ ∑ k ∈ d.divisors, k.totient ∧
    ∑ k ∈ d.divisors, k.totient = d ∧
    (Finset.univ.filter (fun x : G => x ^ d = 1)).card ≤ d := by
  have hblock : ∀ a : G, (Finset.univ.filter
      (fun x : G => orderOf x = orderOf a ∧ Subgroup.zpowers x = Subgroup.zpowers a)).card
        = (orderOf a).totient := by
    intro a
    have := IsCyclic.card_orderOf_eq_totient (α := Subgroup.zpowers a) (d := orderOf a)
      (by rw [Fintype.card_zpowers])
    rw [← this]
    symm
    refine Finset.card_bij (fun x _ => (x : G)) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      have hxo : orderOf (x : G) = orderOf a := by rw [Subgroup.orderOf_coe]; exact hx.2
      exact ⟨Finset.mem_univ _, hxo, h _ _ hxo⟩
    · intro x _ y _ hxy
      exact Subtype.ext hxy
    · intro y hy
      rw [Finset.mem_filter] at hy
      have hmem : y ∈ Subgroup.zpowers a := hy.2.2 ▸ Subgroup.mem_zpowers y
      refine ⟨⟨y, hmem⟩, ?_, rfl⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by rw [Subgroup.orderOf_mk]; exact hy.2.1⟩
  have hstep2 : ∀ k, 1 ≤ k →
      (Finset.univ.filter (fun x : G => orderOf x = k)).card ≤ k.totient := by
    intro k _
    rcases (Finset.univ.filter (fun x : G => orderOf x = k)).eq_empty_or_nonempty with h0 | ⟨a, ha⟩
    · rw [h0, Finset.card_empty]; exact Nat.zero_le _
    rw [Finset.mem_filter] at ha
    rw [← ha.2, ← hblock a]
    apply Finset.card_le_card
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨Finset.mem_univ _, hx.2, h _ _ hx.2⟩
  have h1 : (Finset.univ.filter (fun x : G => x ^ d = 1)).card =
      ∑ k ∈ d.divisors, (Finset.univ.filter (fun x : G => orderOf x = k)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun x : G => orderOf x) (t := d.divisors)]
    · apply Finset.sum_congr rfl
      intro k hk
      congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact fun hx => hx.2
      · intro hx
        exact ⟨orderOf_dvd_iff_pow_eq_one.1 (hx ▸ Nat.dvd_of_mem_divisors hk), hx⟩
    · intro x hx
      rw [Finset.mem_coe, Finset.mem_filter] at hx
      exact Nat.mem_divisors.2 ⟨orderOf_dvd_of_pow_eq_one hx.2, by omega⟩
  have h3 : (Finset.univ.filter (fun x : G => x ^ d = 1)).card ≤ ∑ k ∈ d.divisors, k.totient := by
    rw [h1]
    exact Finset.sum_le_sum (fun k hk => hstep2 k (Nat.pos_of_mem_divisors hk))
  have hcount : ∀ k, 1 ≤ k → (Finset.univ.filter (fun x : G => orderOf x = k)).card =
        k.totient * Nat.card {H : Subgroup G // IsCyclic H ∧ Nat.card H = k} ∧
      Nat.card {H : Subgroup G // IsCyclic H ∧ Nat.card H = k} ≤ 1 := by
    intro k _
    have gen : ∀ H : {H : Subgroup G // IsCyclic H ∧ Nat.card H = k},
        ∃ a : G, orderOf a = k ∧ Subgroup.zpowers a = H.1 := by
      rintro ⟨H, hc, hk⟩
      obtain ⟨a, ha⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq_top H).1 hc
      exact ⟨a, by rw [← Nat.card_zpowers, ha, hk], ha⟩
    have sub : Subsingleton {H : Subgroup G // IsCyclic H ∧ Nat.card H = k} := by
      refine ⟨fun H K => Subtype.ext ?_⟩
      obtain ⟨a, ha, ha'⟩ := gen H
      obtain ⟨b, hb, hb'⟩ := gen K
      rw [← ha', ← hb']
      exact h a b (ha.trans hb.symm)
    refine ⟨?_, Finite.card_le_one_iff_subsingleton.2 sub⟩
    rcases (Finset.univ.filter (fun x : G => orderOf x = k)).eq_empty_or_nonempty with h0 | ⟨a, ha⟩
    · have : IsEmpty {H : Subgroup G // IsCyclic H ∧ Nat.card H = k} := by
        refine ⟨fun H => ?_⟩
        obtain ⟨a, ha, _⟩ := gen H
        have : a ∈ Finset.univ.filter (fun x : G => orderOf x = k) :=
          Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩
        rw [h0] at this
        simp at this
      rw [h0, Finset.card_empty, Nat.card_of_isEmpty, mul_zero]
    · rw [Finset.mem_filter] at ha
      have hne : Nonempty {H : Subgroup G // IsCyclic H ∧ Nat.card H = k} :=
        ⟨⟨Subgroup.zpowers a, inferInstance, by rw [Nat.card_zpowers, ha.2]⟩⟩
      rw [Nat.card_of_subsingleton hne.some, mul_one, ← ha.2, ← hblock a]
      congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hx => ⟨hx, h _ _ hx⟩, fun hx => hx.1⟩
  exact ⟨hblock, fun x => orderOf_dvd_iff_pow_eq_one.symm, h1, hcount, hstep2, h3, Nat.sum_totient d,
    h3.trans_eq (Nat.sum_totient d)⟩

/-! ## Exercise 8: powers of 2 mod 13 -/

/-- Atom `x.grp.foundations.cyclic-by-counting.08.solution`. -/
theorem sol08 :
    -- (a)
    ((List.range 12).map (fun k => (2 : ZMod 13) ^ k) = [1, 2, 4, 8, 3, 6, 12, 11, 9, 5, 10, 7]) ∧
    -- 2 is a primitive root
    (∀ x : ZMod 13, x ≠ 0 → ∃! t : Fin 12, (2 : ZMod 13) ^ (t : ℕ) = x) ∧
    (∀ s t : ℕ, (2 : ZMod 13) ^ s = 2 ^ t ↔ s ≡ t [MOD 12]) ∧
    -- linear congruences mod 12
    (∀ a b : ZMod 12, ((∃ t : ZMod 12, a * t = b) ↔ Nat.gcd a.val 12 ∣ b.val) ∧
      ((∃ t : ZMod 12, a * t = b) →
        (Finset.univ.filter (fun t : ZMod 12 => a * t = b)).card = Nat.gcd a.val 12)) ∧
    -- (b)
    (∀ x : ZMod 13, x ^ 5 = 7 ↔ x = 11) ∧
    (∀ x : ZMod 13, x ^ 4 = 3 ↔ x = 2 ∨ x = 3 ∨ x = 10 ∨ x = 11) ∧
    (¬ ∃ x : ZMod 13, x ^ 3 = 2) ∧
    (∀ x : ZMod 13, x ^ 2 = 10 ↔ x = 6 ∨ x = 7) := by
  have ho : orderOf (2 : ZMod 13) = 12 :=
    (orderOf_eq_iff (by norm_num)).2 ⟨by decide, by decide⟩
  refine ⟨by decide, ?_, ?_, by decide, by decide, by decide, by decide, by decide⟩
  · unfold ExistsUnique
    decide
  · intro s t
    have hf : IsOfFinOrder (2 : ZMod 13) := orderOf_pos_iff.1 (by omega)
    rw [hf.pow_eq_pow_iff_modEq, ho]


/-! ## Exercise 9: two cyclic subgroups of the same order -/

/-- Atom `x.grp.foundations.cyclic-by-counting.09.solution`. -/
theorem sol09 (G : Type*) [Group G] (d : ℕ) (hd : 2 ≤ d) (a b : G)
    (ha : Nat.card (Subgroup.zpowers a) = d) (hb : Nat.card (Subgroup.zpowers b) = d)
    (hab : Subgroup.zpowers a ≠ Subgroup.zpowers b) :
    -- all elements of the two subgroups are solutions
    (∀ x, x ∈ Subgroup.zpowers a ∨ x ∈ Subgroup.zpowers b → x ^ d = 1) ∧
    -- (a)
    ((d + d.totient : ℕ) : ℕ∞) ≤ Set.encard {x : G | x ^ d = 1} ∧
    -- (b)
    ((2 * d - d / d.minFac : ℕ) : ℕ∞) ≤ Set.encard {x : G | x ^ d = 1} ∧
    d + d.totient ≤ 2 * d - d / d.minFac ∧
    -- the intersection
    Nat.card (Subgroup.zpowers a ⊓ Subgroup.zpowers b : Subgroup G) ∣ d ∧
    Nat.card (Subgroup.zpowers a ⊓ Subgroup.zpowers b : Subgroup G) ≤ d / d.minFac ∧
    -- prime d
    (d.Prime → d + d.totient = 2 * d - 1 ∧ 2 * d - d / d.minFac = 2 * d - 1) := by
  have hd0 : d ≠ 0 := by omega
  have hsol : ∀ c : G, Nat.card (Subgroup.zpowers c) = d → ∀ x ∈ Subgroup.zpowers c, x ^ d = 1 := by
    intro c hc x hx
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
    rw [Nat.card_zpowers] at hc
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← hc, pow_orderOf_eq_one,
      one_zpow]
  have hall : ∀ x, x ∈ Subgroup.zpowers a ∨ x ∈ Subgroup.zpowers b → x ^ d = 1 :=
    fun x hx => hx.elim (hsol a ha x) (hsol b hb x)
  set A : Set G := (Subgroup.zpowers a : Set G) with hA
  set B : Set G := (Subgroup.zpowers b : Set G) with hB
  have hoa : orderOf a = d := by rw [← Nat.card_zpowers, ha]
  have hob : orderOf b = d := by rw [← Nat.card_zpowers, hb]
  have hAfin : A.Finite :=
    (orderOf_pos_iff.1 (by omega : 0 < orderOf a)).finite_zpowers
  have hBfin : B.Finite :=
    (orderOf_pos_iff.1 (by omega : 0 < orderOf b)).finite_zpowers
  have hAc : A.ncard = d := by rw [← Nat.card_coe_set_eq]; exact ha
  have hBc : B.ncard = d := by rw [← Nat.card_coe_set_eq]; exact hb
  have heq : ∀ H K : Subgroup G, Nat.card H = d → Nat.card K = d → H ≤ K → (K : Set G).Finite →
      H = K := by
    intro H K hH hK hle hfin
    apply SetLike.coe_injective
    refine Set.eq_of_subset_of_ncard_le hle ?_ hfin
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact le_of_eq (hK.trans hH.symm)
  have hUsub : A ∪ B ⊆ {x : G | x ^ d = 1} := fun x hx => hall x hx
  have henc : ∀ n : ℕ, n ≤ (A ∪ B).ncard → (n : ℕ∞) ≤ Set.encard {x : G | x ^ d = 1} := by
    intro n hn
    refine le_trans ?_ (Set.encard_le_encard hUsub)
    rw [← (hAfin.union hBfin).cast_ncard_eq]
    exact_mod_cast hn
  -- (a): the generators of the second subgroup lie outside the first
  have hga : d + d.totient ≤ (A ∪ B).ncard := by
    classical
    have : Finite (Subgroup.zpowers b) := hBfin.to_subtype
    have := Fintype.ofFinite (Subgroup.zpowers b)
    have hcz : Fintype.card (Subgroup.zpowers b) = d := by rw [← Nat.card_eq_fintype_card, hb]
    have htot := IsCyclic.card_orderOf_eq_totient (α := Subgroup.zpowers b) (d := d) (by rw [hcz])
    set T : Set G := Subtype.val '' {y : Subgroup.zpowers b | orderOf y = d} with hT
    have hTc : T.ncard = d.totient := by
      rw [hT, Set.ncard_image_of_injective _ Subtype.val_injective, ← htot,
        Set.ncard_eq_toFinset_card']
      congr 1; ext; simp
    have hTB : T ⊆ B := by
      rintro x ⟨y, _, rfl⟩
      exact y.2
    have hdisj : Disjoint A T := by
      rw [Set.disjoint_left]
      rintro x hxA ⟨y, hy, rfl⟩
      have hyo : orderOf (y : G) = d := by rw [Subgroup.orderOf_coe]; exact hy
      have hyc : Nat.card (Subgroup.zpowers (y : G)) = d := by rw [Nat.card_zpowers, hyo]
      have h1 : Subgroup.zpowers (y : G) = Subgroup.zpowers b :=
        heq _ _ hyc hb (Subgroup.zpowers_le.2 y.2) hBfin
      have h2 : Subgroup.zpowers (y : G) = Subgroup.zpowers a :=
        heq _ _ hyc ha (Subgroup.zpowers_le.2 hxA) hAfin
      exact hab (h2.symm.trans h1)
    have := Set.ncard_union_eq hdisj hAfin (hBfin.subset hTB)
    rw [hAc, hTc] at this
    rw [← this]
    exact Set.ncard_le_ncard (Set.union_subset_union_right _ hTB) (hAfin.union hBfin)
  -- (b): the intersection
  set D : Subgroup G := Subgroup.zpowers a ⊓ Subgroup.zpowers b with hD
  have hDdvd : Nat.card D ∣ d := ha ▸ Subgroup.card_dvd_of_le inf_le_left
  have hDlt : Nat.card D ≠ d := by
    intro h
    have h1 : D = Subgroup.zpowers a := heq _ _ h ha inf_le_left hAfin
    have h2 : Subgroup.zpowers a ≤ Subgroup.zpowers b := h1 ▸ inf_le_right
    exact hab (heq _ _ ha hb h2 hBfin)
  have hp : d.minFac.Prime := Nat.minFac_prime (by omega)
  have hDle : Nat.card D ≤ d / d.minFac := by
    obtain ⟨m, hm⟩ := hDdvd
    have hm1 : m ≠ 1 := by
      intro h; rw [h, mul_one] at hm; exact hDlt hm.symm
    have hm0 : m ≠ 0 := by
      intro h; rw [h, mul_zero] at hm; exact hd0 hm
    have hpm : d.minFac ≤ m :=
      Nat.minFac_le_of_dvd (by omega) (Dvd.intro_left _ hm.symm)
    rw [Nat.le_div_iff_mul_le hp.pos]
    calc Nat.card D * d.minFac ≤ Nat.card D * m := Nat.mul_le_mul_left _ hpm
      _ = d := hm.symm
  have hgb : 2 * d - d / d.minFac ≤ (A ∪ B).ncard := by
    have h1 := Set.ncard_union_add_ncard_inter A B hAfin hBfin
    have h2 : (A ∩ B).ncard = Nat.card D := by
      rw [← Nat.card_coe_set_eq]; rfl
    rw [hAc, hBc, h2] at h1
    omega
  have htot : d.totient ≤ d - d / d.minFac := by
    have hpd : d.minFac ∣ d := Nat.minFac_dvd d
    set p := d.minFac with hpdef
    set q := d / p with hq
    have hdq : d = p * q := (Nat.mul_div_cancel' hpd).symm
    have hsub : (Finset.range d).filter (fun k => d.Coprime k) ⊆
        Finset.range d \ (Finset.range q).image (fun j => p * j) := by
      intro k hk
      rw [Finset.mem_filter] at hk
      rw [Finset.mem_sdiff, Finset.mem_image]
      refine ⟨hk.1, ?_⟩
      rintro ⟨j, _, rfl⟩
      have : p ∣ Nat.gcd d (p * j) := Nat.dvd_gcd hpd (dvd_mul_right _ _)
      rw [hk.2.gcd_eq_one, Nat.dvd_one] at this
      exact hp.ne_one this
    have himg : (Finset.range q).image (fun j => p * j) ⊆ Finset.range d := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
      rw [Finset.mem_range] at hj ⊢
      calc p * j < p * q := Nat.mul_lt_mul_of_pos_left hj hp.pos
        _ = d := hdq.symm
    have := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset himg, Finset.card_image_of_injective _
      (fun x y h => Nat.eq_of_mul_eq_mul_left hp.pos h), Finset.card_range, Finset.card_range]
      at this
    rwa [Nat.totient_eq_card_coprime]
  have hcmp : d + d.totient ≤ 2 * d - d / d.minFac := by
    have := Nat.div_le_self d d.minFac
    omega
  refine ⟨hall, henc _ hga, henc _ hgb, hcmp, hDdvd, hDle, ?_⟩
  intro hdp
  rw [Nat.totient_prime hdp, hdp.minFac_eq, Nat.div_self (by omega : 0 < d)]
  omega

/-! ## Exercise 12: k-th powers mod p -/

theorem range_pow_eq_ker (G : Type*) [CommGroup G] [Finite G] [IsCyclic G] (k : ℕ) :
    (powMonoidHom k : G →* G).range =
      (powMonoidHom (Nat.card G / Nat.gcd k (Nat.card G)) : G →* G).ker := by
  set n := Nat.card G with hn
  set c := Nat.gcd k n with hc
  have hcn : c ∣ n := Nat.gcd_dvd_right _ _
  have hn0 : 0 < n := Nat.card_pos
  have hc0 : 0 < c := Nat.gcd_pos_of_pos_right _ hn0
  have hle : (powMonoidHom k : G →* G).range ≤ (powMonoidHom (n / c) : G →* G).ker := by
    rintro x ⟨y, rfl⟩
    rw [MonoidHom.mem_ker]
    change (y ^ k) ^ (n / c) = 1
    have h1 : k * (n / c) = n * (k / c) := by
      rw [← Nat.mul_div_assoc _ hcn, ← Nat.mul_div_assoc _ (Nat.gcd_dvd_left k n), mul_comm]
    rw [← pow_mul, h1, pow_mul, hn, pow_card_eq_one', one_pow]
  refine Subgroup.eq_of_le_of_card_ge hle (le_of_eq ?_)
  rw [IsCyclic.card_powMonoidHom_ker, IsCyclic.card_powMonoidHom_range, ← hn,
    Nat.gcd_eq_right (Nat.div_dvd_of_dvd hcn), Nat.gcd_comm n k, ← hc]

/-- Atom `x.grp.foundations.cyclic-by-counting.12.solution`. -/
theorem sol12 :
    (∀ (p : ℕ) [Fact p.Prime] (k : ℕ), 1 ≤ k →
      -- (a)
      (∀ a : (ZMod p)ˣ, (∃ x : ZMod p, x ^ k = (a : ZMod p)) ↔
        a ^ ((p - 1) / Nat.gcd k (p - 1)) = 1) ∧
      Nat.card {a : (ZMod p)ˣ // ∃ x : ZMod p, x ^ k = (a : ZMod p)} =
        (p - 1) / Nat.gcd k (p - 1) ∧
      -- the k-th powers are the powers of g^c
      (∀ g : (ZMod p)ˣ, orderOf g = p - 1 → ∀ a : (ZMod p)ˣ,
        (∃ x : ZMod p, x ^ k = (a : ZMod p)) ↔
          a ∈ Subgroup.zpowers (g ^ Nat.gcd k (p - 1))) ∧
      -- (b)
      (∀ a : (ZMod p)ˣ, (∃ x : ZMod p, x ^ k = (a : ZMod p)) →
        Nat.card {x : ZMod p // x ^ k = (a : ZMod p)} = Nat.gcd k (p - 1)) ∧
      -- (c)
      ((∀ a : (ZMod p)ˣ, ∃ x : ZMod p, x ^ k = (a : ZMod p)) ↔ Nat.gcd k (p - 1) = 1) ∧
      (Nat.gcd k (p - 1) = 1 → ∀ a : (ZMod p)ˣ, ∃! x : ZMod p, x ^ k = (a : ZMod p))) ∧
    -- (d)
    (∀ a : ZMod 13, (a ≠ 0 ∧ ∃ x : ZMod 13, x ^ 3 = a) ↔ a = 1 ∨ a = 5 ∨ a = 8 ∨ a = 12) ∧
    (∀ a : ZMod 11, a ≠ 0 → ∃ x : ZMod 11, x ^ 3 = a) ∧
    (∀ a : ZMod 13, (a ≠ 0 ∧ ∃ x : ZMod 13, x ^ 4 = a) ↔ a = 1 ∨ a = 3 ∨ a = 9) := by
  refine ⟨?_, by decide, by decide, by decide⟩
  intro p _ k hk
  have hcard : Nat.card (ZMod p)ˣ = p - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units p]
  have hp1 : 0 < p - 1 := by have := (Fact.out : p.Prime).two_le; omega
  set c := Nat.gcd k (p - 1) with hc
  have hcn : c ∣ p - 1 := Nat.gcd_dvd_right _ _
  have unit_of : ∀ (a : (ZMod p)ˣ) (x : ZMod p), x ^ k = (a : ZMod p) → x ≠ 0 := by
    intro a x hx h
    rw [h, zero_pow (by omega)] at hx
    exact a.ne_zero hx.symm
  have hiff : ∀ a : (ZMod p)ˣ, (∃ x : ZMod p, x ^ k = (a : ZMod p)) ↔
      a ∈ (powMonoidHom k : (ZMod p)ˣ →* (ZMod p)ˣ).range := by
    intro a
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨Units.mk0 x (unit_of a x hx), Units.ext ?_⟩
      simpa using hx
    · rintro ⟨y, hy⟩
      refine ⟨y, ?_⟩
      rw [← hy]; simp
  have hker : ∀ a : (ZMod p)ˣ, (∃ x : ZMod p, x ^ k = (a : ZMod p)) ↔
      a ^ ((p - 1) / c) = 1 := by
    intro a
    rw [hiff, range_pow_eq_ker, hcard, ← hc, MonoidHom.mem_ker]
    rfl
  have hcount : Nat.card {a : (ZMod p)ˣ // ∃ x : ZMod p, x ^ k = (a : ZMod p)} = (p - 1) / c := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight hiff)]
    rw [IsCyclic.card_powMonoidHom_range, hcard, Nat.gcd_comm, ← hc]
  have hfib : ∀ a : (ZMod p)ˣ, (∃ x : ZMod p, x ^ k = (a : ZMod p)) →
      Nat.card {x : ZMod p // x ^ k = (a : ZMod p)} = c := by
    intro a ⟨x0, hx0⟩
    have hx00 := unit_of a x0 hx0
    have e : {y : (ZMod p)ˣ // y ^ k = 1} ≃ {x : ZMod p // x ^ k = (a : ZMod p)} :=
      { toFun := fun y => ⟨x0 * (y.1 : ZMod p), by
          have : ((y.1 : ZMod p)) ^ k = 1 := by
            rw [← Units.val_pow_eq_pow_val, y.2, Units.val_one]
          rw [mul_pow, this, mul_one, hx0]⟩
        invFun := fun x => ⟨Units.mk0 (x0⁻¹ * x.1)
            (mul_ne_zero (inv_ne_zero hx00) (unit_of a x.1 x.2)), by
          apply Units.ext
          rw [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one, mul_pow, inv_pow, x.2, hx0,
            inv_mul_cancel₀ a.ne_zero]⟩
        left_inv := fun y => by
          apply Subtype.ext; apply Units.ext
          simp [hx00]
        right_inv := fun x => by
          apply Subtype.ext
          simp [hx00] }
    rw [← Nat.card_congr e]
    change Nat.card (powMonoidHom k : (ZMod p)ˣ →* (ZMod p)ˣ).ker = _
    rw [IsCyclic.card_powMonoidHom_ker, hcard, Nat.gcd_comm, ← hc]
  have hall : (∀ a : (ZMod p)ˣ, ∃ x : ZMod p, x ^ k = (a : ZMod p)) ↔ c = 1 := by
    constructor
    · intro h
      have h1 : Nat.card {a : (ZMod p)ˣ // ∃ x : ZMod p, x ^ k = (a : ZMod p)} = p - 1 := by
        rw [Nat.card_congr (Equiv.subtypeUnivEquiv h), hcard]
      rw [hcount] at h1
      have h2 := Nat.div_mul_cancel hcn
      rw [h1] at h2
      exact Nat.eq_of_mul_eq_mul_left hp1 (h2.trans (mul_one _).symm)
    · intro h a
      rw [hker, h, Nat.div_one, ← hcard]
      exact pow_card_eq_one'
  have hpow : ∀ g : (ZMod p)ˣ, orderOf g = p - 1 → ∀ a : (ZMod p)ˣ,
      (∃ x : ZMod p, x ^ k = (a : ZMod p)) ↔ a ∈ Subgroup.zpowers (g ^ c) := by
    intro g hg a
    have hgen : Subgroup.zpowers g = ⊤ := by
      apply Subgroup.eq_top_of_card_eq
      rw [Nat.card_zpowers, hg, hcard]
    rw [hiff]
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 (hgen ▸ Subgroup.mem_top y)
      obtain ⟨t, ht⟩ : c ∣ k := Nat.gcd_dvd_left _ _
      refine Subgroup.mem_zpowers_iff.2 ⟨m * (t : ℤ), ?_⟩
      change (g ^ c) ^ (m * (t : ℤ)) = y ^ k
      rw [← hm, ← zpow_natCast g c, ← zpow_mul, ← zpow_natCast (g ^ m), ← zpow_mul, ht]
      congr 1
      push_cast
      ring
    · intro ha
      refine (Subgroup.zpowers_le.2 ?_) ha
      refine ⟨g ^ Nat.gcdA k (p - 1), ?_⟩
      change (g ^ Nat.gcdA k (p - 1)) ^ k = g ^ c
      have hn : g ^ ((p - 1 : ℕ) : ℤ) = 1 := by
        rw [zpow_natCast, ← hg, pow_orderOf_eq_one]
      rw [← zpow_natCast (g ^ Nat.gcdA k (p - 1)), ← zpow_mul, ← zpow_natCast g c, hc,
        Nat.gcd_eq_gcd_ab k (p - 1), zpow_add, zpow_mul g ((p - 1 : ℕ) : ℤ), hn, one_zpow,
        mul_one, mul_comm]
  refine ⟨hker, hcount, hpow, hfib, hall, fun h a => ?_⟩
  have hex := hall.2 h a
  have h1 := hfib a hex
  rw [h, Nat.card_eq_one_iff_unique] at h1
  obtain ⟨x, hx⟩ := hex
  have := h1.1
  exact ⟨x, hx, fun y hy => congrArg Subtype.val
    (Subsingleton.elim (⟨y, hy⟩ : {x : ZMod p // x ^ k = (a : ZMod p)}) ⟨x, hx⟩)⟩

/-! ## Exercise 14: finite subgroups of C*, R* and Q/Z -/

/-- Atom `x.grp.foundations.cyclic-by-counting.14.solution`. -/
theorem sol14 :
    -- (a)
    (∀ (G : Subgroup ℂˣ) [Finite G], IsCyclic G ∧
      ∀ z : ℂ, (∃ g ∈ G, (g : ℂ) = z) ↔ z ^ Nat.card G = 1) ∧
    -- (b)
    (∀ G : Subgroup ℝˣ, Finite G ↔ G = ⊥ ∨ G = Subgroup.zpowers (-1)) ∧
    -- (c)
    ((∀ d : ℕ, 1 ≤ d → Set.ncard {x : AddCircle (1 : ℚ) | d • x = 0} = d) ∧
      Infinite (AddCircle (1 : ℚ)) ∧
      (∀ x : AddCircle (1 : ℚ), IsOfFinAddOrder x) ∧
      ¬ IsAddCyclic (AddCircle (1 : ℚ)) ∧
      (∀ n : ℕ, 0 < n →
        addOrderOf ((1 / (n : ℚ) : ℚ) : AddCircle (1 : ℚ)) = n ∧
        Nat.card (AddSubgroup.zmultiples ((1 / (n : ℚ) : ℚ) : AddCircle (1 : ℚ))) = n) ∧
      ∀ H : AddSubgroup (AddCircle (1 : ℚ)), Finite H →
        IsAddCyclic H ∧
        H = AddSubgroup.zmultiples ((1 / (Nat.card H : ℚ) : ℚ) : AddCircle (1 : ℚ)) ∧
        (H : Set (AddCircle (1 : ℚ))) =
          (fun k : ℕ => (((k : ℚ) / (Nat.card H : ℚ) : ℚ) : AddCircle (1 : ℚ))) ''
            Set.Iio (Nat.card H)) := by
  have : Fact ((0 : ℚ) < 1) := ⟨one_pos⟩
  have tors : ∀ d : ℕ, 0 < d →
      {x : AddCircle (1 : ℚ) | d • x = 0} =
        (fun k : ℕ => (((k : ℚ) / (d : ℚ) : ℚ) : AddCircle (1 : ℚ))) '' Set.Iio d := by
    intro d hd
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_Iio]
    rw [AddCircle.nsmul_eq_zero_iff hd]
    simp only [mul_one]
  have tcard : ∀ d : ℕ, 0 < d → Set.ncard {x : AddCircle (1 : ℚ) | d • x = 0} = d := by
    intro d hd
    rw [tors d hd, Set.InjOn.ncard_image, Set.ncard_Iio_nat]
    intro i hi j hj h
    have hd' : (0 : ℚ) < d := by exact_mod_cast hd
    have mem : ∀ m : ℕ, m < d → ((m : ℚ) / d) ∈ Set.Ico (0 : ℚ) (0 + 1) := by
      intro m hm
      refine ⟨by positivity, ?_⟩
      rw [zero_add, div_lt_one hd']
      exact_mod_cast hm
    have := (AddCircle.coe_eq_coe_iff_of_mem_Ico (mem i hi) (mem j hj)).1 h
    have := congrArg (· * (d : ℚ)) this
    simp only [div_mul_cancel₀ _ hd'.ne'] at this
    exact_mod_cast this
  have ofin : ∀ x : AddCircle (1 : ℚ), IsOfFinAddOrder x := by
    intro x
    obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective x
    refine isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨q.den, q.den_pos, ?_⟩
    rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff]
    refine ⟨q.num, ?_⟩
    rw [zsmul_eq_mul, mul_one, nsmul_eq_mul, mul_comm, Rat.mul_den_eq_num]
  have inv : Infinite (AddCircle (1 : ℚ)) := by
    refine ⟨fun hfin => ?_⟩
    have := Fintype.ofFinite (AddCircle (1 : ℚ))
    have h2 := AddCircle.addOrderOf_period_div (p := (1 : ℚ))
      (n := Fintype.card (AddCircle (1 : ℚ)) + 1) (by omega)
    have h3 := addOrderOf_le_card_univ
      (x := ((1 / ((Fintype.card (AddCircle (1 : ℚ)) + 1 : ℕ) : ℚ) : ℚ) : AddCircle (1 : ℚ)))
    rw [h2] at h3
    exact absurd h3 (Nat.not_succ_le_self _)
  have gen : ∀ n : ℕ, 0 < n →
      addOrderOf ((1 / (n : ℚ) : ℚ) : AddCircle (1 : ℚ)) = n ∧
      Nat.card (AddSubgroup.zmultiples ((1 / (n : ℚ) : ℚ) : AddCircle (1 : ℚ))) = n := by
    intro n hn
    have h := AddCircle.addOrderOf_period_div (p := (1 : ℚ)) (n := n) hn
    exact ⟨h, by rw [Nat.card_zmultiples, h]⟩
  refine ⟨?_, ?_, tcard, inv, ofin, ?_, gen, ?_⟩
  · intro G _
    refine ⟨inferInstance, fun z => ?_⟩
    have hn : 0 < Nat.card G := Nat.card_pos
    have : NeZero (Nat.card G) := ⟨hn.ne'⟩
    have hle : G ≤ rootsOfUnity (Nat.card G) ℂ := by
      intro g hg
      rw [mem_rootsOfUnity]
      have := pow_card_eq_one' (x := (⟨g, hg⟩ : G))
      exact congrArg Subtype.val this
    have heq : G = rootsOfUnity (Nat.card G) ℂ := by
      exact Subgroup.eq_of_le_of_card_ge hle (le_of_eq (Complex.card_rootsOfUnity (Nat.card G)))
    constructor
    · rintro ⟨g, hg, rfl⟩
      have := hle hg
      rw [mem_rootsOfUnity] at this
      rw [← Units.val_pow_eq_pow_val, this, Units.val_one]
    · intro hz
      have hz0 : z ≠ 0 := by
        rintro rfl
        rw [zero_pow hn.ne'] at hz
        exact zero_ne_one hz
      refine ⟨Units.mk0 z hz0, ?_, rfl⟩
      have : Units.mk0 z hz0 ∈ rootsOfUnity (Nat.card G) ℂ := by
        rw [mem_rootsOfUnity]
        apply Units.ext
        rw [Units.val_pow_eq_pow_val, Units.val_mk0, hz, Units.val_one]
      exact heq ▸ this
  · intro G
    have hneg : orderOf (-1 : ℝˣ) = 2 := by
      refine orderOf_eq_prime (by simp) ?_
      intro h
      have := congrArg Units.val h
      norm_num at this
    constructor
    · intro _
      have hmem : ∀ x ∈ G, x = 1 ∨ x = -1 := by
        intro x hx
        have h1 := pow_card_eq_one' (x := (⟨x, hx⟩ : G))
        have h2 : (x : ℝ) ^ Nat.card G = 1 := by
          have h4 := congrArg (fun y : G => ((y : ℝˣ) : ℝ)) h1
          simp only [SubmonoidClass.coe_pow, Units.val_pow_eq_pow_val, OneMemClass.coe_one,
            Units.val_one] at h4
          exact h4
        have h3 : |(x : ℝ)| = 1 := by
          have : |(x : ℝ)| ^ Nat.card G = 1 := by rw [← abs_pow, h2, abs_one]
          exact (pow_eq_one_iff_of_nonneg (abs_nonneg _) Nat.card_pos.ne').1 this
        rcases abs_eq (zero_le_one' ℝ) |>.1 h3 with h | h
        · left; exact Units.ext h
        · right; exact Units.ext (by simpa using h)
      by_cases h : (-1 : ℝˣ) ∈ G
      · right
        apply le_antisymm
        · intro x hx
          rcases hmem x hx with rfl | rfl
          · exact one_mem _
          · exact Subgroup.mem_zpowers _
        · exact Subgroup.zpowers_le.2 h
      · left
        rw [Subgroup.eq_bot_iff_forall]
        intro x hx
        rcases hmem x hx with h1 | h1
        · exact h1
        · exact absurd (h1 ▸ hx) h
    · rintro (rfl | rfl)
      · infer_instance
      · exact (orderOf_pos_iff.1 (by omega : 0 < orderOf (-1 : ℝˣ))).finite_zpowers
  · intro h
    obtain ⟨g, hg⟩ := h.exists_generator
    obtain ⟨m, hm, hm0⟩ : ∃ m : ℕ, 0 < m ∧ m • g = 0 := by
      obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective g
      refine ⟨q.den, q.den_pos, ?_⟩
      rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff]
      refine ⟨q.num, ?_⟩
      rw [zsmul_eq_mul, mul_one, nsmul_eq_mul, mul_comm, Rat.mul_den_eq_num]
    have hall : ∀ x : AddCircle (1 : ℚ), m • x = 0 := by
      intro x
      obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 (hg x)
      rw [smul_comm, hm0, smul_zero]
    have h1 := hall ((1 / ((m + 1 : ℕ) : ℚ) : ℚ) : AddCircle (1 : ℚ))
    have h2 := AddCircle.addOrderOf_period_div (p := (1 : ℚ)) (n := m + 1) (by omega)
    have h3 := addOrderOf_dvd_of_nsmul_eq_zero h1
    rw [h2] at h3
    have := Nat.le_of_dvd hm h3
    omega
  · intro H _
    have hn : 0 < Nat.card H := Nat.card_pos
    have hsub : (H : Set (AddCircle (1 : ℚ))) ⊆ {x | Nat.card H • x = 0} := by
      intro x hx
      have := card_nsmul_eq_zero' (x := (⟨x, hx⟩ : H))
      exact congrArg Subtype.val this
    have hfin : {x : AddCircle (1 : ℚ) | Nat.card H • x = 0}.Finite := by
      rw [tors _ hn]; exact (Set.finite_Iio _).image _
    have heq : (H : Set (AddCircle (1 : ℚ))) = {x | Nat.card H • x = 0} := by
      refine Set.eq_of_subset_of_ncard_le hsub ?_ hfin
      rw [tcard _ hn, ← Nat.card_coe_set_eq]
      exact le_refl _
    have hz : H = AddSubgroup.zmultiples ((1 / (Nat.card H : ℚ) : ℚ) : AddCircle (1 : ℚ)) := by
      have ho := AddCircle.addOrderOf_period_div (p := (1 : ℚ)) (n := Nat.card H) hn
      symm
      have hle : AddSubgroup.zmultiples ((1 / (Nat.card H : ℚ) : ℚ) : AddCircle (1 : ℚ)) ≤ H := by
        rw [AddSubgroup.zmultiples_le, ← SetLike.mem_coe, heq]
        change Nat.card H • _ = 0
        have := addOrderOf_nsmul_eq_zero ((1 / (Nat.card H : ℚ) : ℚ) : AddCircle (1 : ℚ))
        rwa [ho] at this
      refine AddSubgroup.eq_of_le_of_card_ge hle (le_of_eq ?_)
      rw [Nat.card_zmultiples, ho]
    refine ⟨?_, hz, heq.trans (tors _ hn)⟩
    have key : ∀ K : AddSubgroup (AddCircle (1 : ℚ)), K = H → IsAddCyclic K → IsAddCyclic H :=
      fun K h hk => h ▸ hk
    exact key _ hz.symm inferInstance

/-! ## Exercise 15: x^2 + 1 = 0 in the quaternions -/

/-- Atom `x.grp.foundations.cyclic-by-counting.15.solution`. -/
theorem sol15 :
    let i : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
    let j : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
    let k : ℍ[ℝ] := ⟨0, 0, 0, 1⟩
    -- step (1)
    i ^ 2 + 1 = 0 ∧
    -- multiplying out
    (∀ x : ℍ[ℝ], (x - i) * (x + i) = (x ^ 2 + 1) + (x * i - i * x)) ∧
    -- step (2) is false at x = j
    (j ^ 2 + 1 = 0 ∧ (j - i) * (j + i) = j * i - i * j ∧ j * i - i * j = -(2 * k) ∧
      j ^ 2 + 1 ≠ (j - i) * (j + i)) ∧
    -- step (3) follows from step (2)
    (∀ x : ℍ[ℝ], x ^ 2 + 1 = (x - i) * (x + i) → x ^ 2 + 1 = 0 → (x - i) * (x + i) = 0) ∧
    -- step (4)
    (∀ u v : ℍ[ℝ], u * v = 0 → u = 0 ∨ v = 0) ∧
    (∀ x : ℍ[ℝ], (x - i) * (x + i) = 0 → x = i ∨ x = -i) ∧
    -- for which x step (2) holds
    (∀ x : ℍ[ℝ], x * i - i * x = (-(2 * x.imJ)) • k + (2 * x.imK) • j) ∧
    (∀ x : ℍ[ℝ], x ^ 2 + 1 = (x - i) * (x + i) ↔ x.imJ = 0 ∧ x.imK = 0) ∧
    (∀ x : ℍ[ℝ], x.imJ = 0 → x.imK = 0 → x ^ 2 + 1 = 0 → x = i ∨ x = -i) ∧
    -- the other square roots of -1 do not commute with i
    (∀ x : ℍ[ℝ], x ^ 2 = -1 → x ≠ i → x ≠ -i → x * i ≠ i * x) ∧
    k ^ 2 = -1 ∧ (-j) ^ 2 = -1 ∧ (-k) ^ 2 = -1 := by
  intro i j k
  have hmul : ∀ x : ℍ[ℝ], (x - i) * (x + i) = (x ^ 2 + 1) + (x * i - i * x) := by
    intro x
    have hi : i * i = -1 := by
      ext <;> simp [i]
    rw [sub_mul, mul_add, mul_add, hi, sq]
    abel
  have hcomm : ∀ x : ℍ[ℝ], x * i - i * x = (-(2 * x.imJ)) • k + (2 * x.imK) • j := by
    intro x
    ext <;> simp [i, j, k] <;> ring
  have h4 : ∀ x : ℍ[ℝ], (x - i) * (x + i) = 0 → x = i ∨ x = -i := by
    intro x h
    rcases mul_eq_zero.1 h with h | h
    · left; exact sub_eq_zero.1 h
    · right; exact eq_neg_of_add_eq_zero_left h
  have hiff : ∀ x : ℍ[ℝ], x ^ 2 + 1 = (x - i) * (x + i) ↔ x.imJ = 0 ∧ x.imK = 0 := by
    intro x
    rw [hmul, left_eq_add, hcomm]
    constructor
    · intro h
      have h1 := congrArg QuaternionAlgebra.imK h
      have h2 := congrArg QuaternionAlgebra.imJ h
      simp [j, k] at h1 h2
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      simp [h1, h2]
  have hC : ∀ x : ℍ[ℝ], x.imJ = 0 → x.imK = 0 → x ^ 2 + 1 = 0 → x = i ∨ x = -i := by
    intro x h1 h2 h
    apply h4
    rw [← (hiff x).2 ⟨h1, h2⟩, h]
  have hj : j ^ 2 + 1 = 0 := by
    rw [sq]; ext <;> simp [j]
  have hji : (j - i) * (j + i) = j * i - i * j := by
    rw [hmul, hj, zero_add]
  have hjk : j * i - i * j = -(2 * k) := by
    rw [two_mul]; ext <;> simp [i, j, k]; norm_num
  refine ⟨?_, hmul, ⟨hj, hji, hjk, ?_⟩, fun x h1 h2 => h1 ▸ h2, fun u v => mul_eq_zero.1, h4,
    hcomm, hiff, hC, ?_, ?_, ?_, ?_⟩
  · rw [sq]; ext <;> simp [i]
  · rw [hj, hji, hjk]
    intro h
    have := congrArg QuaternionAlgebra.imK h
    simp [k] at this
  · intro x hx h1 h2 hc
    have h0 : x ^ 2 + 1 = 0 := by rw [hx, neg_add_cancel]
    have : x ^ 2 + 1 = (x - i) * (x + i) := by
      rw [hmul, hc, sub_self, add_zero]
    obtain ⟨hJ, hK⟩ := (hiff x).1 this
    rcases hC x hJ hK h0 with h | h
    exacts [h1 h, h2 h]
  · rw [sq]; ext <;> simp [k]
  · rw [neg_sq, sq]; ext <;> simp [j]
  · rw [neg_sq, sq]; ext <;> simp [k]

end Arche.Lessons.Sol.L1.B13

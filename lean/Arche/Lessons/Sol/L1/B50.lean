import Mathlib

/-!
Certificates for worked solutions in the group theory foundations cluster (batch B50 of lane 1).
-/

namespace Arche.Lessons.Sol.L1.B50

open Subgroup

/-! ### Helpers -/

/-- In the powers of `a`, membership in `⟨a^c⟩` is divisibility by `c`, if `c` divides the order. -/
theorem mem_zpowers_zpow_iff {G : Type*} [Group G] (a : G) (c m : ℤ) (hc : c ∣ (orderOf a : ℤ)) :
    a ^ m ∈ zpowers (a ^ c) ↔ c ∣ m := by
  constructor
  · rintro ⟨t, ht⟩
    have h1 : a ^ (c * t) = a ^ m := by rw [zpow_mul]; exact ht
    rw [zpow_eq_zpow_iff_modEq] at h1
    have h2 : c ∣ m - c * t := hc.trans (Int.ModEq.dvd h1)
    have := dvd_add h2 (dvd_mul_right c t)
    simpa using this
  · rintro ⟨t, rfl⟩
    exact ⟨t, by simp [zpow_mul]⟩

/-- Two subgroups of a finite cyclic group with the same number of elements are equal. -/
theorem eq_of_card_eq {G : Type*} [Group G] [Finite G] [IsCyclic G] (H K : Subgroup G)
    (h : Nat.card H = Nat.card K) : H = K := by
  letI := IsCyclic.commGroup (α := G)
  have le : ∀ L : Subgroup G, L ≤ (powMonoidHom (Nat.card L) : G →* G).ker := by
    intro L x hx
    rw [MonoidHom.mem_ker, powMonoidHom_apply]
    have := pow_card_eq_one' (G := L) (x := ⟨x, hx⟩)
    exact congrArg Subtype.val this
  have eq : ∀ L : Subgroup G, L = (powMonoidHom (Nat.card L) : G →* G).ker := by
    intro L
    apply eq_of_le_of_card_ge (le L)
    rw [IsCyclic.card_powMonoidHom_ker, Nat.gcd_eq_right (card_subgroup_dvd_card L)]
  rw [eq H, eq K, h]

/-- The subgroups of a finite group, as closed finite sets containing `1`. -/
theorem card_subgroups_eq {G : Type*} [Group G] [Fintype G] [DecidableEq G] :
    Nat.card (Subgroup G) =
      Fintype.card {s : Finset G // (1 : G) ∈ s ∧ ∀ a ∈ s, ∀ b ∈ s, a * b ∈ s} := by
  classical
  rw [← Nat.card_eq_fintype_card]
  refine Nat.card_congr (Equiv.ofBijective (fun H : Subgroup G =>
    ⟨(H : Set G).toFinset, by simpa using H.one_mem, fun a ha b hb => by
      simp only [Set.mem_toFinset, SetLike.mem_coe] at *; exact H.mul_mem ha hb⟩) ⟨?_, ?_⟩)
  · intro H K h
    exact SetLike.coe_injective (Set.toFinset_inj.mp (congrArg Subtype.val h))
  · rintro ⟨s, h1, hm⟩
    refine ⟨⟨⟨⟨(s : Set G), fun {a b} ha hb => hm a ha b hb⟩, h1⟩, fun {x} hx => ?_⟩, ?_⟩
    · have hp : ∀ n : ℕ, x ^ n ∈ s := by
        intro n
        induction n with
        | zero => simpa using h1
        | succ n ih => rw [pow_succ]; exact hm _ ih _ hx
      have e : x⁻¹ = x ^ (orderOf x - 1) := by
        apply inv_eq_of_mul_eq_one_right
        rw [← pow_succ', Nat.sub_add_cancel (orderOf_pos x), pow_orderOf_eq_one]
      show x⁻¹ ∈ s
      rw [e]; exact hp _
    · apply Subtype.ext
      ext y
      simp only [Set.mem_toFinset]
      rfl

/-- The number of solutions of `x² = 1` in a finite group has the parity of the order. -/
theorem card_sq_modEq (G : Type*) [Group G] [Finite G] :
    Nat.card {x : G // x ^ 2 = 1} ≡ Nat.card G [MOD 2] := by
  classical
  cases nonempty_fintype G
  have hσ : (Inv.inv : G → G)^[2 ^ 1] = id := by
    funext x; simp
  have h := Equiv.Perm.card_fixedPoints_modEq (p := 2) (n := 1) hσ
  have e : Nat.card {x : G // x ^ 2 = 1} = Fintype.card (Function.fixedPoints (Inv.inv : G → G)) := by
    rw [← Nat.card_eq_fintype_card]
    refine Nat.card_congr (Equiv.subtypeEquivRight (fun x => ?_))
    show x ^ 2 = 1 ↔ x⁻¹ = x
    rw [inv_eq_iff_mul_eq_one, pow_two]
  rw [e, Nat.card_eq_fintype_card]
  exact h.symm

/-- The number of involutions: none in odd order, an odd number in even order. -/
theorem involution_parity (G : Type*) [Group G] [Finite G] :
    (Odd (Nat.card G) → Nat.card {x : G // orderOf x = 2} = 0) ∧
    (Even (Nat.card G) → Odd (Nat.card {x : G // orderOf x = 2})) := by
  classical
  have key : Nat.card {x : G // x ^ 2 = 1} = Nat.card {x : G // orderOf x = 2} + 1 := by
    have e1 : {x : G | x ^ 2 = 1} = insert 1 {x : G | orderOf x = 2} := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_insert_iff, orderOf_eq_prime_iff]
      constructor
      · intro h
        by_cases hx : x = 1
        · exact Or.inl hx
        · exact Or.inr ⟨h, hx⟩
      · rintro (rfl | h)
        · simp
        · exact h.1
    have h1 : (1 : G) ∉ {x : G | orderOf x = 2} := by simp
    have := Set.ncard_insert_of_notMem h1 (Set.toFinite _)
    rw [← e1] at this
    exact this
  have h := card_sq_modEq G
  rw [key] at h
  constructor
  · intro ho
    have : IsEmpty {x : G // orderOf x = 2} := by
      constructor
      rintro ⟨x, hx⟩
      have h2 : 2 ∣ Nat.card G := hx ▸ orderOf_dvd_natCard x
      exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr h2)
    exact Nat.card_of_isEmpty
  · intro he
    rw [Nat.even_iff] at he
    rw [Nat.odd_iff]
    unfold Nat.ModEq at h
    omega

/-! ### Order of an element -/

/-- x.grp.foundations.order-of-element.04.solution -/
theorem orderOfElement04 :
    (∀ (G : Type*) [Group G] [Finite G] (g : G) (i j : ℕ), 1 ≤ j → j < i → i ≤ Nat.card G →
        g ^ i = g ^ j → g ^ (i - j) = 1 ∧ 1 ≤ i - j ∧ i - j ≤ Nat.card G - 1) ∧
    (∀ (G : Type*) [Group G] [Finite G] (g : G),
        (∃ i j : ℕ, j < i ∧ i ≤ Nat.card G ∧ g ^ i = g ^ j) ∧
        ∃ k : ℕ, 1 ≤ k ∧ k ≤ Nat.card G ∧ g ^ k = 1) ∧
    (∀ N : ℕ, 2 ≤ N → Nat.card (ZMod N) = N ∧
        Set.InjOn (fun i : ℕ => i • (1 : ZMod N)) (Set.Icc 1 N) ∧
        IsLeast {k : ℕ | 1 ≤ k ∧ k • (1 : ZMod N) = 0} N) ∧
    (∀ (G : Type*) [Group G] (g : G), Nat.card G = 1 →
        ¬ ∃ k : ℕ, 1 ≤ k ∧ k ≤ Nat.card G - 1 ∧ g ^ k = 1) ∧
    ¬ (∀ (G : Type) [Group G] [Finite G] (g : G),
        ∃ k : ℕ, 1 ≤ k ∧ k ≤ Nat.card G - 1 ∧ g ^ k = 1) := by
  have part3 : ∀ N : ℕ, 2 ≤ N → Nat.card (ZMod N) = N ∧
        Set.InjOn (fun i : ℕ => i • (1 : ZMod N)) (Set.Icc 1 N) ∧
        IsLeast {k : ℕ | 1 ≤ k ∧ k • (1 : ZMod N) = 0} N := by
    intro N hN
    refine ⟨Nat.card_zmod N, ?_, ?_, ?_⟩
    · intro i hi j hj h
      simp only [nsmul_eq_mul, mul_one] at h
      rw [ZMod.natCast_eq_natCast_iff] at h
      obtain ⟨hi1, hi2⟩ := hi
      obtain ⟨hj1, hj2⟩ := hj
      have h' : i - 1 ≡ j - 1 [MOD N] := by
        apply Nat.ModEq.add_right_cancel' 1
        rwa [Nat.sub_add_cancel hi1, Nat.sub_add_cancel hj1]
      have := Nat.ModEq.eq_of_lt_of_lt h' (by omega) (by omega)
      omega
    · exact ⟨by omega, by simp⟩
    · rintro k ⟨hk, h⟩
      rw [nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff] at h
      exact Nat.le_of_dvd (by omega) h
  refine ⟨?_, ?_, part3, ?_, ?_⟩
  · intro G _ _ g i j hj hij hiN h
    refine ⟨?_, by omega, by omega⟩
    have : g ^ (i - j) * g ^ j = 1 * g ^ j := by
      rw [← pow_add, Nat.sub_add_cancel hij.le, one_mul, h]
    exact mul_right_cancel this
  · intro G _ _ g
    have h1 : g ^ orderOf g = 1 := pow_orderOf_eq_one g
    have h2 : orderOf g ≤ Nat.card G := orderOf_le_card
    have h3 := orderOf_pos g
    exact ⟨⟨orderOf g, 0, h3, h2, by simp [h1]⟩, orderOf g, h3, h2, h1⟩
  · rintro G _ g h ⟨k, h1, h2, _⟩
    omega
  · intro h
    obtain ⟨k, h1, h2, h3⟩ := h (Multiplicative (ZMod 2)) (Multiplicative.ofAdd 1)
    have hc : Nat.card (Multiplicative (ZMod 2)) = 2 := by
      rw [Nat.card_eq_fintype_card]; rfl
    have : k = 1 := by omega
    subst this
    rw [pow_one] at h3
    exact absurd h3 (by decide)

/-- x.grp.foundations.order-of-element.07.solution -/
theorem orderOfElement07 :
    (Nat.card (Multiplicative (ZMod 8)) = 8 ∧
      (∀ x : ZMod 8, 2 * x = 0 ↔ x = 0 ∨ x = 4) ∧
      (∀ x : Multiplicative (ZMod 8), orderOf x = 2 ↔ x = Multiplicative.ofAdd 4) ∧
      Nat.card {x : Multiplicative (ZMod 8) // orderOf x = 2} = 1) ∧
    (Nat.card (ZMod 24)ˣ = 8 ∧
      (∀ x : (ZMod 24)ˣ, (x : ZMod 24) ∈ ({1, 5, 7, 11, 13, 17, 19, 23} : Finset (ZMod 24))) ∧
      (∀ x : (ZMod 24)ˣ, x ≠ 1 → orderOf x = 2) ∧
      Nat.card {x : (ZMod 24)ˣ // orderOf x = 2} = 7) ∧
    (∀ (G : Type*) [Group G], Nat.card G = 8 → Nat.card {x : G // orderOf x = 2} ≠ 2) ∧
    (Nat.card (ZMod 15)ˣ = 8 ∧
      (∀ x : (ZMod 15)ˣ, orderOf x = 2 ↔
        (x : ZMod 15) = 4 ∨ (x : ZMod 15) = 11 ∨ (x : ZMod 15) = 14) ∧
      Nat.card {x : (ZMod 15)ˣ // orderOf x = 2} = 3) ∧
    (Nat.card (DihedralGroup 4) = 8 ∧
      Nat.card {x : DihedralGroup 4 // orderOf x = 2} = 5) ∧
    (Nat.card (QuaternionGroup 2) = 8 ∧
      (∀ x : QuaternionGroup 2, orderOf x = 2 ↔ x = QuaternionGroup.a 2) ∧
      Nat.card {x : QuaternionGroup 2 // orderOf x = 2} = 1) := by
  have key : ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G] (x : G),
      orderOf x = 2 ↔ x ^ 2 = 1 ∧ x ≠ 1 := fun G _ _ _ x => orderOf_eq_prime_iff
  have cnt : ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G] (n : ℕ),
      Fintype.card {x : G // x ^ 2 = 1 ∧ x ≠ 1} = n → Nat.card {x : G // orderOf x = 2} = n := by
    intro G _ _ _ n h
    rw [← h, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun x => key G x))
  refine ⟨⟨?_, by decide, ?_, cnt _ 1 (by decide)⟩, ⟨?_, by decide, ?_, cnt _ 7 (by decide)⟩, ?_,
    ⟨?_, ?_, cnt _ 3 (by decide)⟩, ⟨?_, cnt _ 5 (by decide)⟩, ⟨?_, ?_, cnt _ 1 (by decide)⟩⟩
  · rw [Nat.card_eq_fintype_card]; rfl
  · intro x; rw [key]; revert x; decide
  · rw [Nat.card_eq_fintype_card]; decide
  · intro x; rw [key]; revert x; decide
  · intro G _ h h2
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    have := (involution_parity G).2 (by rw [h]; decide)
    rw [h2] at this
    exact absurd this (by decide)
  · rw [Nat.card_eq_fintype_card]; decide
  · intro x; rw [key]; revert x; decide
  · rw [Nat.card_eq_fintype_card]; decide
  · rw [Nat.card_eq_fintype_card]; decide
  · intro x; rw [key]; revert x; decide

/-- x.grp.foundations.order-of-element.12.solution -/
theorem orderOfElement12 :
    (∀ (G : Type*) [Group G] [Finite G] (d : ℕ), 3 ≤ d →
        Even (Nat.card {g : G // orderOf g = d})) ∧
    Nat.card {g : Multiplicative (ZMod 2) // orderOf g = 2} = 1 ∧
    (∀ g : Multiplicative (ZMod 2), orderOf g = 2 ↔ g = Multiplicative.ofAdd 1) ∧
    Nat.card {g : Multiplicative (ZMod 4) // orderOf g = 2} = 1 ∧
    (∀ g : Multiplicative (ZMod 4), orderOf g = 2 ↔ g = Multiplicative.ofAdd 2) ∧
    (∀ (G : Type*) [Group G] [Finite G],
        (Odd (Nat.card G) → Nat.card {x : G // orderOf x = 2} = 0) ∧
        (Even (Nat.card G) → Odd (Nat.card {x : G // orderOf x = 2}))) ∧
    (∀ (G : Type*) [Group G] [Finite G],
        ¬ (0 < Nat.card {x : G // orderOf x = 2} ∧ Even (Nat.card {x : G // orderOf x = 2}))) := by
  have key : ∀ (G : Type) [Group G] (x : G), orderOf x = 2 ↔ x ^ 2 = 1 ∧ x ≠ 1 :=
    fun G _ x => orderOf_eq_prime_iff
  have h2 : ∀ g : Multiplicative (ZMod 2), orderOf g = 2 ↔ g = Multiplicative.ofAdd 1 := by
    intro g; rw [key]; revert g; decide
  have h4 : ∀ g : Multiplicative (ZMod 4), orderOf g = 2 ↔ g = Multiplicative.ofAdd 2 := by
    intro g; rw [key]; revert g; decide
  refine ⟨?_, ?_, h2, ?_, h4, fun G _ _ => involution_parity G, ?_⟩
  · intro G _ _ d hd
    classical
    cases nonempty_fintype G
    let σ : Equiv.Perm {g : G // orderOf g = d} :=
      (Equiv.inv G).subtypeEquiv (fun a => by simp [orderOf_inv])
    have hσ : (⇑σ)^[2 ^ 1] = id := by
      funext x; apply Subtype.ext; simp [σ]
    have h := Equiv.Perm.card_fixedPoints_modEq (p := 2) (n := 1) hσ
    have e : Fintype.card (Function.fixedPoints ⇑σ) = 0 := by
      rw [Fintype.card_eq_zero_iff]
      constructor
      rintro ⟨⟨g, hg⟩, hfix⟩
      have hi : g⁻¹ = g := congrArg Subtype.val hfix
      have : g ^ 2 = 1 := by
        rw [pow_two]; nth_rewrite 1 [← hi]; exact inv_mul_cancel g
      have := Nat.le_of_dvd two_pos (orderOf_dvd_of_pow_eq_one this)
      omega
    rw [e] at h
    rw [Nat.card_eq_fintype_card, even_iff_two_dvd]
    exact (Nat.modEq_zero_iff_dvd).mp h
  · rw [Nat.card_congr (Equiv.subtypeEquivRight h2)]
    exact Nat.card_unique
  · rw [Nat.card_congr (Equiv.subtypeEquivRight h4)]
    exact Nat.card_unique
  · rintro G _ _ ⟨hpos, heven⟩
    rcases Nat.even_or_odd (Nat.card G) with h | h
    · exact (Nat.not_even_iff_odd.mpr ((involution_parity G).2 h)) heven
    · rw [(involution_parity G).1 h] at hpos
      exact lt_irrefl 0 hpos

/-! ### Order of a power -/

/-- x.grp.foundations.order-of-power.03.solution -/
theorem orderOfPower03 {G : Type*} [Group G] (g : G) (hg : orderOf g = 24) :
    (∀ x : G, (x ∈ zpowers g ∧ x ^ 9 = 1) ↔ x = 1 ∨ x = g ^ 8 ∨ x = g ^ 16) ∧
    (∀ x : G, (x ∈ zpowers g ∧ x ^ 16 = 1) ↔
        x = 1 ∨ x = g ^ 3 ∨ x = g ^ 6 ∨ x = g ^ 9 ∨ x = g ^ 12 ∨ x = g ^ 15 ∨ x = g ^ 18 ∨
          x = g ^ 21) ∧
    (∀ x : G, (x ∈ zpowers g ∧ x ^ (-10 : ℤ) = 1) ↔ x = 1 ∨ x = g ^ 12) ∧
    ([1, g ^ 8, g ^ 16] : List G).Nodup ∧
    ([1, g ^ 3, g ^ 6, g ^ 9, g ^ 12, g ^ 15, g ^ 18, g ^ 21] : List G).Nodup ∧
    ([1, g ^ 12] : List G).Nodup ∧
    (g ^ 8) ^ 9 = 1 ∧ (g ^ 4) ^ 9 = g ^ 12 ∧ g ^ 12 ≠ 1 := by
  have hpow : ∀ m : ℕ, g ^ m = 1 ↔ 24 ∣ m := fun m => by
    rw [← hg, orderOf_dvd_iff_pow_eq_one]
  have hrep : ∀ x ∈ zpowers g, ∃ r : ℕ, r < 24 ∧ x = g ^ r := by
    rintro x ⟨n, rfl⟩
    refine ⟨(n % 24).toNat, by omega, ?_⟩
    show g ^ n = g ^ (n % 24).toNat
    rw [← zpow_natCast g, Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))]
    have := (zpow_mod_orderOf g n).symm
    rwa [hg] at this
  have mem : ∀ r : ℕ, g ^ r ∈ zpowers g := fun r => npow_mem_zpowers g r
  have inj : ∀ a b : ℕ, a < 24 → b < 24 → g ^ a = g ^ b → a = b := by
    intro a b ha hb h
    exact pow_injOn_Iio_orderOf (x := g) (by simpa [hg] using ha) (by simpa [hg] using hb) h
  have nodup : ∀ l : List ℕ, (∀ a ∈ l, a < 24) → l.Nodup → (l.map (g ^ ·)).Nodup := by
    intro l hl h
    exact h.map_on (fun a ha b hb e => inj a b (hl a ha) (hl b hb) e)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    constructor
    · rintro ⟨hx, h9⟩
      obtain ⟨r, hr, rfl⟩ := hrep x hx
      rw [← pow_mul, hpow] at h9
      have : r = 0 ∨ r = 8 ∨ r = 16 := by omega
      rcases this with rfl | rfl | rfl <;> simp
    · rintro (rfl | rfl | rfl)
      · simp
      all_goals exact ⟨mem _, by rw [← pow_mul, hpow]; decide⟩
  · intro x
    constructor
    · rintro ⟨hx, h16⟩
      obtain ⟨r, hr, rfl⟩ := hrep x hx
      rw [← pow_mul, hpow] at h16
      have : r = 0 ∨ r = 3 ∨ r = 6 ∨ r = 9 ∨ r = 12 ∨ r = 15 ∨ r = 18 ∨ r = 21 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · simp
      all_goals exact ⟨mem _, by rw [← pow_mul, hpow]; decide⟩
  · intro x
    have e : x ^ (-10 : ℤ) = 1 ↔ x ^ 10 = 1 := by
      rw [zpow_neg, inv_eq_one]; norm_cast
    rw [e]
    constructor
    · rintro ⟨hx, h10⟩
      obtain ⟨r, hr, rfl⟩ := hrep x hx
      rw [← pow_mul, hpow] at h10
      have : r = 0 ∨ r = 12 := by omega
      rcases this with rfl | rfl <;> simp
    · rintro (rfl | rfl)
      · simp
      · exact ⟨mem _, by rw [← pow_mul, hpow]; decide⟩
  · simpa using nodup [0, 8, 16] (by decide) (by decide)
  · simpa using nodup [0, 3, 6, 9, 12, 15, 18, 21] (by decide) (by decide)
  · simpa using nodup [0, 12] (by decide) (by decide)
  · rw [← pow_mul, hpow]; decide
  · rw [← pow_mul, show 4 * 9 = 24 + 12 from rfl, pow_add, (hpow 24).2 dvd_rfl, one_mul]
  · rw [Ne, hpow]; decide

/-- x.grp.foundations.order-of-power.06.solution -/
theorem orderOfPower06 :
    (∀ (G : Type*) [Group G] (g : G), orderOf (g ^ 4) = 15 → orderOf (g ^ 6) = 10 →
        orderOf g = 60) ∧
    (addOrderOf (1 : ZMod 60) = 60 ∧ addOrderOf (4 • (1 : ZMod 60)) = 15 ∧
        addOrderOf (6 • (1 : ZMod 60)) = 10) ∧
    (addOrderOf (1 : ZMod 15) = 15 ∧ addOrderOf (4 • (1 : ZMod 15)) = 15) ∧
    (addOrderOf (1 : ZMod 20) = 20 ∧ addOrderOf (6 • (1 : ZMod 20)) = 10) := by
  have h : ∀ n a : ℕ, n ≠ 0 → addOrderOf (a • (1 : ZMod n)) = n / n.gcd a := by
    intro n a hn
    rw [nsmul_eq_mul, mul_one, ZMod.addOrderOf_coe a hn]
  refine ⟨?_, ⟨ZMod.addOrderOf_one 60, ?_, ?_⟩, ⟨ZMod.addOrderOf_one 15, ?_⟩,
    ⟨ZMod.addOrderOf_one 20, ?_⟩⟩
  · intro G _ g h4 h6
    have h60 : g ^ 60 = 1 := by
      rw [show 60 = 4 * 15 from rfl, pow_mul, ← h4, pow_orderOf_eq_one]
    have hd : orderOf g ∣ 60 := orderOf_dvd_of_pow_eq_one h60
    have hpos : 0 < orderOf g := Nat.pos_of_dvd_of_pos hd (by norm_num)
    rw [orderOf_pow' g (by norm_num)] at h4 h6
    have hle : orderOf g ≤ 60 := Nat.le_of_dvd (by norm_num) hd
    generalize orderOf g = n at *
    interval_cases n <;> revert hd h4 h6 <;> decide
  all_goals rw [h _ _ (by norm_num)]; decide

/-- x.grp.foundations.order-of-power.11.solution -/
theorem orderOfPower11 :
    (∀ (n : ℕ) (a : ℤ), 2 ≤ n → Int.gcd a n = 1 →
        a ^ ((Finset.Icc 1 (n - 1)).filter (fun k => Nat.gcd k n = 1)).card ≡ 1 [ZMOD n]) ∧
    (∀ (p : ℕ) (a : ℤ), p.Prime → a ^ p ≡ a [ZMOD p]) ∧
    3 ^ 100 % 7 = 4 ∧
    7 ^ 2026 % 100 = 49 ∧
    orderOf (7 : ZMod 100) = 4 := by
  refine ⟨?_, ?_, by norm_num, by
    rw [show 2026 = 4 * 506 + 2 from rfl, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num, ?_⟩
  · intro n a hn h
    have hc : ((Finset.Icc 1 (n - 1)).filter (fun k => Nat.gcd k n = 1)).card = Nat.totient n := by
      rw [Nat.totient_eq_card_coprime]
      congr 1
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
      constructor
      · rintro ⟨⟨_, h2⟩, h3⟩
        exact ⟨by omega, Nat.Coprime.symm h3⟩
      · rintro ⟨h1, h2⟩
        have hk : k ≠ 0 := by
          rintro rfl
          rw [Nat.coprime_zero_right] at h2
          omega
        exact ⟨⟨by omega, by omega⟩, Nat.Coprime.symm h2⟩
    rw [hc]
    have hu : IsUnit (a : ZMod n) := by
      rw [ZMod.isUnit_intCast_iff_isCoprime, Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
      exact h
    obtain ⟨u, hu⟩ := hu
    rw [← ZMod.intCast_eq_intCast_iff]
    push_cast
    rw [← hu, ← Units.val_pow_eq_pow_val, ZMod.pow_totient, Units.val_one]
  · intro p a hp
    have : Fact p.Prime := ⟨hp⟩
    rw [← ZMod.intCast_eq_intCast_iff]
    push_cast
    rw [ZMod.pow_card]
  · have := orderOf_eq_prime_pow (x := (7 : ZMod 100)) (p := 2) (n := 1) (by decide) (by decide)
    exact this

/-- x.grp.foundations.order-of-power.20.solution -/
theorem orderOfPower20 :
    (∀ (G : Type*) [Group G] (g : G), orderOf g = 12 →
      (∀ j : ℕ, (g ^ j) ^ 8 = 1 ∨ (g ^ j) ^ 8 = g ^ 8 ∨ (g ^ j) ^ 8 = g ^ 4) ∧
      (∀ x : G, x = 1 ∨ x = g ^ 8 ∨ x = g ^ 4 →
        Set.ncard {j : ℕ | j < 12 ∧ (g ^ j) ^ 8 = x} = 4) ∧
      ([1, g ^ 8, g ^ 4] : List G).Nodup ∧
      {j : ℕ | j < 12 ∧ (g ^ j) ^ 8 = g ^ 4} = {2, 5, 8, 11}) ∧
    (∀ (G : Type*) [Group G] (g : G) (k : ℤ), 0 < orderOf g →
      (∀ x ∈ zpowers g, (∃ y ∈ zpowers g, y ^ k = x) ↔
          x ∈ zpowers (g ^ Int.gcd (orderOf g) k)) ∧
      Nat.card (zpowers (g ^ Int.gcd (orderOf g) k)) = orderOf g / Int.gcd (orderOf g) k ∧
      (∀ x ∈ zpowers (g ^ Int.gcd (orderOf g) k),
          Nat.card {y : G // y ∈ zpowers g ∧ y ^ k = x} = Int.gcd (orderOf g) k) ∧
      (Int.gcd (orderOf g) k = 1 → ∀ x ∈ zpowers g, ∃! y, y ∈ zpowers g ∧ y ^ k = x)) ∧
    ((∀ y : Multiplicative (ZMod 2 × ZMod 2), y ^ 2 = 1) ∧
      Nat.card (Multiplicative (ZMod 2 × ZMod 2)) = 4) := by
  refine ⟨?_, ?_, by decide, by rw [Nat.card_eq_fintype_card]; rfl⟩
  · intro G _ g hg
    have inj : ∀ a b : ℕ, g ^ a = g ^ b ↔ a % 12 = b % 12 := by
      intro a b
      rw [pow_eq_pow_iff_modEq, hg]; rfl
    have e : ∀ j c : ℕ, (g ^ j) ^ 8 = g ^ c ↔ (j * 8) % 12 = c % 12 := by
      intro j c; rw [← pow_mul, inj]
    have fib : ∀ c : ℕ, {j : ℕ | j < 12 ∧ (g ^ j) ^ 8 = g ^ c} =
        ((Finset.range 12).filter (fun j => (j * 8) % 12 = c % 12) : Set ℕ) := by
      intro c; ext j; simp [e]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j
      rw [show (1 : G) = g ^ 0 from (pow_zero g).symm, e, e, e]
      omega
    · intro x hx
      have : ∃ c, (c = 0 ∨ c = 8 ∨ c = 4) ∧ x = g ^ c := by
        rcases hx with rfl | rfl | rfl
        · exact ⟨0, Or.inl rfl, (pow_zero g).symm⟩
        · exact ⟨8, Or.inr (Or.inl rfl), rfl⟩
        · exact ⟨4, Or.inr (Or.inr rfl), rfl⟩
      obtain ⟨c, hc, rfl⟩ := this
      rw [fib, Set.ncard_coe_finset]
      rcases hc with rfl | rfl | rfl <;> decide
    · have h1 : (1 : G) ≠ g ^ 8 := by
        rw [show (1 : G) = g ^ 0 from (pow_zero g).symm, Ne, inj]; decide
      have h2 : (1 : G) ≠ g ^ 4 := by
        rw [show (1 : G) = g ^ 0 from (pow_zero g).symm, Ne, inj]; decide
      have h3 : g ^ 8 ≠ g ^ 4 := by rw [Ne, inj]; decide
      simp [h1, h2, h3]
    · rw [fib]
      rw [show (Finset.range 12).filter (fun j => (j * 8) % 12 = 4 % 12) = {2, 5, 8, 11} by decide]
      simp
  · intro G _ g k hn
    set d := Int.gcd (orderOf g) k with hd
    set H := zpowers g with hH
    have : Finite H := (orderOf_pos_iff.mp hn).finite_zpowers
    have hcyc : IsCyclic H := by rw [hH]; infer_instance
    letI := IsCyclic.commGroup (α := H)
    have hcard : Nat.card H = orderOf g := Nat.card_zpowers g
    let f : H →* H := zpowGroupHom k
    have hf : ∀ y : H, f y = y ^ k := fun y => rfl
    have hdk : (d : ℤ) ∣ k := Int.gcd_dvd_right _ _
    have hdn : d ∣ orderOf g := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_left _ _)
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdn hn
    have bez : g ^ d = (g ^ k) ^ Int.gcdB (orderOf g) k := by
      have e := Int.gcd_eq_gcd_ab (orderOf g) k
      rw [← hd] at e
      rw [← zpow_natCast g d, e, zpow_add, zpow_mul, zpow_natCast g (orderOf g),
        pow_orderOf_eq_one, one_zpow, one_mul, zpow_mul]
    have himg : ∀ x : G, (∃ y ∈ H, y ^ k = x) ↔ x ∈ zpowers (g ^ d) := by
      intro x
      constructor
      · rintro ⟨y, ⟨j, rfl⟩, rfl⟩
        obtain ⟨t, ht⟩ := hdk
        refine ⟨t * j, ?_⟩
        show (g ^ d) ^ (t * j) = (g ^ j) ^ k
        rw [← zpow_natCast g d, ← zpow_mul, ← zpow_mul, ht]
        congr 1; ring
      · rintro ⟨j, rfl⟩
        refine ⟨g ^ (Int.gcdB (orderOf g) k * j), zpow_mem_zpowers _ _, ?_⟩
        show (g ^ (Int.gcdB (orderOf g) k * j)) ^ k = (g ^ d) ^ j
        rw [bez, ← zpow_mul, ← zpow_mul, ← zpow_mul]
        congr 1; ring
    have hker : Nat.card f.ker = d := by
      have e : f.ker = (powMonoidHom k.natAbs : H →* H).ker := by
        ext y
        rw [MonoidHom.mem_ker, MonoidHom.mem_ker, hf, powMonoidHom_apply, pow_natAbs_eq_one]
      rw [e, IsCyclic.card_powMonoidHom_ker, hcard, hd]
      simp [Int.gcd]
    have horder : orderOf (g ^ d) = orderOf g / d := by
      rw [orderOf_pow' g hd0.ne', Nat.gcd_eq_right hdn]
    have hfib : ∀ x ∈ zpowers (g ^ d), Nat.card {y : G // y ∈ H ∧ y ^ k = x} = d := by
      intro x hx
      obtain ⟨y0, hy0, hyk⟩ := (himg x).2 hx
      let y0' : H := ⟨y0, hy0⟩
      have e : f.ker ≃ {y : G // y ∈ H ∧ y ^ k = x} :=
        { toFun := fun z => ⟨((z : H) * y0' : H), ((z : H) * y0').2, by
              have hz : (z : H) ^ k = 1 := z.2
              have : ((z : H) * y0') ^ k = y0' ^ k := by rw [mul_zpow, hz, one_mul]
              have := congrArg Subtype.val this
              simpa [y0', hyk] using this⟩
          invFun := fun y => ⟨⟨y.1, y.2.1⟩ * y0'⁻¹, by
              rw [MonoidHom.mem_ker, hf, mul_zpow, inv_zpow, mul_inv_eq_one]
              apply Subtype.ext
              simp [y0', y.2.2, hyk]⟩
          left_inv := fun z => by
            apply Subtype.ext
            show (z : H) * y0' * y0'⁻¹ = z
            exact mul_inv_cancel_right _ _
          right_inv := fun y => by
            apply Subtype.ext
            show (((⟨y.1, y.2.1⟩ : H) * y0'⁻¹ * y0' : H) : G) = y.1
            rw [inv_mul_cancel_right] }
      rw [← Nat.card_congr e, hker]
    refine ⟨fun x _ => himg x, ?_, hfib, ?_⟩
    · rw [Nat.card_zpowers, horder]
    · intro h1 x hx
      have hx' : x ∈ zpowers (g ^ d) := by rw [h1, pow_one]; exact hx
      have c := hfib x hx'
      rw [h1, Nat.card_eq_one_iff_unique] at c
      obtain ⟨hs, ⟨y⟩⟩ := c
      refine ⟨y.1, y.2, fun z hz => ?_⟩
      exact congrArg Subtype.val (hs.elim ⟨z, hz⟩ y)

/-! ### The subgroup lattice -/

/-- The complex roots of unity of `2`-power order. -/
def mu : Subgroup ℂˣ where
  carrier := {z | ∃ k : ℕ, z ^ 2 ^ k = 1}
  one_mem' := ⟨0, one_pow _⟩
  mul_mem' := by
    rintro a b ⟨k, hk⟩ ⟨l, hl⟩
    refine ⟨k + l, ?_⟩
    rw [mul_pow, pow_add, pow_mul, hk, mul_comm (2 ^ k), pow_mul b, hl]
    simp
  inv_mem' := by
    rintro a ⟨k, hk⟩
    exact ⟨k, by rw [inv_pow, hk, inv_one]⟩

/-- `μ_{2^k}` inside `mu`. -/
def muK (k : ℕ) : Subgroup mu := (rootsOfUnity (2 ^ k) ℂ).subgroupOf mu

theorem mem_muK (k : ℕ) (z : mu) : z ∈ muK k ↔ (z : ℂˣ) ^ 2 ^ k = 1 := by
  simp [muK, mem_subgroupOf, mem_rootsOfUnity]

theorem muK_le_mu (k : ℕ) : rootsOfUnity (2 ^ k) ℂ ≤ mu := fun z hz =>
  ⟨k, (mem_rootsOfUnity _ _).1 hz⟩

theorem card_muK (k : ℕ) : Nat.card (muK k) = 2 ^ k := by
  have : NeZero (2 ^ k) := ⟨by positivity⟩
  rw [muK, Nat.card_congr (subgroupOfEquivOfLe (muK_le_mu k)).toEquiv, Complex.card_rootsOfUnity]

instance (k : ℕ) : Finite (muK k) :=
  Nat.finite_of_card_ne_zero (by rw [card_muK]; positivity)

/-- The standard generator of `μ_{2^k}`. -/
noncomputable def zeta (k : ℕ) : mu :=
  have h := Complex.isPrimitiveRoot_exp (2 ^ k) (by positivity)
  ⟨(h.isUnit (by positivity)).unit, k, by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, h.pow_eq_one, Units.val_one]⟩

theorem orderOf_zeta (k : ℕ) : orderOf (zeta k) = 2 ^ k := by
  have h := Complex.isPrimitiveRoot_exp (2 ^ k) (by positivity)
  rw [← orderOf_coe, ← orderOf_units]
  exact h.eq_orderOf.symm

theorem zeta_val (k : ℕ) : (((zeta k : mu) : ℂˣ) : ℂ) =
    Complex.cos (2 * Real.pi / 2 ^ k) + Complex.sin (2 * Real.pi / 2 ^ k) * Complex.I := by
  rw [← Complex.exp_mul_I]
  show Complex.exp (2 * Real.pi * Complex.I / ((2 ^ k : ℕ) : ℂ)) = _
  congr 1
  push_cast
  ring

theorem zpowers_of_order (z : mu) (k : ℕ) (h : orderOf z = 2 ^ k) : zpowers z = muK k := by
  apply eq_of_le_of_card_ge
  · rw [zpowers_le, mem_muK, ← h, ← SubmonoidClass.coe_pow, pow_orderOf_eq_one]
    rfl
  · rw [card_muK, Nat.card_zpowers, h]

theorem exists_order (z : mu) : ∃ k, orderOf z = 2 ^ k := by
  obtain ⟨k, hk⟩ := z.2
  have : z ^ 2 ^ k = 1 := Subtype.ext (by simpa using hk)
  obtain ⟨m, _, hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (orderOf_dvd_of_pow_eq_one this)
  exact ⟨m, hm⟩

theorem muK_strictMono : StrictMono muK := by
  apply strictMono_nat_of_lt_succ
  intro k
  refine lt_of_le_of_ne ?_ ?_
  · intro z hz
    rw [mem_muK] at hz ⊢
    rw [pow_succ, pow_mul, hz, one_pow]
  · intro h
    have := congrArg (fun H : Subgroup mu => Nat.card H) h
    simp only [card_muK] at this
    have := Nat.pow_right_injective le_rfl this
    omega

theorem mu_subgroups (H : Subgroup mu) : H = ⊤ ∨ ∃ k, H = muK k := by
  classical
  have gen : ∀ z ∈ H, ∀ m, orderOf z = 2 ^ m → muK m ≤ H := by
    intro z hz m hm
    rw [← zpowers_of_order z m hm, zpowers_le]; exact hz
  by_cases hb : ∃ B, ∀ z ∈ H, ∀ m, orderOf z = 2 ^ m → m ≤ B
  · right
    have hb' := Nat.find_spec hb
    refine ⟨Nat.find hb, le_antisymm ?_ ?_⟩
    · intro z hz
      obtain ⟨m, hm⟩ := exists_order z
      have hle := hb' z hz m hm
      apply muK_strictMono.monotone hle
      rw [← zpowers_of_order z m hm]; exact mem_zpowers z
    · rcases Nat.eq_zero_or_pos (Nat.find hb) with h0 | hpos
      · rw [h0]
        intro z hz
        rw [mem_muK] at hz
        have : z = 1 := Subtype.ext (by simpa using hz)
        rw [this]; exact H.one_mem
      · have := Nat.find_min hb (m := Nat.find hb - 1) (by omega)
        push Not at this
        obtain ⟨z, hz, m, hm, hlt⟩ := this
        have := hb' z hz m hm
        have e : m = Nat.find hb := by omega
        rw [← e]; exact gen z hz m hm
  · left
    rw [eq_top_iff]
    intro z _
    obtain ⟨m, hm⟩ := exists_order z
    push Not at hb
    obtain ⟨w, hw, n, hn, hlt⟩ := hb m
    apply gen w hw n hn
    apply muK_strictMono.monotone hlt.le
    rw [← zpowers_of_order z m hm]; exact mem_zpowers z

theorem mu_infinite : Infinite mu := by
  apply Infinite.of_injective zeta
  intro a b h
  have := congrArg orderOf h
  rw [orderOf_zeta, orderOf_zeta] at this
  exact Nat.pow_right_injective le_rfl this

theorem mu_not_cyclic : ¬ IsCyclic mu := by
  intro h
  obtain ⟨g, hg⟩ := h.exists_generator
  obtain ⟨m, hm⟩ := exists_order g
  have htop : zpowers g = ⊤ := (eq_top_iff' _).2 hg
  have hfin : IsOfFinOrder g := orderOf_pos_iff.mp (by rw [hm]; positivity)
  have : Finite (zpowers g) := hfin.finite_zpowers
  rw [htop] at this
  have : Finite mu := Finite.of_equiv _ (topEquiv (G := mu)).toEquiv
  exact (not_finite_iff_infinite.mpr mu_infinite) this

theorem mu_chain (H K : Subgroup mu) : H ≤ K ∨ K ≤ H := by
  rcases mu_subgroups H with rfl | ⟨a, rfl⟩
  · exact Or.inr le_top
  rcases mu_subgroups K with rfl | ⟨b, rfl⟩
  · exact Or.inl le_top
  rcases le_total a b with h | h
  · exact Or.inl (muK_strictMono.monotone h)
  · exact Or.inr (muK_strictMono.monotone h)

/-- x.grp.foundations.subgroup-lattice.13.solution -/
theorem subgroupLattice13 :
    (∀ (G : Type*) [Group G], (∀ H K : Subgroup G, H ≤ K ∨ K ≤ H) → ∀ x y : G, x * y = y * x) ∧
    ((∀ H K : Subgroup mu, H ≤ K ∨ K ≤ H) ∧ ¬ IsCyclic mu ∧ Infinite mu ∧
      (∀ z : mu, IsOfFinOrder z) ∧ StrictMono muK ∧ (∀ k, Finite (muK k)) ∧
      (∀ H : Subgroup mu, H = ⊤ ∨ ∃ k, H = muK k) ∧
      ¬ (∀ (G : Type) [Group G], (∀ H K : Subgroup G, H ≤ K ∨ K ≤ H) → IsCyclic G)) ∧
    (∀ (G : Type*) [Group G] [Finite G], (∀ H K : Subgroup G, H ≤ K ∨ K ≤ H) → IsCyclic G) ∧
    ((∃ D : AddSubgroup (ZMod 2 × ZMod 2), (D : Set (ZMod 2 × ZMod 2)) = {(0, 0), (1, 1)} ∧
        ¬ ∃ A B : AddSubgroup (ZMod 2), D = A.prod B) ∧
      Nat.card (AddSubgroup (ZMod 2)) = 2 ∧
      Nat.card (AddSubgroup (ZMod 2 × ZMod 2)) = 5) := by
  refine ⟨?_, ⟨mu_chain, mu_not_cyclic, mu_infinite, ?_, muK_strictMono, fun k => inferInstance,
    mu_subgroups, fun h => mu_not_cyclic (h mu mu_chain)⟩, ?_, ?_, ?_, ?_⟩
  · intro G _ hc x y
    have key : ∀ a b : G, zpowers a ≤ zpowers b → a * b = b * a := by
      intro a b h
      obtain ⟨k, hk⟩ := h (mem_zpowers a)
      rw [← hk]; exact ((Commute.refl b).zpow_left k).eq
    rcases hc (zpowers x) (zpowers y) with h | h
    · exact key x y h
    · exact (key y x h).symm
  · intro z
    obtain ⟨m, hm⟩ := exists_order z
    exact orderOf_pos_iff.mp (by rw [hm]; positivity)
  · intro G _ _ hc
    have : Nonempty G := ⟨1⟩
    obtain ⟨g0, hg0⟩ := Finite.exists_max (fun g : G => Nat.card (zpowers g))
    refine ⟨g0, fun g => ?_⟩
    rcases hc (zpowers g) (zpowers g0) with h | h
    · exact h (mem_zpowers g)
    · have : zpowers g0 = zpowers g := eq_of_le_of_card_ge h (hg0 g)
      show g ∈ zpowers g0
      rw [this]; exact mem_zpowers g
  · have mem : ∀ x : ZMod 2 × ZMod 2, x = (0, 0) ∨ x = (1, 1) → ∀ y, y = (0, 0) ∨ y = (1, 1) →
        x + y = (0, 0) ∨ x + y = (1, 1) := by decide
    refine ⟨{ carrier := {x | x = (0, 0) ∨ x = (1, 1)}
              zero_mem' := Or.inl rfl
              add_mem' := fun ha hb => mem _ ha _ hb
              neg_mem' := fun {x} hx => by
                have : -x = x := by revert x; decide
                rw [this]; exact hx }, ?_, ?_⟩
    · ext x; simp
    · rintro ⟨A, B, h⟩
      have h11 : ((1, 1) : ZMod 2 × ZMod 2) ∈ A.prod B := by
        rw [← h]; exact Or.inr rfl
      rw [AddSubgroup.mem_prod] at h11
      have h10 : ((1, 0) : ZMod 2 × ZMod 2) ∈ A.prod B := by
        rw [AddSubgroup.mem_prod]; exact ⟨h11.1, zero_mem _⟩
      rw [← h] at h10
      have : ((1, 0) : ZMod 2 × ZMod 2) = (0, 0) ∨ ((1, 0) : ZMod 2 × ZMod 2) = (1, 1) := h10
      exact absurd this (by decide)
  · rw [Nat.card_congr (AddSubgroup.toSubgroup (A := ZMod 2)).toEquiv, card_subgroups_eq]
    decide
  · rw [Nat.card_congr (AddSubgroup.toSubgroup (A := ZMod 2 × ZMod 2)).toEquiv, card_subgroups_eq]
    decide

theorem chain_proper_of_fg (G : Type*) [Group G] [Group.FG G] (H : ℕ → Subgroup G)
    (hm : Monotone H) (hne : ∀ i, H i ≠ ⊤) : (⋃ i, (H i : Set G)) ≠ Set.univ := by
  intro hu
  obtain ⟨S, hS, hfin⟩ := Group.fg_iff.mp (inferInstance : Group.FG G)
  have h1 : ∀ x : G, ∃ i, x ∈ H i := by
    intro x
    have : x ∈ ⋃ i, (H i : Set G) := by rw [hu]; trivial
    simpa using this
  choose f hf using h1
  apply hne (hfin.toFinset.sup f)
  rw [eq_top_iff, ← hS, closure_le]
  intro x hx
  exact hm (Finset.le_sup (hfin.mem_toFinset.mpr hx)) (hf x)

/-- x.grp.foundations.subgroup-lattice.17.solution -/
theorem subgroupLattice17 :
    (∀ (G : Type*) [Group G] [Group.FG G] (H : ℕ → Subgroup G), Monotone H → (∀ i, H i ≠ ⊤) →
        (⋃ i, (H i : Set G)) ≠ Set.univ) ∧
    (∀ (G : Type*) [Group G] [Countable G], ¬ Group.FG G →
        Infinite G ∧ ∃ H : ℕ → Subgroup G, StrictMono H ∧ (∀ i, H i ≠ ⊤) ∧
          (⋃ i, (H i : Set G)) = Set.univ) ∧
    (let Q : ℕ → AddSubgroup ℚ := fun n => AddSubgroup.zmultiples (1 / (n.factorial : ℚ));
      Monotone Q ∧ (∀ n, (1 / (2 * n.factorial) : ℚ) ∉ Q n) ∧ (⋃ n, (Q n : Set ℚ)) = Set.univ) ∧
    ¬ AddGroup.FG ℚ := by
  have Qpart : (let Q : ℕ → AddSubgroup ℚ := fun n => AddSubgroup.zmultiples (1 / (n.factorial : ℚ));
      Monotone Q ∧ (∀ n, (1 / (2 * n.factorial) : ℚ) ∉ Q n) ∧
        (⋃ n, (Q n : Set ℚ)) = Set.univ) := by
    intro Q
    have hne : ∀ n : ℕ, (n.factorial : ℚ) ≠ 0 := fun n => by
      exact_mod_cast n.factorial_ne_zero
    refine ⟨?_, ?_, ?_⟩
    · intro a b hab
      show AddSubgroup.zmultiples _ ≤ AddSubgroup.zmultiples _
      rw [AddSubgroup.zmultiples_le, AddSubgroup.mem_zmultiples_iff]
      obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial hab
      refine ⟨c, ?_⟩
      have hc0 : (c : ℚ) ≠ 0 := by
        have : c ≠ 0 := by
          rintro rfl
          exact b.factorial_ne_zero (by simpa using hc)
        exact_mod_cast this
      rw [hc, zsmul_eq_mul]
      push_cast
      have := hne a
      field_simp
    · intro n h
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp h
      rw [zsmul_eq_mul] at hk
      have := hne n
      field_simp at hk
      have h2 : (k : ℤ) * 2 = 1 := by exact_mod_cast hk
      omega
    · rw [Set.eq_univ_iff_forall]
      intro x
      refine Set.mem_iUnion.mpr ⟨x.den, AddSubgroup.mem_zmultiples_iff.mpr ?_⟩
      obtain ⟨c, hc⟩ := Nat.dvd_factorial x.den_pos le_rfl
      refine ⟨x.num * c, ?_⟩
      have hd : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
      have hc0 : (c : ℚ) ≠ 0 := by
        have : c ≠ 0 := by
          rintro rfl
          exact x.den.factorial_ne_zero (by simpa using hc)
        exact_mod_cast this
      rw [zsmul_eq_mul, hc]
      push_cast
      conv_rhs => rw [← Rat.num_div_den x]
      field_simp
  refine ⟨fun G _ _ => chain_proper_of_fg G, ?_, Qpart, ?_⟩
  · intro G _ _ hfg
    have hinf : Infinite G := by
      rw [← not_finite_iff_infinite]
      intro _
      exact hfg inferInstance
    refine ⟨hinf, ?_⟩
    obtain ⟨g, hg⟩ := exists_surjective_nat G
    let K : ℕ → Subgroup G := fun n => closure (g '' Set.Iio n)
    have Kmono : Monotone K := fun a b h =>
      closure_mono (Set.image_mono (Set.Iio_subset_Iio h))
    have Kne : ∀ n, K n ≠ ⊤ := by
      intro n h
      apply hfg
      exact Group.fg_iff.mpr ⟨g '' Set.Iio n, h, (Set.finite_Iio n).image g⟩
    have Kmem : ∀ n, g n ∈ K (n + 1) := fun n =>
      subset_closure ⟨n, Nat.lt_succ_self n, rfl⟩
    have step : ∀ n, ∃ m, K n < K m := by
      intro n
      obtain ⟨x, hx⟩ : ∃ x, x ∉ K n := by
        by_contra h
        push Not at h
        exact Kne n ((eq_top_iff' _).2 h)
      obtain ⟨j, rfl⟩ := hg x
      refine ⟨max n (j + 1), lt_of_le_of_ne (Kmono (le_max_left _ _)) ?_⟩
      intro h
      apply hx
      rw [h]
      exact Kmono (le_max_right _ _) (Kmem j)
    choose s hs using step
    let φ : ℕ → ℕ := fun i => Nat.rec 0 (fun _ p => s p) i
    have hstrict : StrictMono (fun i => K (φ i)) := strictMono_nat_of_lt_succ (fun i => hs (φ i))
    have φmono : StrictMono φ := strictMono_nat_of_lt_succ (fun i => by
      by_contra h
      exact absurd (Kmono (not_lt.mp h)) (not_le_of_gt (hs (φ i))))
    refine ⟨fun i => K (φ i), hstrict, fun i => Kne _, ?_⟩
    rw [Set.eq_univ_iff_forall]
    intro x
    obtain ⟨j, rfl⟩ := hg x
    exact Set.mem_iUnion.mpr ⟨j + 1, Kmono (φmono.id_le (j + 1)) (Kmem j)⟩
  · intro h
    have : Group.FG (Multiplicative ℚ) := GroupFG.iff_add_fg.mpr h
    obtain ⟨hm, hn, hu⟩ := Qpart
    refine chain_proper_of_fg (Multiplicative ℚ) (fun n => AddSubgroup.toSubgroup
      (AddSubgroup.zmultiples (1 / (n.factorial : ℚ)))) ?_ ?_ ?_
    · exact fun a b hab => AddSubgroup.toSubgroup.monotone (hm hab)
    · intro n h
      apply hn n
      have : Multiplicative.ofAdd (1 / (2 * n.factorial) : ℚ) ∈ (⊤ : Subgroup (Multiplicative ℚ)) :=
        mem_top _
      rw [← h] at this
      exact this
    · rw [Set.eq_univ_iff_forall]
      intro x
      have : Multiplicative.toAdd x ∈
          ⋃ n : ℕ, (AddSubgroup.zmultiples (1 / (n.factorial : ℚ)) : Set ℚ) := by
        rw [hu]; trivial
      obtain ⟨n, hx⟩ := Set.mem_iUnion.mp this
      exact Set.mem_iUnion.mpr ⟨n, hx⟩

/-- x.grp.foundations.subgroup-lattice.18.solution -/
theorem subgroupLattice18 :
    (∀ (G : Type*) [Group G] [Finite G], (∃! M : Subgroup G, IsCoatom M) →
        IsCyclic G ∧ ∃ p n : ℕ, p.Prime ∧ 1 ≤ n ∧ Nat.card G = p ^ n) ∧
    (∀ (G : Type*) [Group G] (g : G) (p n : ℕ), p.Prime → 1 ≤ n → (∀ x, x ∈ zpowers g) →
        orderOf g = p ^ n →
        (∀ H : Subgroup G, ∃ i ≤ n, H = zpowers (g ^ p ^ i)) ∧
        (∀ i ≤ n, Nat.card (zpowers (g ^ p ^ i)) = p ^ (n - i)) ∧
        (∀ i < n, zpowers (g ^ p ^ (i + 1)) < zpowers (g ^ p ^ i)) ∧
        IsCoatom (zpowers (g ^ p)) ∧ ∃! M : Subgroup G, IsCoatom M) := by
  constructor
  · intro G _ _ ⟨M, hM, huniq⟩
    obtain ⟨g, hg⟩ : ∃ g, g ∉ M := by
      by_contra h
      push Not at h
      exact hM.1 ((eq_top_iff' _).2 h)
    have under : ∀ H : Subgroup G, H ≠ ⊤ → H ≤ M := by
      intro H hH
      rcases eq_top_or_exists_le_coatom H with h | ⟨N, hN, hle⟩
      · exact absurd h hH
      · rwa [huniq N hN] at hle
    have htop : zpowers g = ⊤ := by
      by_contra h
      exact hg (under _ h (mem_zpowers g))
    have hcyc : IsCyclic G := ⟨g, fun x => show x ∈ zpowers g by rw [htop]; trivial⟩
    refine ⟨hcyc, ?_⟩
    have hN : orderOf g = Nat.card G := orderOf_eq_card_of_forall_mem_zpowers
      (fun x => by rw [htop]; trivial)
    have h1 : Nat.card G ≠ 1 := by
      intro h
      have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp h).1
      exact hM.1 (Subsingleton.elim _ _)
    have inM : ∀ q : ℕ, q.Prime → q ∣ Nat.card G → g ^ q ∈ M := by
      intro q hq hdvd
      apply under _ _ (mem_zpowers _)
      intro h
      have hc : Nat.card (zpowers (g ^ q)) = Nat.card G := by
        rw [h]; exact card_top
      rw [Nat.card_zpowers, orderOf_pow' g hq.ne_zero, hN, Nat.gcd_eq_right hdvd] at hc
      exact absurd hc (Nat.ne_of_lt (Nat.div_lt_self Nat.card_pos hq.one_lt))
    have hp : (Nat.card G).minFac.Prime := Nat.minFac_prime h1
    have uniq : ∀ q : ℕ, q.Prime → q ∣ Nat.card G → q = (Nat.card G).minFac := by
      intro q hq hdvd
      by_contra hne
      have a := inM q hq hdvd
      have b := inM _ hp (Nat.minFac_dvd _)
      have co : Nat.Coprime q (Nat.card G).minFac := (Nat.coprime_primes hq hp).mpr hne
      have bez := Nat.gcd_eq_gcd_ab q (Nat.card G).minFac
      rw [co.gcd_eq_one] at bez
      apply hg
      have e : g = (g ^ q) ^ Nat.gcdA q (Nat.card G).minFac *
          (g ^ (Nat.card G).minFac) ^ Nat.gcdB q (Nat.card G).minFac := by
        rw [← zpow_natCast g q, ← zpow_natCast g (Nat.card G).minFac, ← zpow_mul, ← zpow_mul,
          ← zpow_add, ← bez]
        simp
      rw [e]
      exact M.mul_mem (M.zpow_mem a _) (M.zpow_mem b _)
    have e : Nat.card G = (Nat.card G).minFac ^ (Nat.card G).primeFactorsList.length :=
      Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' (fun {d} hd hdvd => uniq d hd hdvd)
    refine ⟨_, _, hp, ?_, e⟩
    rcases Nat.eq_zero_or_pos (Nat.card G).primeFactorsList.length with h0 | h0
    · rw [h0, pow_zero] at e; exact absurd e h1
    · exact h0
  · intro G _ g p n hp hn hgen hord
    have hcyc : IsCyclic G := ⟨g, hgen⟩
    have hN : Nat.card G = p ^ n := by rw [← hord, orderOf_eq_card_of_forall_mem_zpowers hgen]
    have : Finite G := Nat.finite_of_card_ne_zero (by rw [hN]; exact pow_ne_zero _ hp.ne_zero)
    have hcard : ∀ i ≤ n, Nat.card (zpowers (g ^ p ^ i)) = p ^ (n - i) := by
      intro i hi
      rw [Nat.card_zpowers, orderOf_pow' g (pow_ne_zero _ hp.ne_zero), hord,
        Nat.gcd_eq_right (pow_dvd_pow p hi), Nat.pow_div hi hp.pos]
    have all : ∀ H : Subgroup G, ∃ i ≤ n, H = zpowers (g ^ p ^ i) := by
      intro H
      have hd := card_subgroup_dvd_card H
      rw [hN, Nat.dvd_prime_pow hp] at hd
      obtain ⟨m, hm, e⟩ := hd
      refine ⟨n - m, Nat.sub_le _ _, eq_of_card_eq _ _ ?_⟩
      rw [e, hcard _ (Nat.sub_le _ _), Nat.sub_sub_self hm]
    have le1 : ∀ i j : ℕ, i ≤ j → zpowers (g ^ p ^ j) ≤ zpowers (g ^ p ^ i) := by
      intro i j h
      rw [zpowers_le]
      obtain ⟨c, hc⟩ := pow_dvd_pow p h
      rw [hc, pow_mul]
      exact npow_mem_zpowers _ _
    have strict : ∀ i < n, zpowers (g ^ p ^ (i + 1)) < zpowers (g ^ p ^ i) := by
      intro i hi
      refine lt_of_le_of_ne (le1 i (i + 1) (Nat.le_succ i)) (fun h => ?_)
      have := congrArg (fun K : Subgroup G => Nat.card K) h
      simp only [hcard (i + 1) hi, hcard i hi.le] at this
      have := Nat.pow_right_injective hp.two_le this
      omega
    have top : zpowers (g ^ p ^ 0) = ⊤ := by
      rw [pow_zero, pow_one, eq_top_iff']; exact hgen
    have proper : ∀ H : Subgroup G, H ≠ ⊤ → H ≤ zpowers (g ^ p) := by
      intro H hH
      obtain ⟨i, _, rfl⟩ := all H
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · exact absurd top hH
      · have := le1 1 i hi
        rwa [pow_one] at this
    have coat : IsCoatom (zpowers (g ^ p)) := by
      have ne : zpowers (g ^ p) ≠ ⊤ := by
        have := strict 0 hn
        rw [top, zero_add, pow_one] at this
        exact this.ne
      refine ⟨ne, fun K hK => ?_⟩
      by_contra h
      exact absurd (proper K h) (not_le_of_gt hK)
    refine ⟨all, hcard, strict, coat, zpowers (g ^ p), coat, fun M hM => ?_⟩
    exact (hM.le_iff_eq coat.1).mp (proper M hM.1) |>.symm

/-! ### Subgroups of cyclic groups -/

theorem zpowers_le_iff_dvd {G : Type*} [Group G] (a : G) (j k : ℤ) (hk : k ∣ (orderOf a : ℤ)) :
    zpowers (a ^ j) ≤ zpowers (a ^ k) ↔ k ∣ j := by
  rw [zpowers_le, mem_zpowers_zpow_iff a k j hk]

theorem sup_zpow {G : Type*} [Group G] (a : G) (j k : ℤ) :
    zpowers (a ^ j) ⊔ zpowers (a ^ k) = zpowers (a ^ (Int.gcd j k : ℤ)) := by
  apply le_antisymm
  · refine sup_le ?_ ?_
    · obtain ⟨t, ht⟩ := Int.gcd_dvd_left j k
      rw [zpowers_le]
      exact ⟨t, by show (a ^ (Int.gcd j k : ℤ)) ^ t = a ^ j; rw [← zpow_mul, ← ht]⟩
    · obtain ⟨t, ht⟩ := Int.gcd_dvd_right j k
      rw [zpowers_le]
      exact ⟨t, by show (a ^ (Int.gcd j k : ℤ)) ^ t = a ^ k; rw [← zpow_mul, ← ht]⟩
  · rw [zpowers_le, Int.gcd_eq_gcd_ab, zpow_add, zpow_mul, zpow_mul]
    exact mul_mem (Subgroup.mem_sup_left (zpow_mem (mem_zpowers _) _))
      (Subgroup.mem_sup_right (zpow_mem (mem_zpowers _) _))

theorem inf_zpow {G : Type*} [Group G] (a : G) (ha : orderOf a = 0) (j k : ℤ) :
    zpowers (a ^ j) ⊓ zpowers (a ^ k) = zpowers (a ^ (Int.lcm j k : ℤ)) := by
  have d : ∀ c : ℤ, c ∣ (orderOf a : ℤ) := fun c => by rw [ha]; exact dvd_zero c
  apply le_antisymm
  · rintro x ⟨h1, h2⟩
    obtain ⟨m, rfl⟩ := zpowers_le.mpr (zpow_mem (mem_zpowers a) j) h1
    have h1' := (mem_zpowers_zpow_iff a j m (d _)).1 h1
    have h2' := (mem_zpowers_zpow_iff a k m (d _)).1 h2
    exact (mem_zpowers_zpow_iff a _ m (d _)).2 (Int.coe_lcm_dvd h1' h2')
  · exact le_inf ((zpowers_le_iff_dvd a _ _ (d _)).2 (Int.dvd_lcm_left _ _))
      ((zpowers_le_iff_dvd a _ _ (d _)).2 (Int.dvd_lcm_right _ _))

/-- x.grp.foundations.subgroups-of-cyclic.07.solution -/
theorem subgroupsOfCyclic07 {G : Type*} [Group G] (g : G) (hgen : ∀ x, x ∈ zpowers g)
    (hg : orderOf g = 36) :
    (Nat.card (Subgroup G) = 9 ∧
      (∀ H : Subgroup G, ∃ c ∈ ({1, 2, 3, 4, 6, 9, 12, 18, 36} : Finset ℕ), H = zpowers (g ^ c)) ∧
      (∀ c ∈ ({1, 2, 3, 4, 6, 9, 12, 18, 36} : Finset ℕ),
        Nat.card (zpowers (g ^ c)) = 36 / c) ∧
      (∃ e : Fin 3 × Fin 3 ≃o Subgroup G,
        ∀ q : Fin 3 × Fin 3, Nat.card (e q) = 2 ^ (q.1 : ℕ) * 3 ^ (q.2 : ℕ))) ∧
    ((∀ H : Subgroup G, IsCoatom H ↔ H = zpowers (g ^ 2) ∨ H = zpowers (g ^ 3)) ∧
      (∀ H : Subgroup G, IsAtom H ↔ H = zpowers (g ^ 18) ∨ H = zpowers (g ^ 12))) ∧
    (zpowers (g ^ 8) = zpowers (g ^ 4) ∧ zpowers (g ^ 30) = zpowers (g ^ 6) ∧
      Nat.card (zpowers (g ^ 8)) = 9 ∧ Nat.card (zpowers (g ^ 30)) = 6 ∧
      zpowers (g ^ 8) ⊓ zpowers (g ^ 30) = zpowers (g ^ 12) ∧
      Nat.card (zpowers (g ^ 12)) = 3 ∧
      zpowers (g ^ 8) ⊔ zpowers (g ^ 30) = zpowers (g ^ 2) ∧
      Nat.card (zpowers (g ^ 2)) = 18) ∧
    ((∃ H : Fin 5 → Subgroup G, StrictMono H ∧ H 0 = ⊥ ∧ H 4 = ⊤ ∧
        ∀ i, Nat.card (H i) = (![1, 2, 4, 12, 36] : Fin 5 → ℕ) i) ∧
      (∀ (l : ℕ) (H : Fin (l + 1) → Subgroup G), StrictMono H → l ≤ 4)) := by
  have hcyc : IsCyclic G := ⟨g, hgen⟩
  have hN : Nat.card G = 36 := by rw [← hg, orderOf_eq_card_of_forall_mem_zpowers hgen]
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have hcard : ∀ c : ℕ, c ≠ 0 → Nat.card (zpowers (g ^ c)) = 36 / Nat.gcd 36 c := by
    intro c hc
    rw [Nat.card_zpowers, orderOf_pow' g hc, hg]
  let c : Fin 3 × Fin 3 → ℕ := fun q => 2 ^ (2 - (q.1 : ℕ)) * 3 ^ (2 - (q.2 : ℕ))
  let f : Fin 3 × Fin 3 → Subgroup G := fun q => zpowers (g ^ c q)
  have fcard : ∀ q, Nat.card (f q) = 2 ^ (q.1 : ℕ) * 3 ^ (q.2 : ℕ) := by
    intro q
    have h : ∀ q : Fin 3 × Fin 3, c q ≠ 0 ∧
        36 / Nat.gcd 36 (c q) = 2 ^ (q.1 : ℕ) * 3 ^ (q.2 : ℕ) := by decide
    rw [hcard _ (h q).1, (h q).2]
  have cdvd : ∀ q, (c q : ℤ) ∣ (orderOf g : ℤ) := by
    intro q
    have h : ∀ q : Fin 3 × Fin 3, c q ∣ 36 := by decide
    rw [hg]; exact_mod_cast h q
  have fle : ∀ q r, f q ≤ f r ↔ q ≤ r := by
    intro q r
    have h1 : f q ≤ f r ↔ (c r : ℤ) ∣ (c q : ℤ) := by
      have := zpowers_le_iff_dvd g (c q) (c r) (cdvd r)
      rwa [zpow_natCast, zpow_natCast] at this
    have h2 : ∀ q r : Fin 3 × Fin 3, c r ∣ c q ↔ q.1 ≤ r.1 ∧ q.2 ≤ r.2 := by decide
    rw [h1, Int.natCast_dvd_natCast, h2]; rfl
  have finj : Function.Injective f := fun q r h =>
    le_antisymm ((fle q r).1 h.le) ((fle r q).1 h.ge)
  have fsurj : Function.Surjective f := by
    intro H
    have hd := card_subgroup_dvd_card H
    rw [hN] at hd
    have h : ∀ d ∈ Nat.divisors 36, ∃ q : Fin 3 × Fin 3, 2 ^ (q.1 : ℕ) * 3 ^ (q.2 : ℕ) = d := by
      decide
    obtain ⟨q, hq⟩ := h _ (Nat.mem_divisors.mpr ⟨hd, by norm_num⟩)
    exact ⟨q, eq_of_card_eq _ _ (by rw [fcard, hq])⟩
  let e : Fin 3 × Fin 3 ≃o Subgroup G :=
    { Equiv.ofBijective f ⟨finj, fsurj⟩ with map_rel_iff' := fun {q r} => fle q r }
  have ef : ∀ q, e q = f q := fun _ => rfl
  have ix : ∀ H : Subgroup G, ∃ q, H = f q := fun H => by
    obtain ⟨q, hq⟩ := fsurj H; exact ⟨q, hq.symm⟩
  refine ⟨⟨?_, ?_, ?_, e, fun q => by rw [ef]; exact fcard q⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [← Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card]; rfl
  · intro H
    obtain ⟨q, rfl⟩ := ix H
    have h : ∀ q : Fin 3 × Fin 3, c q ∈ ({1, 2, 3, 4, 6, 9, 12, 18, 36} : Finset ℕ) := by decide
    exact ⟨c q, h q, rfl⟩
  · intro d hd
    have h : ∀ d ∈ ({1, 2, 3, 4, 6, 9, 12, 18, 36} : Finset ℕ), d ≠ 0 ∧
        36 / Nat.gcd 36 d = 36 / d := by decide
    rw [hcard d (h d hd).1, (h d hd).2]
  · intro H
    obtain ⟨q, rfl⟩ := ix H
    have h2 : zpowers (g ^ 2) = f (1, 2) := rfl
    have h3 : zpowers (g ^ 3) = f (2, 1) := rfl
    rw [h2, h3, finj.eq_iff, finj.eq_iff, ← ef, OrderIso.isCoatom_iff]
    have h : ∀ q : Fin 3 × Fin 3,
        (q ≠ (2, 2) ∧ ∀ r, q ≤ r → q ≠ r → r = (2, 2)) ↔ q = (1, 2) ∨ q = (2, 1) := by decide
    have t : (⊤ : Fin 3 × Fin 3) = (2, 2) := rfl
    rw [← h q]
    unfold IsCoatom
    rw [t]
    refine and_congr Iff.rfl (forall_congr' fun r => ?_)
    rw [lt_iff_le_and_ne, and_imp]
  · intro H
    obtain ⟨q, rfl⟩ := ix H
    have h2 : zpowers (g ^ 18) = f (1, 0) := rfl
    have h3 : zpowers (g ^ 12) = f (0, 1) := rfl
    rw [h2, h3, finj.eq_iff, finj.eq_iff, ← ef, OrderIso.isAtom_iff]
    have h : ∀ q : Fin 3 × Fin 3,
        (q ≠ (0, 0) ∧ ∀ r, r ≤ q → r ≠ q → r = (0, 0)) ↔ q = (1, 0) ∨ q = (0, 1) := by decide
    have t : (⊥ : Fin 3 × Fin 3) = (0, 0) := rfl
    rw [← h q]
    unfold IsAtom
    rw [t]
    refine and_congr Iff.rfl (forall_congr' fun r => ?_)
    rw [lt_iff_le_and_ne, and_imp]
  · have dv : ∀ d : ℕ, d ∣ 36 → (d : ℤ) ∣ (orderOf g : ℤ) := fun d h => by
      rw [hg]; exact_mod_cast h
    have eqz : ∀ a b : ℕ, a ∣ 36 → b ∣ 36 → a ∣ b → b ∣ a → zpowers (g ^ a) = zpowers (g ^ b) := by
      intro a b _ _ h1 h2
      rw [Nat.dvd_antisymm h1 h2]
    have same : ∀ a b : ℕ, b ∣ 36 → b ∣ a → zpowers (g ^ a) ≤ zpowers (g ^ b) := by
      intro a b hb h
      have := (zpowers_le_iff_dvd g a b (dv b hb)).2 (by exact_mod_cast h)
      rwa [zpow_natCast, zpow_natCast] at this
    have e8 : zpowers (g ^ 8) = zpowers (g ^ 4) := by
      refine eq_of_card_eq _ _ ?_
      rw [hcard 8 (by norm_num), hcard 4 (by norm_num)]; decide
    have e30 : zpowers (g ^ 30) = zpowers (g ^ 6) := by
      refine eq_of_card_eq _ _ ?_
      rw [hcard 30 (by norm_num), hcard 6 (by norm_num)]; decide
    have m : ∀ q r s : Fin 3 × Fin 3, q ⊓ r = s → f q ⊓ f r = f s := by
      intro q r s h; rw [← ef, ← ef, ← ef, ← h, e.map_inf]
    have j : ∀ q r s : Fin 3 × Fin 3, q ⊔ r = s → f q ⊔ f r = f s := by
      intro q r s h; rw [← ef, ← ef, ← ef, ← h, e.map_sup]
    have h4 : zpowers (g ^ 4) = f (0, 2) := rfl
    have h6 : zpowers (g ^ 6) = f (1, 1) := rfl
    have h12 : zpowers (g ^ 12) = f (0, 1) := rfl
    have h2 : zpowers (g ^ 2) = f (1, 2) := rfl
    refine ⟨e8, e30, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hcard 8 (by norm_num)]; decide
    · rw [hcard 30 (by norm_num)]; decide
    · rw [e8, e30, h4, h6, h12]; exact m _ _ _ (by decide)
    · rw [hcard 12 (by norm_num)]; decide
    · rw [e8, e30, h4, h6, h2]; exact j _ _ _ (by decide)
    · rw [hcard 2 (by norm_num)]; decide
  · let s : Fin 5 → Fin 3 × Fin 3 := ![(0, 0), (1, 0), (2, 0), (2, 1), (2, 2)]
    have sm : ∀ a b : Fin 5, a < b → s a ≤ s b ∧ s a ≠ s b := by decide
    refine ⟨fun i => e (s i), ?_, ?_, ?_, ?_⟩
    · intro a b h
      exact e.strictMono (lt_of_le_of_ne (sm a b h).1 (sm a b h).2)
    · show e ⊥ = ⊥
      exact e.map_bot
    · show e ⊤ = ⊤
      exact e.map_top
    · intro i
      show Nat.card (f (s i)) = _
      rw [fcard]
      revert i; decide
  · intro l H hH
    let k : Fin (l + 1) → ℕ := fun i => ((e.symm (H i)).1 : ℕ) + ((e.symm (H i)).2 : ℕ)
    have km : StrictMono k := by
      intro a b h
      have h' := e.symm.strictMono (hH h)
      have mono : ∀ q r : Fin 3 × Fin 3, q ≤ r → q ≠ r →
          (q.1 : ℕ) + (q.2 : ℕ) < (r.1 : ℕ) + (r.2 : ℕ) := by decide
      exact mono _ _ h'.le h'.ne
    have lb : ∀ (i : ℕ) (hi : i < l + 1), i ≤ k ⟨i, hi⟩ := by
      intro i
      induction i with
      | zero => intro _; exact Nat.zero_le _
      | succ i ih =>
          intro hi
          have := km (show (⟨i, by omega⟩ : Fin (l + 1)) < ⟨i + 1, hi⟩ from Nat.lt_succ_self i)
          have := ih (by omega)
          omega
    have h1 := lb l (Nat.lt_succ_self l)
    have h2 : ∀ q : Fin 3 × Fin 3, (q.1 : ℕ) + (q.2 : ℕ) ≤ 4 := by decide
    exact h1.trans (h2 _)

theorem subgroup_eq_zpowers_pow {G : Type*} [Group G] (a : G) (hgen : ∀ x, x ∈ zpowers a)
    (H : Subgroup G) : ∃ k : ℕ, H = zpowers (a ^ k) := by
  have : IsCyclic G := ⟨a, hgen⟩
  obtain ⟨h, hh⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq H).mp inferInstance
  have e : H = zpowers h := hh.symm
  obtain ⟨m, hm⟩ := hgen h
  refine ⟨m.natAbs, ?_⟩
  rw [e, ← hm]
  show zpowers (a ^ m) = zpowers (a ^ m.natAbs)
  rcases Int.natAbs_eq m with h1 | h1
  · conv_lhs => rw [h1, zpow_natCast]
  · conv_lhs => rw [h1, zpow_neg, zpow_natCast, zpowers_inv]

/-- x.grp.foundations.subgroups-of-cyclic.08.solution -/
theorem subgroupsOfCyclic08 {G : Type*} [Group G] (a : G) (hgen : ∀ x, x ∈ zpowers a)
    (ha : orderOf a = 0) :
    (zpowers (a ^ 12) ⊓ zpowers (a ^ 18) = zpowers (a ^ 36) ∧
      zpowers (a ^ 12) ⊔ zpowers (a ^ 18) = zpowers (a ^ 6)) ∧
    (zpowers (a ^ (-4 : ℤ)) ⊓ zpowers (a ^ 6) = zpowers (a ^ 12) ∧
      zpowers (a ^ (-4 : ℤ)) ⊔ zpowers (a ^ 6) = zpowers (a ^ 2)) ∧
    ((⊥ : Subgroup G) = zpowers (a ^ 0) ∧ ⊥ ⊓ zpowers (a ^ 7) = zpowers (a ^ 0) ∧
      ⊥ ⊔ zpowers (a ^ 7) = zpowers (a ^ 7)) ∧
    ((∀ H : Subgroup G, zpowers (a ^ 12) ≤ H ↔
        ∃ k ∈ ({1, 2, 3, 4, 6, 12} : Finset ℕ), H = zpowers (a ^ k)) ∧
      Set.InjOn (fun k : ℕ => zpowers (a ^ k)) ({1, 2, 3, 4, 6, 12} : Finset ℕ) ∧
      Infinite G) ∧
    ((∀ H : Subgroup G, zpowers (a ^ 36) < H ∧ H < zpowers (a ^ 6) ↔
        H = zpowers (a ^ 12) ∨ H = zpowers (a ^ 18)) ∧
      ¬ zpowers (a ^ 12) ≤ zpowers (a ^ 18) ∧ ¬ zpowers (a ^ 18) ≤ zpowers (a ^ 12)) := by
  have d : ∀ c : ℤ, c ∣ (orderOf a : ℤ) := fun c => by rw [ha]; exact dvd_zero c
  have le : ∀ j k : ℕ, zpowers (a ^ j) ≤ zpowers (a ^ k) ↔ k ∣ j := by
    intro j k
    have := zpowers_le_iff_dvd a j k (d _)
    rwa [zpow_natCast, zpow_natCast, Int.natCast_dvd_natCast] at this
  have inj : ∀ j k : ℕ, zpowers (a ^ j) = zpowers (a ^ k) ↔ j = k := by
    intro j k
    constructor
    · intro h
      exact Nat.dvd_antisymm ((le k j).1 h.ge) ((le j k).1 h.le)
    · rintro rfl; rfl
  have inf : ∀ (j k : ℤ) (l : ℕ), Int.lcm j k = l →
      zpowers (a ^ j) ⊓ zpowers (a ^ k) = zpowers (a ^ l) := by
    intro j k l h
    rw [inf_zpow a ha, h, zpow_natCast]
  have sup : ∀ (j k : ℤ) (l : ℕ), Int.gcd j k = l →
      zpowers (a ^ j) ⊔ zpowers (a ^ k) = zpowers (a ^ l) := by
    intro j k l h
    rw [sup_zpow a, h, zpow_natCast]
  have bot : (⊥ : Subgroup G) = zpowers (a ^ 0) := by
    rw [pow_zero, zpowers_one_eq_bot]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨bot, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · simpa only [zpow_ofNat] using inf 12 18 36 (by decide)
  · simpa only [zpow_ofNat] using sup 12 18 6 (by decide)
  · simpa only [zpow_ofNat] using inf (-4) 6 12 (by decide)
  · simpa only [zpow_ofNat] using sup (-4) 6 2 (by decide)
  · rw [bot_inf_eq, bot]
  · rw [bot_sup_eq]
  · intro H
    obtain ⟨k, rfl⟩ := subgroup_eq_zpowers_pow a hgen H
    have h : k ∣ 12 ↔ k ∈ ({1, 2, 3, 4, 6, 12} : Finset ℕ) := by
      have : (12 : ℕ).divisors = {1, 2, 3, 4, 6, 12} := by decide
      rw [← this, Nat.mem_divisors]
      simp
    rw [le, h]
    constructor
    · intro hk; exact ⟨k, hk, rfl⟩
    · rintro ⟨j, hj, e⟩
      rw [(inj _ _).1 e]; exact hj
  · intro j _ k _ h
    exact (inj j k).1 h
  · have : orderOf a = 0 := ha
    rw [orderOf_eq_zero_iff] at this
    exact Infinite.of_injective (fun n : ℕ => a ^ n)
      (injective_pow_iff_not_isOfFinOrder.mpr this)
  · intro H
    obtain ⟨k, rfl⟩ := subgroup_eq_zpowers_pow a hgen H
    rw [lt_iff_le_not_ge, lt_iff_le_not_ge, le, le, le, le, inj, inj]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      have hk : k ∈ Nat.divisors 36 := Nat.mem_divisors.mpr ⟨h1, by norm_num⟩
      have h : ∀ k ∈ Nat.divisors 36, ¬ 36 ∣ k → 6 ∣ k → ¬ k ∣ 6 → k = 12 ∨ k = 18 := by decide
      exact h k hk h2 h3 h4
    · rintro (rfl | rfl) <;> decide
  · rw [le]; decide
  · rw [le]; decide

theorem inf_ne_bot_of_infinite_cyclic {G : Type*} [Group G] [IsCyclic G] [Infinite G]
    (H K : Subgroup G) (hH : H ≠ ⊥) (hK : K ≠ ⊥) : H ⊓ K ≠ ⊥ := by
  obtain ⟨a, hgen⟩ := IsCyclic.exists_generator (α := G)
  have ha : orderOf a = 0 := Infinite.orderOf_eq_zero_of_forall_mem_zpowers hgen
  obtain ⟨j, rfl⟩ := subgroup_eq_zpowers_pow a hgen H
  obtain ⟨k, rfl⟩ := subgroup_eq_zpowers_pow a hgen K
  have nz : ∀ m : ℕ, zpowers (a ^ m) ≠ ⊥ → m ≠ 0 := by
    rintro m h rfl
    exact h (by rw [pow_zero, zpowers_one_eq_bot])
  have hj := nz j hH
  have hk := nz k hK
  intro h
  have mem : a ^ (j * k) ∈ zpowers (a ^ j) ⊓ zpowers (a ^ k) := by
    constructor
    · rw [pow_mul]; exact npow_mem_zpowers _ _
    · rw [mul_comm, pow_mul]; exact npow_mem_zpowers _ _
  rw [h, mem_bot] at mem
  have := orderOf_dvd_of_pow_eq_one mem
  rw [ha, zero_dvd_iff] at this
  exact (mul_ne_zero hj hk) this

theorem int_prod_not_cyclic : ¬ IsAddCyclic (ℤ × ℤ) := by
  intro h
  obtain ⟨⟨a, b⟩, hg⟩ := h.exists_generator
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp (hg (1, 0))
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp (hg (0, 1))
  simp only [Prod.smul_mk, Prod.mk.injEq, smul_eq_mul] at hm hn
  have hb : b = 0 := by
    have hm0 : m ≠ 0 := by
      rintro rfl
      simp at hm
    exact (mul_eq_zero.mp hm.2).resolve_left hm0
  rw [hb, mul_zero] at hn
  exact zero_ne_one hn.2

/-- x.grp.foundations.subgroups-of-cyclic.12.solution -/
theorem subgroupsOfCyclic12 :
    (∀ (G : Type*) [Group G] [IsCyclic G] [Infinite G] (H K : Subgroup G), H ≠ ⊥ → K ≠ ⊥ →
        H ⊓ K ≠ ⊥) ∧
    ((AddSubgroup.zmultiples ((1, 0) : ℤ × ℤ)) ≠ ⊥ ∧
      (AddSubgroup.zmultiples ((0, 1) : ℤ × ℤ)) ≠ ⊥ ∧
      AddSubgroup.zmultiples ((1, 0) : ℤ × ℤ) ⊓ AddSubgroup.zmultiples ((0, 1) : ℤ × ℤ) = ⊥) ∧
    ¬ IsAddCyclic (ℤ × ℤ) ∧
    (∀ (C : Type*) [Group C] [IsCyclic C] [Infinite C] (H : Subgroup C),
        IsEmpty (Multiplicative (ℤ × ℤ) ≃* H)) := by
  refine ⟨fun G _ _ _ H K => inf_ne_bot_of_infinite_cyclic H K, ⟨?_, ?_, ?_⟩,
    int_prod_not_cyclic, ?_⟩
  · rw [Ne, AddSubgroup.zmultiples_eq_bot]; decide
  · rw [Ne, AddSubgroup.zmultiples_eq_bot]; decide
  · rw [eq_bot_iff]
    rintro x ⟨h1, h2⟩
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp h1
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp h2
    rw [AddSubgroup.mem_bot, ← hm]
    have h := hm.trans hn.symm
    simp only [Prod.smul_mk, Prod.mk.injEq, smul_eq_mul, mul_one, mul_zero] at h
    rw [h.1, zero_smul]
  · intro C _ _ _ H
    constructor
    intro e
    have : IsCyclic (Multiplicative (ℤ × ℤ)) := e.isCyclic.mpr inferInstance
    exact int_prod_not_cyclic (isCyclic_multiplicative_iff.mp this)

/-- x.grp.foundations.subgroups-of-cyclic.13.solution -/
theorem subgroupsOfCyclic13 :
    ((¬ ∀ x y : Equiv.Perm (Fin 3), x * y = y * x) ∧ ¬ IsCyclic (Equiv.Perm (Fin 3)) ∧
      (∀ H : Subgroup (Equiv.Perm (Fin 3)), H ≠ ⊤ → IsCyclic H) ∧
      (∀ H : Subgroup (Equiv.Perm (Fin 3)), H = ⊥ ∨ H = zpowers (Equiv.swap 0 1) ∨
        H = zpowers (Equiv.swap 0 2) ∨ H = zpowers (Equiv.swap 1 2) ∨
        H = zpowers (finRotate 3) ∨ H = ⊤) ∧
      (let a : Equiv.Perm (Fin 3) := Equiv.swap 0 1; let b : Equiv.Perm (Fin 3) := Equiv.swap 0 2;
        (a * b) 0 = 2 ∧ (a * b) 2 = 1 ∧ (a * b) 1 = 0 ∧
        (b * a) 0 = 1 ∧ (b * a) 1 = 2 ∧ (b * a) 2 = 0)) ∧
    (Infinite mu ∧ ¬ IsCyclic mu ∧ (∀ H : Subgroup mu, H ≠ ⊤ → IsCyclic H) ∧
      (∀ H : Subgroup mu, H ≠ ⊤ → ∃ k : ℕ, H = zpowers (zeta k)) ∧
      (∀ k : ℕ, (((zeta k : mu) : ℂˣ) : ℂ) =
        Complex.cos (2 * Real.pi / 2 ^ k) + Complex.sin (2 * Real.pi / 2 ^ k) * Complex.I)) ∧
    (Nat.card (Multiplicative (ZMod 4)) = 4 ∧
      Nat.card (Subgroup (Multiplicative (ZMod 4))) = 3 ∧
      (∀ (G : Type*) [Group G] [Finite G], Nat.card G < 4 → Nat.card (Subgroup G) ≠ 3)) := by
  have noncomm : ¬ ∀ x y : Equiv.Perm (Fin 3), x * y = y * x := by decide
  have six : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card]; decide
  have proper : ∀ H : Subgroup (Equiv.Perm (Fin 3)), H ≠ ⊤ → IsCyclic H := by
    intro H hH
    have hd := card_subgroup_dvd_card H
    rw [six] at hd
    have h6 : Nat.card H ≠ 6 := fun h =>
      hH (eq_top_of_card_eq H (by rw [h, six]))
    have h : ∀ d ∈ Nat.divisors 6, d ≠ 6 → d = 1 ∨ d = 2 ∨ d = 3 := by decide
    rcases h _ (Nat.mem_divisors.mpr ⟨hd, by norm_num⟩) h6 with h1 | h2 | h3
    · have : Subsingleton H := (Nat.card_eq_one_iff_unique.mp h1).1
      infer_instance
    · exact isCyclic_of_prime_card (p := 2) h2
    · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      exact isCyclic_of_prime_card (p := 3) h3
  have z : ∀ H : Subgroup mu, H ≠ ⊤ → ∃ k : ℕ, H = zpowers (zeta k) := by
    intro H hH
    rcases mu_subgroups H with h | ⟨k, rfl⟩
    · exact absurd h hH
    · exact ⟨k, (zpowers_of_order _ k (orderOf_zeta k)).symm⟩
  refine ⟨⟨noncomm, ?_, proper, ?_, by decide⟩,
    ⟨mu_infinite, mu_not_cyclic, ?_, z, zeta_val⟩, ?_, ?_, ?_⟩
  · intro h
    letI := IsCyclic.commGroup (α := Equiv.Perm (Fin 3))
    exact noncomm (fun x y => by
      obtain ⟨g, hg⟩ := h.exists_generator
      obtain ⟨m, rfl⟩ := mem_zpowers_iff.mp (hg x)
      obtain ⟨n, rfl⟩ := mem_zpowers_iff.mp (hg y)
      exact (Commute.zpow_zpow_self g m n).eq)
  · intro H
    by_cases hH : H = ⊤
    · simp [hH]
    have := proper H hH
    obtain ⟨h, hh⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq H).mp this
    have e : H = zpowers h := hh.symm
    have all : ∀ x : Equiv.Perm (Fin 3), x = 1 ∨ x = Equiv.swap 0 1 ∨ x = Equiv.swap 0 2 ∨
        x = Equiv.swap 1 2 ∨ x = finRotate 3 ∨ x = (finRotate 3)⁻¹ := by decide
    rcases all h with a | a | a | a | a | a <;> rw [a] at e
    · left; rw [e, zpowers_one_eq_bot]
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr (Or.inl e))
    · exact Or.inr (Or.inr (Or.inr (Or.inl e)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e))))
    · rw [zpowers_inv] at e
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e))))
  · intro H hH
    obtain ⟨k, rfl⟩ := z H hH
    infer_instance
  · rw [Nat.card_eq_fintype_card]; rfl
  · rw [card_subgroups_eq]; decide
  · intro G _ _ h
    have hpos : 0 < Nat.card G := Nat.card_pos
    have prime : ∀ p : ℕ, p.Prime → Nat.card G = p → Nat.card (Subgroup G) ≠ 3 := by
      intro p hp e h3
      have : Fact (Nat.card G).Prime := ⟨e ▸ hp⟩
      have hle : Nat.card (Subgroup G) ≤ 2 := by
        have : Function.Surjective (fun b : Bool => if b then (⊤ : Subgroup G) else ⊥) := by
          intro H
          rcases H.eq_bot_or_eq_top_of_prime_card with r | r
          · exact ⟨false, by simp [r]⟩
          · exact ⟨true, by simp [r]⟩
        have := Nat.card_le_card_of_surjective _ this
        simpa using this
      omega
    have : Nat.card G = 1 ∨ Nat.card G = 2 ∨ Nat.card G = 3 := by omega
    rcases this with h1 | h2 | h3
    · have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp h1).1
      have : Nat.card (Subgroup G) = 1 := Nat.card_unique
      omega
    · exact prime 2 Nat.prime_two h2
    · exact prime 3 Nat.prime_three h3

/-- x.grp.foundations.subgroups-of-cyclic.14.solution -/
theorem subgroupsOfCyclic14 :
    (∀ s : Finset ℚ, (∃ b : ℕ, 0 < b ∧
        AddSubgroup.closure (s : Set ℚ) ≤ AddSubgroup.zmultiples (1 / (b : ℚ))) ∧
      IsAddCyclic (AddSubgroup.closure (s : Set ℚ))) ∧
    ¬ AddGroup.FG ℚ ∧
    (∀ K : AddSubgroup ℚ, IsEmpty (ℤ × ℤ ≃+ K)) := by
  have partA : ∀ s : Finset ℚ, (∃ b : ℕ, 0 < b ∧
        AddSubgroup.closure (s : Set ℚ) ≤ AddSubgroup.zmultiples (1 / (b : ℚ))) ∧
      IsAddCyclic (AddSubgroup.closure (s : Set ℚ)) := by
    intro s
    have hb : 0 < ∏ x ∈ s, x.den := Finset.prod_pos (fun x _ => x.den_pos)
    have le : AddSubgroup.closure (s : Set ℚ) ≤
        AddSubgroup.zmultiples (1 / ((∏ x ∈ s, x.den : ℕ) : ℚ)) := by
      rw [AddSubgroup.closure_le]
      intro x hx
      obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun x : ℚ => x.den) hx
      refine AddSubgroup.mem_zmultiples_iff.mpr ⟨x.num * c, ?_⟩
      have hd : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
      have hc0 : (c : ℚ) ≠ 0 := by
        have : c ≠ 0 := by
          rintro rfl
          rw [mul_zero] at hc
          omega
        exact_mod_cast this
      rw [zsmul_eq_mul, hc]
      push_cast
      conv_rhs => rw [← Rat.num_div_den x]
      field_simp
    exact ⟨⟨_, hb, le⟩, isAddCyclic_of_injective (AddSubgroup.inclusion le)
      (AddSubgroup.inclusion_injective le)⟩
  have notfg : ¬ AddGroup.FG ℚ := by
    rintro h
    obtain ⟨S, hS, hfin⟩ := AddGroup.fg_iff.mp h
    obtain ⟨⟨b, hb, le⟩, _⟩ := partA hfin.toFinset
    rw [hfin.coe_toFinset, hS] at le
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (le (AddSubgroup.mem_top (1 / (2 * b) : ℚ)))
    have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
    rw [zsmul_eq_mul] at hk
    field_simp at hk
    have h2 : (k : ℤ) * 2 = 1 := by exact_mod_cast hk
    omega
  refine ⟨partA, notfg, fun K => ⟨fun e => ?_⟩⟩
  classical
  let s : Finset ℚ := {((e (1, 0) : K) : ℚ), ((e (0, 1) : K) : ℚ)}
  have hs : AddSubgroup.closure (s : Set ℚ) = K := by
    apply le_antisymm
    · rw [AddSubgroup.closure_le]
      intro x hx
      simp only [s, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact (e (1, 0)).2
      · exact (e (0, 1)).2
    · intro x hx
      obtain ⟨⟨m, n⟩, h⟩ := e.surjective ⟨x, hx⟩
      have d : ((m, n) : ℤ × ℤ) = m • (1, 0) + n • (0, 1) := by
        ext <;> simp
      rw [d, map_add, map_zsmul, map_zsmul] at h
      have h' := congrArg Subtype.val h
      rw [AddSubgroup.coe_add, AddSubgroup.coe_zsmul, AddSubgroup.coe_zsmul] at h'
      change _ = x at h'
      rw [← h']
      exact add_mem (zsmul_mem (AddSubgroup.subset_closure (by simp [s])) _)
        (zsmul_mem (AddSubgroup.subset_closure (by simp [s])) _)
  have c := (partA s).2
  rw [hs] at c
  exact int_prod_not_cyclic (isAddCyclic_of_surjective e.symm.toAddMonoidHom e.symm.surjective)

end Arche.Lessons.Sol.L1.B50

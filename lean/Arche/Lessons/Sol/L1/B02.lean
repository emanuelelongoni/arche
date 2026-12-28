import Mathlib

/-!
Certificates for witnesses of false claims in the foundations of group theory (batch L1-B02).
-/

namespace Arche.Lessons.Sol.L1.B02

open Equiv Subgroup

/-- `grp.foundations.false-commuting-is-transitive.witness` -/
theorem commuting_is_transitive_witness :
    (Commute (swap (0 : Fin 3) 1) 1 ∧ Commute (1 : Perm (Fin 3)) (swap 0 2) ∧
      ¬ Commute (swap (0 : Fin 3) 1) (swap 0 2)) ∧
    (let a : Perm (Fin 4) := swap 0 1
     let b : Perm (Fin 4) := swap 0 1 * swap 2 3
     let c : Perm (Fin 4) := swap 0 2 * swap 1 3
     Commute a b ∧ Commute b c ∧ b * c = swap 0 3 * swap 1 2 ∧ c * b = swap 0 3 * swap 1 2 ∧
       a * c = swap 0 2 * swap 2 1 * swap 1 3 ∧ c * a = swap 0 3 * swap 3 1 * swap 1 2 ∧
       ¬ Commute a c ∧ (∀ g : Perm (Fin 4), (∀ h, Commute g h) → g = 1) ∧ ¬ ∀ h, Commute b h) ∧
    (∀ (G : Type) [Group G] (b : G),
      ∃ H : Subgroup G, ∀ x, x ∈ H ↔ Commute x b) ∧
    ¬ (∀ (G : Type) [Group G] (a b c : G), Commute a b → Commute b c → Commute a c) := by
  have h1 : Commute (swap (0 : Fin 3) 1) 1 ∧ Commute (1 : Perm (Fin 3)) (swap 0 2) ∧
      ¬ Commute (swap (0 : Fin 3) 1) (swap 0 2) := by
    refine ⟨Commute.one_right _, Commute.one_left _, ?_⟩
    unfold Commute SemiconjBy; decide
  refine ⟨h1, ?_, ?_, ?_⟩
  · unfold Commute SemiconjBy; decide
  · intro G _ b
    refine ⟨Subgroup.centralizer {b}, fun x => ?_⟩
    rw [Subgroup.mem_centralizer_iff]
    simp [Commute, SemiconjBy, eq_comm]
  · intro h
    exact h1.2.2 (h _ _ _ _ h1.1 h1.2.1)

/-- `grp.foundations.false-commuting-powers-give-commuting.witness` -/
theorem commuting_powers_witness :
    (let a : Perm (Fin 3) := swap 0 1
     let b : Perm (Fin 3) := swap 0 2
     Commute (a ^ (0 : ℤ)) b ∧ ¬ Commute a b) ∧
    (let r : Perm (Fin 4) := finRotate 4
     let s : Perm (Fin 4) := swap 1 3
     r ^ 2 = swap 0 2 * swap 1 3 ∧ r ^ 2 ≠ 1 ∧ Commute (r ^ 2) s ∧
       r * s = swap 0 1 * swap 2 3 ∧ s * r = swap 0 3 * swap 1 2 ∧ ¬ Commute r s ∧
       Nat.card (closure {r, s}) = 8 ∧
       (∀ g ∈ closure {r, s}, (∀ h ∈ closure {r, s}, Commute g h) ↔ g = 1 ∨ g = r ^ 2) ∧
       (∀ x ∈ zpowers (r ^ 2), x = 1 ∨ x = r ^ 2) ∧ r ∉ zpowers (r ^ 2)) ∧
    (∀ (G : Type) [Group G], ∀ x ∈ zpowers (1 : G), x = 1) ∧
    (∀ (G : Type) [Group G] (a : G) (m : ℤ), IsOfFinOrder a → Int.gcd m (orderOf a) = 1 →
      ∃ u : ℤ, a = (a ^ m) ^ u) ∧
    ¬ (∀ (G : Type) [Group G] (a b : G) (m : ℤ), Commute (a ^ m) b → Commute a b) := by
  have h1 : Commute ((swap (0 : Fin 3) 1) ^ (0 : ℤ)) (swap 0 2) ∧
      ¬ Commute (swap (0 : Fin 3) 1) (swap 0 2) := by
    refine ⟨by rw [zpow_zero]; exact Commute.one_left _, ?_⟩
    unfold Commute SemiconjBy; decide
  refine ⟨h1, ?_, ?_, ?_, ?_⟩
  · intro r s
    let L : Finset (Perm (Fin 4)) := {1, r, r ^ 2, r ^ 3, s, r * s, r ^ 2 * s, r ^ 3 * s}
    have hmul : ∀ x ∈ L, ∀ y ∈ L, x * y ∈ L := by decide
    have hinv : ∀ x ∈ L, x⁻¹ ∈ L := by decide
    have hone : (1 : Perm (Fin 4)) ∈ L := by decide
    let H : Subgroup (Perm (Fin 4)) :=
      { carrier := {x | x ∈ L}
        mul_mem' := fun hx hy => hmul _ hx _ hy
        one_mem' := hone
        inv_mem' := fun hx => hinv _ hx }
    have hr : r ∈ closure {r, s} := subset_closure (by simp)
    have hs : s ∈ closure {r, s} := subset_closure (by simp)
    have hcl : closure {r, s} = H := by
      apply le_antisymm
      · rw [closure_le]
        rintro x (rfl | rfl)
        · show r ∈ L
          decide
        · show s ∈ L
          decide
      · intro x hx
        change x ∈ L at hx
        simp only [L, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact one_mem _
        · exact hr
        · exact pow_mem hr _
        · exact pow_mem hr _
        · exact hs
        · exact mul_mem hr hs
        · exact mul_mem (pow_mem hr _) hs
        · exact mul_mem (pow_mem hr _) hs
    have hmem : ∀ x, x ∈ closure {r, s} ↔ x ∈ L := fun x => by rw [hcl]; rfl
    have hc : ∀ g ∈ L, (∀ h ∈ L, g * h = h * g) ↔ g = 1 ∨ g = r ^ 2 := by decide
    have hr2 : r ^ 2 * r ^ 2 = 1 := by decide
    have hz : ∀ x ∈ zpowers (r ^ 2), x = 1 ∨ x = r ^ 2 := by
      intro x hx
      let K : Subgroup (Perm (Fin 4)) :=
        { carrier := {x | x = 1 ∨ x = r ^ 2}
          mul_mem' := by
            rintro x y (rfl | rfl) (rfl | rfl)
            · exact Or.inl (one_mul _)
            · exact Or.inr (one_mul _)
            · exact Or.inr (mul_one _)
            · exact Or.inl hr2
          one_mem' := Or.inl rfl
          inv_mem' := by
            rintro x (rfl | rfl)
            · exact Or.inl inv_one
            · exact Or.inr (inv_eq_of_mul_eq_one_right hr2) }
      have : zpowers (r ^ 2) ≤ K := by
        rw [zpowers_le]; exact Or.inr rfl
      exact this hx
    refine ⟨by decide, by decide, by unfold Commute SemiconjBy; decide, by decide, by decide,
      by unfold Commute SemiconjBy; decide, ?_, ?_, hz, ?_⟩
    · rw [hcl]
      have : Nat.card H = L.card := by
        rw [← Nat.card_eq_finsetCard]
        rfl
      rw [this]; decide
    · intro g hg
      rw [hmem] at hg
      simp only [hmem]
      exact hc g hg
    · intro h
      rcases hz _ h with h | h
      · exact absurd h (by decide)
      · exact absurd h (by decide)
  · intro G _ x hx
    rwa [zpowers_one_eq_bot, mem_bot] at hx
  · intro G _ a m _ hm
    refine ⟨Int.gcdA m (orderOf a), ?_⟩
    have h := Int.gcd_eq_gcd_ab m (orderOf a)
    rw [hm, Nat.cast_one] at h
    conv_lhs => rw [← zpow_one a, h]
    rw [zpow_add, zpow_mul, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow, mul_one]
  · intro h
    exact h1.2 (h _ _ _ 0 h1.1)

/-- `grp.foundations.false-commuting-product-order-is-lcm.witness` -/
theorem commuting_product_order_witness :
    (let a : ZMod 2 := 1
     addOrderOf a = 2 ∧ AddCommute a a ∧ Nat.lcm (addOrderOf a) (addOrderOf a) = 2 ∧
       a + a = 0 ∧ addOrderOf (a + a) = 1 ∧
       AddSubgroup.zmultiples a = AddSubgroup.zmultiples a ∧ (1 : ℕ) • a = -a ∧ (1 : ℕ) • a ≠ 0) ∧
    (∀ (G : Type) [Group G] (a : G),
      Commute a a⁻¹ ∧ orderOf a⁻¹ = orderOf a ∧ a * a⁻¹ = 1 ∧ zpowers a⁻¹ = zpowers a) ∧
    (∀ p ∈ ([(2, 4), (1, 2), (2, 2), (2, 10), (3, 3), (1, 5)] : List (ZMod 12 × ZMod 12)),
      addOrderOf (p.1 + p.2) ≠ Nat.lcm (addOrderOf p.1) (addOrderOf p.2)) ∧
    (∀ (G : Type) [Group G] (a b : G) (k : ℕ), Commute a b → (a * b) ^ k = 1 →
      a ^ k = (b ^ k)⁻¹ ∧ (zpowers a ⊓ zpowers b = ⊥ → a ^ k = 1 ∧ b ^ k = 1)) ∧
    ¬ (∀ (G : Type) [Group G] (a b : G), Commute a b →
      orderOf (a * b) = Nat.lcm (orderOf a) (orderOf b)) := by
  have h2 : addOrderOf (1 : ZMod 2) = 2 := ZMod.addOrderOf_one 2
  have h0 : (1 : ZMod 2) + 1 = 0 := by decide
  have h1 : addOrderOf ((1 : ZMod 2) + 1) = 1 := by rw [h0, addOrderOf_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨h2, AddCommute.refl _, by rw [h2]; rfl, h0, h1, rfl, by decide, by decide⟩
  · intro G _ a
    exact ⟨(Commute.refl a).inv_right, orderOf_inv a, mul_inv_cancel a, zpowers_inv⟩
  · have ord : ∀ (x : ZMod 12) (n : ℕ), 0 < n → n • x = 0 → (∀ m < n, 0 < m → m • x ≠ 0) →
        addOrderOf x = n := fun x n hn h h' => (addOrderOf_eq_iff hn).2 ⟨h, h'⟩
    have o1 : addOrderOf (1 : ZMod 12) = 12 := ord _ _ (by decide) (by decide) (by decide)
    have o2 : addOrderOf (2 : ZMod 12) = 6 := ord _ _ (by decide) (by decide) (by decide)
    have o3 : addOrderOf (3 : ZMod 12) = 4 := ord _ _ (by decide) (by decide) (by decide)
    have o4 : addOrderOf (4 : ZMod 12) = 3 := ord _ _ (by decide) (by decide) (by decide)
    have o5 : addOrderOf (5 : ZMod 12) = 12 := ord _ _ (by decide) (by decide) (by decide)
    have o10 : addOrderOf (10 : ZMod 12) = 6 := ord _ _ (by decide) (by decide) (by decide)
    have o6 : addOrderOf (6 : ZMod 12) = 2 := ord _ _ (by decide) (by decide) (by decide)
    have o0 : addOrderOf (0 : ZMod 12) = 1 := addOrderOf_zero
    intro p hp
    fin_cases hp
    · show addOrderOf ((2 : ZMod 12) + 4) ≠ Nat.lcm (addOrderOf (2 : ZMod 12)) (addOrderOf (4 : ZMod 12))
      rw [show (2 : ZMod 12) + 4 = 6 by decide, o6, o2, o4]; decide
    · show addOrderOf ((1 : ZMod 12) + 2) ≠ Nat.lcm (addOrderOf (1 : ZMod 12)) (addOrderOf (2 : ZMod 12))
      rw [show (1 : ZMod 12) + 2 = 3 by decide, o3, o1, o2]; decide
    · show addOrderOf ((2 : ZMod 12) + 2) ≠ Nat.lcm (addOrderOf (2 : ZMod 12)) (addOrderOf (2 : ZMod 12))
      rw [show (2 : ZMod 12) + 2 = 4 by decide, o4, o2]; decide
    · show addOrderOf ((2 : ZMod 12) + 10) ≠ Nat.lcm (addOrderOf (2 : ZMod 12)) (addOrderOf (10 : ZMod 12))
      rw [show (2 : ZMod 12) + 10 = 0 by decide, o0, o2, o10]; decide
    · show addOrderOf ((3 : ZMod 12) + 3) ≠ Nat.lcm (addOrderOf (3 : ZMod 12)) (addOrderOf (3 : ZMod 12))
      rw [show (3 : ZMod 12) + 3 = 6 by decide, o6, o3]; decide
    · show addOrderOf ((1 : ZMod 12) + 5) ≠ Nat.lcm (addOrderOf (1 : ZMod 12)) (addOrderOf (5 : ZMod 12))
      rw [show (1 : ZMod 12) + 5 = 6 by decide, o6, o1, o5]; decide
  · intro G _ a b k hab hk
    have h : a ^ k = (b ^ k)⁻¹ := by
      rw [hab.mul_pow] at hk
      exact eq_inv_of_mul_eq_one_left hk
    refine ⟨h, fun hbot => ?_⟩
    have ha : a ^ k = 1 := by
      have : a ^ k ∈ zpowers a ⊓ zpowers b := by
        refine ⟨mem_zpowers_iff.2 ⟨k, zpow_natCast a k⟩, mem_zpowers_iff.2 ⟨-(k : ℤ), ?_⟩⟩
        rw [zpow_neg, zpow_natCast, h]
      rwa [hbot, mem_bot] at this
    exact ⟨ha, inv_eq_one.1 (h.symm.trans ha)⟩
  · intro h
    have := h (Multiplicative (ZMod 2)) (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)
      (Commute.refl _)
    rw [← ofAdd_add, orderOf_ofAdd_eq_addOrderOf, orderOf_ofAdd_eq_addOrderOf, h1, h2] at this
    exact absurd this (by decide)

/-- `grp.foundations.false-coprime-orders-without-commuting.witness` -/
theorem coprime_orders_witness :
    (let a : Perm (Fin 3) := swap 0 1
     let b : Perm (Fin 3) := finRotate 3
     orderOf a = 2 ∧ orderOf b = 3 ∧ a * b = swap 1 2 ∧ orderOf (a * b) = 2 ∧
       orderOf (a * b) ≠ 6 ∧ (∀ g : Perm (Fin 3), orderOf g ≠ 6) ∧
       (a * b) ^ 2 = 1 ∧ a ^ 2 * b ^ 2 = b ^ 2 ∧ b ^ 2 = swap 0 2 * swap 2 1 ∧ b ^ 2 ≠ 1 ∧
       zpowers a ⊓ zpowers b = ⊥ ∧ closure {a, b} = ⊤ ∧ ¬ IsCyclic (Perm (Fin 3))) ∧
    ¬ (∀ (G : Type) [Group G] (a b : G), Nat.Coprime (orderOf a) (orderOf b) →
      orderOf (a * b) = orderOf a * orderOf b) := by
  have ha : orderOf (swap (0 : Fin 3) 1) = 2 := orderOf_eq_prime (by decide) (by decide)
  have hb : orderOf (finRotate 3) = 3 := orderOf_eq_prime (by decide) (by decide)
  have hab : orderOf (swap (0 : Fin 3) 1 * finRotate 3) = 2 :=
    orderOf_eq_prime (by decide) (by decide)
  have h6 : ∀ g : Perm (Fin 3), orderOf g ≠ 6 := by
    intro g h
    have all : ∀ g : Perm (Fin 3), g ^ 2 = 1 ∨ g ^ 3 = 1 := by decide
    have hg := all g
    rcases hg with hg | hg <;>
    · have := Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one hg)
      omega
  refine ⟨?_, ?_⟩
  · intro a b
    refine ⟨ha, hb, by decide, hab, by rw [hab]; decide, h6, by decide, by decide, by decide,
      by decide, ?_, ?_, ?_⟩
    · refine (Subgroup.disjoint_of_coprime_natCard ?_).eq_bot
      rw [Nat.card_zpowers, Nat.card_zpowers, ha, hb]
      decide
    · rw [eq_top_iff]
      intro g _
      have h : a ∈ closure {a, b} := subset_closure (by simp)
      have h' : b ∈ closure {a, b} := subset_closure (by simp)
      have : ∀ g : Perm (Fin 3), g = 1 ∨ g = a ∨ g = b ∨ g = b * b ∨ g = a * b ∨ g = b * a := by
        decide
      rcases this g with rfl | rfl | rfl | rfl | rfl | rfl
      · exact one_mem _
      · exact h
      · exact h'
      · exact mul_mem h' h'
      · exact mul_mem h h'
      · exact mul_mem h' h
    · intro hc
      have hcomm : ∀ x y : Perm (Fin 3), x * y = y * x := fun x y => by
        obtain ⟨g, hg⟩ := hc.exists_generator
        obtain ⟨m, rfl⟩ := mem_zpowers_iff.1 (hg x)
        obtain ⟨n, rfl⟩ := mem_zpowers_iff.1 (hg y)
        rw [← zpow_add, ← zpow_add, add_comm]
      exact absurd (hcomm a b) (by decide)
  · intro h
    have := h (Perm (Fin 3)) (swap 0 1) (finRotate 3) (by rw [ha, hb]; decide)
    rw [hab, ha, hb] at this
    exact absurd this (by decide)

/-- `grp.foundations.false-coprime-residues-below-n-for-every-n.witness` -/
theorem coprime_residues_witness :
    IsEmpty {a : ℕ // 1 ≤ a ∧ a < 1 ∧ Nat.gcd a 1 = 1} ∧
    IsEmpty (Group {a : ℕ // 1 ≤ a ∧ a < 1 ∧ Nat.gcd a 1 = 1}) ∧
    ((∀ x : ZMod 1, x = 0) ∧ (0 : ZMod 1) = 1 ∧ IsUnit (1 : ZMod 1) ∧
      Nat.card (ZMod 1)ˣ = 1 ∧ Nat.totient 1 = 1) ∧
    ((1 : ZMod 1).val = 0 ∧ ∀ n : ℕ, 2 ≤ n → (1 : ZMod n).val = 1) ∧
    (∀ n : ℕ, 1 ≤ n → Nat.card (ZMod n)ˣ = Nat.totient n ∧
      ((Finset.Icc 1 n).filter (fun a => Nat.gcd a n = 1)).card = Nat.totient n) ∧
    ¬ (∀ n : ℕ, 1 ≤ n →
      ∃ i : Group {a : ℕ // 1 ≤ a ∧ a < n ∧ Nat.gcd a n = 1},
        ∀ x y : {a : ℕ // 1 ≤ a ∧ a < n ∧ Nat.gcd a n = 1},
          (i.mul x y).val = x.val * y.val % n) := by
  have he : IsEmpty {a : ℕ // 1 ≤ a ∧ a < 1 ∧ Nat.gcd a 1 = 1} :=
    ⟨fun ⟨a, h1, h2, _⟩ => by omega⟩
  have hg : IsEmpty (Group {a : ℕ // 1 ≤ a ∧ a < 1 ∧ Nat.gcd a 1 = 1}) :=
    ⟨fun i => he.false i.one⟩
  have hu : ∀ n : ℕ, 1 ≤ n → Nat.card (ZMod n)ˣ = Nat.totient n := by
    intro n hn
    have : NeZero n := ⟨by omega⟩
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  refine ⟨he, hg, ⟨fun x => Subsingleton.elim _ _, Subsingleton.elim _ _, isUnit_one,
      by rw [hu 1 le_rfl, Nat.totient_one], Nat.totient_one⟩, ⟨rfl, ?_⟩, ?_, ?_⟩
  · intro n hn
    have : Fact (1 < n) := ⟨by omega⟩
    exact ZMod.val_one n
  · intro n hn
    refine ⟨hu n hn, ?_⟩
    rcases hn.eq_or_lt with rfl | h2
    · decide
    · rw [Nat.totient_eq_card_coprime]
      congr 1
      ext a
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range, Nat.coprime_iff_gcd_eq_one,
        Nat.gcd_comm n a]
      constructor
      · rintro ⟨⟨_, h⟩, hc⟩
        refine ⟨lt_of_le_of_ne h ?_, hc⟩
        rintro rfl
        rw [Nat.gcd_self] at hc; omega
      · rintro ⟨h, hc⟩
        refine ⟨⟨Nat.pos_of_ne_zero ?_, h.le⟩, hc⟩
        rintro rfl
        rw [Nat.gcd_zero_left] at hc; omega
  · intro h
    obtain ⟨i, _⟩ := h 1 le_rfl
    exact hg.false i

/-- The dyadic rationals, as an additive subgroup of `ℚ`. -/
def dyadic : AddSubgroup ℚ where
  carrier := {q | ∃ (m : ℤ) (n : ℕ), q = m / 2 ^ n}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨m, n, rfl⟩ ⟨m', n', rfl⟩
    refine ⟨m * 2 ^ n' + m' * 2 ^ n, n + n', ?_⟩
    rw [pow_add]; push_cast; field_simp
  neg_mem' := by
    rintro _ ⟨m, n, rfl⟩
    exact ⟨-m, n, by push_cast; ring⟩

lemma not_mem_half (N : ℕ) (hN : N ≠ 0) : 1 / (2 * (N : ℚ)) ∉ AddSubgroup.zmultiples (1 / (N : ℚ)) := by
  rintro ⟨k, hk⟩
  have hN' : (N : ℚ) ≠ 0 := by exact_mod_cast hN
  simp only [zsmul_eq_mul] at hk
  field_simp at hk
  have : k * 2 = 1 := by exact_mod_cast hk
  omega

lemma mem_zmultiples_of_den_dvd (q : ℚ) (N : ℕ) (hN : N ≠ 0) (h : q.den ∣ N) :
    q ∈ AddSubgroup.zmultiples (1 / (N : ℚ)) := by
  obtain ⟨c, hc⟩ := h
  refine ⟨q.num * c, ?_⟩
  have hN' : (N : ℚ) ≠ 0 := by exact_mod_cast hN
  have hd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
  have hc' : (N : ℚ) = q.den * c := by exact_mod_cast hc
  have hc0 : (c : ℚ) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hc'; exact hN' hc'
  simp only [zsmul_eq_mul]
  push_cast
  rw [hc']
  field_simp
  rw [mul_comm]; exact (Rat.mul_den_eq_num q).symm

/-- `grp.foundations.false-countable-group-is-finitely-generated.witness` -/
theorem countable_not_fg_witness :
    Countable ℚ ∧ Function.Surjective (fun p : ℤ × ℕ+ => (p.1 : ℚ) / (p.2 : ℕ)) ∧
    ¬ AddGroup.FG ℚ ∧
    (Countable dyadic ∧ ¬ AddGroup.FG dyadic) ∧
    (∀ (G : Type) [Group G] [Countable G], ∃ S : Set G, S.Countable ∧ closure S = ⊤) ∧
    (∀ (G : Type) [Group G], Group.FG G → Countable G) ∧
    ¬ (∀ (G : Type) [Group G], Countable G → Group.FG G) := by
  have hQ : ¬ AddGroup.FG ℚ := by
    intro h
    obtain ⟨S0, hS0, hfin⟩ := AddGroup.fg_iff.1 h
    obtain ⟨S, rfl⟩ := hfin.exists_finset_coe
    have hS := hS0
    set N := ∏ s ∈ S, s.den with hNdef
    have hN : N ≠ 0 := Finset.prod_ne_zero_iff.2 fun s _ => s.den_nz
    have hle : AddSubgroup.closure (S : Set ℚ) ≤ AddSubgroup.zmultiples (1 / (N : ℚ)) := by
      rw [AddSubgroup.closure_le]
      intro q hq
      exact mem_zmultiples_of_den_dvd q N hN (Finset.dvd_prod_of_mem _ hq)
    rw [hS] at hle
    exact not_mem_half N hN (hle (AddSubgroup.mem_top _))
  have hD : ¬ AddGroup.FG dyadic := by
    intro h
    obtain ⟨S0, hS0, hfin⟩ := AddGroup.fg_iff.1 h
    obtain ⟨S, hS⟩ : ∃ S : Finset ℚ, AddSubgroup.closure (S : Set ℚ) = dyadic := by
      refine ⟨(hfin.image dyadic.subtype).toFinset, ?_⟩
      rw [Set.Finite.coe_toFinset, ← AddMonoidHom.map_closure, hS0,
        ← AddMonoidHom.range_eq_map, AddSubgroup.range_subtype]
    have hmem : ∀ s ∈ S, ∃ (m : ℤ) (n : ℕ), s = m / 2 ^ n := by
      intro s hs
      have : s ∈ dyadic := hS ▸ AddSubgroup.subset_closure hs
      exact this
    choose! m n hmn using hmem
    set K := ∑ s ∈ S, n s with hK
    have hle : AddSubgroup.closure (S : Set ℚ) ≤
        AddSubgroup.zmultiples (1 / ((2 ^ K : ℕ) : ℚ)) := by
      rw [AddSubgroup.closure_le]
      intro q hq
      have hle' : n q ≤ K := Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _) hq
      refine ⟨m q * 2 ^ (K - n q), ?_⟩
      have h2 : (2 : ℚ) ^ K = 2 ^ (K - n q) * 2 ^ n q := by
        rw [← pow_add, Nat.sub_add_cancel hle']
      conv_rhs => rw [hmn q hq]
      simp only [zsmul_eq_mul]
      push_cast
      rw [h2]
      field_simp
    have hin : 1 / (2 * ((2 ^ K : ℕ) : ℚ)) ∈ dyadic :=
      ⟨1, K + 1, by push_cast; rw [pow_succ']⟩
    rw [← hS] at hin
    exact not_mem_half _ (pow_ne_zero _ two_ne_zero) (hle hin)
  refine ⟨inferInstance, ?_, hQ, ⟨inferInstance, hD⟩, ?_, ?_, ?_⟩
  · intro q
    refine ⟨(q.num, ⟨q.den, q.den_pos⟩), ?_⟩
    exact Rat.num_div_den q
  · intro G _ _
    exact ⟨Set.univ, Set.countable_univ, closure_univ⟩
  · intro G _ h
    obtain ⟨S, hS, hfin⟩ := Group.fg_iff.1 h
    have : Finite S := hfin.to_subtype
    have : Function.Surjective (FreeGroup.lift (fun s : S => (s : G))) := by
      rw [← MonoidHom.range_eq_top, FreeGroup.range_lift_eq_closure, Subtype.range_coe]
      exact hS
    exact this.countable
  · intro h
    have : Countable (Multiplicative ℚ) := inferInstanceAs (Countable ℚ)
    have := h (Multiplicative ℚ) this
    exact hQ (AddGroup.fg_iff_mul_fg.2 this)

/-- `grp.foundations.false-counting-criterion-infinite.witness` -/
theorem counting_criterion_infinite_witness :
    ((∀ d : ℕ, 1 ≤ d →
        {x : AddCircle (1 : ℚ) | d • x = 0} =
          (fun k : ℕ => (((k : ℚ) / d : ℚ) : AddCircle (1 : ℚ))) '' Set.Iio d ∧
        {x : AddCircle (1 : ℚ) | d • x = 0}.ncard = d) ∧
      (∀ x : AddCircle (1 : ℚ), IsOfFinAddOrder x) ∧ Infinite (AddCircle (1 : ℚ)) ∧
      ¬ IsAddCyclic (AddCircle (1 : ℚ)) ∧
      (∀ d : ℕ, 1 ≤ d → Nat.card {x : AddCircle (1 : ℚ) // addOrderOf x = d} = Nat.totient d) ∧
      (∀ d : ℕ, 1 ≤ d → ∃! H : AddSubgroup (AddCircle (1 : ℚ)), Nat.card H = d) ∧
      (∀ N : ℕ, ∃ d > N, ∃ x : AddCircle (1 : ℚ), addOrderOf x = d) ∧
      (∀ d : ℕ, 1 ≤ d → ∀ x : AddCircle (1 : ℚ), addOrderOf x = d ↔
        ∃ m < d, m.gcd d = 1 ∧ (((m : ℚ) / d * 1 : ℚ) : AddCircle (1 : ℚ)) = x)) ∧
    ((∀ d : ℕ, 1 ≤ d → {x : ℚ | d • x = 0} = {0}) ∧
      (∀ a b : ℤ, a ≠ 0 → b ≠ 0 → ∀ k : ℤ,
        (a : ℚ) / (2 * b) ≠ k • ((a : ℚ) / b)) ∧ ¬ IsAddCyclic ℚ) ∧
    (∀ (G : Type) [Group G], (∀ d : ℕ, 1 ≤ d → {x : G | x ^ d = 1}.encard ≤ d) →
      ∀ H : Subgroup G, Finite H → IsCyclic H) ∧
    ¬ (∀ (G : Type) [Group G], (∀ d : ℕ, 1 ≤ d → {x : G | x ^ d = 1}.encard ≤ d) →
      IsCyclic G) := by
  have : Fact (0 < (1 : ℚ)) := ⟨one_pos⟩
  have key : ∀ d : ℕ, 1 ≤ d →
      {x : AddCircle (1 : ℚ) | d • x = 0} =
        (fun k : ℕ => (((k : ℚ) / d : ℚ) : AddCircle (1 : ℚ))) '' Set.Iio d ∧
      {x : AddCircle (1 : ℚ) | d • x = 0}.ncard = d := by
    intro d hd
    have hd0 : (d : ℚ) ≠ 0 := by
      have : d ≠ 0 := by omega
      exact_mod_cast this
    have hdpos : (0 : ℚ) < d := by exact_mod_cast hd
    have heq : {x : AddCircle (1 : ℚ) | d • x = 0} =
        (fun k : ℕ => (((k : ℚ) / d : ℚ) : AddCircle (1 : ℚ))) '' Set.Iio d := by
      ext x
      constructor
      · intro hx
        have hdvd : addOrderOf x ∣ d := addOrderOf_dvd_of_nsmul_eq_zero hx
        have hpos : 0 < addOrderOf x := Nat.pos_of_dvd_of_pos hdvd hd
        obtain ⟨m, hm, _, hmx⟩ := (AddCircle.addOrderOf_eq_pos_iff hpos).1 rfl
        obtain ⟨c, hc⟩ := hdvd
        have hc0 : 0 < c := Nat.pos_of_ne_zero (by rintro rfl; omega)
        refine ⟨m * c, ?_, ?_⟩
        · show m * c < d
          rw [hc]; exact Nat.mul_lt_mul_of_pos_right hm hc0
        · show ((((m * c : ℕ) : ℚ) / d : ℚ) : AddCircle (1 : ℚ)) = x
          conv_rhs => rw [← hmx]
          congr 1
          have h1 : (addOrderOf x : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
          have h2 : (c : ℚ) ≠ 0 := by exact_mod_cast hc0.ne'
          have hc' : (d : ℚ) = addOrderOf x * c := by exact_mod_cast hc
          rw [mul_one, hc']
          push_cast
          field_simp
      · rintro ⟨k, _, rfl⟩
        show d • (((k : ℚ) / d : ℚ) : AddCircle (1 : ℚ)) = 0
        rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff]
        refine ⟨k, ?_⟩
        rw [nsmul_eq_mul, zsmul_eq_mul]
        push_cast
        field_simp
    refine ⟨heq, ?_⟩
    rw [heq, Set.InjOn.ncard_image, Set.ncard_Iio_nat]
    intro k hk k' hk' h
    have mem : ∀ j : ℕ, j < d → (j : ℚ) / d ∈ Set.Ico (0 : ℚ) (0 + 1) := by
      intro j hj
      refine ⟨by positivity, ?_⟩
      rw [zero_add, div_lt_one hdpos]
      exact_mod_cast hj
    have := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℚ)) (a := 0)
      (mem k hk) (mem k' hk')).1 h
    rw [div_left_inj₀ hd0] at this
    exact_mod_cast this
  have hfin : ∀ x : AddCircle (1 : ℚ), IsOfFinAddOrder x := by
    intro x
    induction x using QuotientAddGroup.induction_on with
    | H q =>
      refine isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨q.den, q.den_pos, ?_⟩
      rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff]
      refine ⟨q.num, ?_⟩
      rw [nsmul_eq_mul, zsmul_eq_mul, mul_one, mul_comm]
      exact (Rat.mul_den_eq_num q).symm
  have hord : ∀ d : ℕ, 1 ≤ d → addOrderOf (((1 : ℚ) / d : ℚ) : AddCircle (1 : ℚ)) = d :=
    fun d hd => AddCircle.addOrderOf_period_div (p := (1 : ℚ)) (by omega)
  have hbig : ∀ N : ℕ, ∃ d > N, ∃ x : AddCircle (1 : ℚ), addOrderOf x = d :=
    fun N => ⟨N + 1, by omega, _, hord (N + 1) (by omega)⟩
  have hinf : Infinite (AddCircle (1 : ℚ)) := by
    rw [← not_finite_iff_infinite]
    intro h
    obtain ⟨d, hd, x, hx⟩ := hbig (Nat.card (AddCircle (1 : ℚ)))
    have := Nat.le_of_dvd Nat.card_pos (addOrderOf_dvd_natCard x)
    omega
  have hnc : ¬ IsAddCyclic (AddCircle (1 : ℚ)) := by
    intro h
    obtain ⟨g, hg⟩ := h.exists_generator
    have h1 : (AddSubgroup.zmultiples g : Set (AddCircle (1 : ℚ))).Finite :=
      finite_zmultiples.2 (hfin g)
    have h2 : (Set.univ : Set (AddCircle (1 : ℚ))).Finite := h1.subset fun x _ => hg x
    exact Set.infinite_univ h2
  have hsub : ∀ d : ℕ, 1 ≤ d → ∃! H : AddSubgroup (AddCircle (1 : ℚ)), Nat.card H = d := by
    intro d hd
    have huniq : ∀ H : AddSubgroup (AddCircle (1 : ℚ)), Nat.card H = d →
        (H : Set (AddCircle (1 : ℚ))) = {x | d • x = 0} := by
      intro H hH
      have hsubset : (H : Set (AddCircle (1 : ℚ))) ⊆ {x | d • x = 0} := by
        intro x hx
        have : d • (⟨x, hx⟩ : H) = 0 := by
          rw [← hH]; exact card_nsmul_eq_zero'
        exact congrArg Subtype.val this
      have hf : {x : AddCircle (1 : ℚ) | d • x = 0}.Finite :=
        AddCircle.finite_torsion (1 : ℚ) (by omega)
      refine Set.eq_of_subset_of_ncard_le hsubset ?_ hf
      rw [(key d hd).2, ← Nat.card_coe_set_eq]
      exact hH.ge
    have hex : Nat.card (AddSubgroup.zmultiples (((1 : ℚ) / d : ℚ) : AddCircle (1 : ℚ))) = d := by
      rw [Nat.card_zmultiples, hord d hd]
    refine ⟨_, hex, fun H hH => ?_⟩
    apply SetLike.coe_injective
    rw [huniq H hH, huniq _ hex]
  have hQ : (∀ a b : ℤ, a ≠ 0 → b ≠ 0 → ∀ k : ℤ, (a : ℚ) / (2 * b) ≠ k • ((a : ℚ) / b)) := by
    intro a b ha hb k h
    have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast ha
    have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
    rw [zsmul_eq_mul] at h
    field_simp at h
    have : (1 : ℤ) = k * 2 := by
      have h' : (1 : ℚ) = k * 2 := by linear_combination h
      exact_mod_cast h'
    omega
  have hQc : ¬ IsAddCyclic ℚ := by
    intro h
    obtain ⟨g, hg⟩ := h.exists_generator
    by_cases h0 : g = 0
    · obtain ⟨k, hk⟩ := hg 1
      simp [h0] at hk
    · obtain ⟨k, hk⟩ := hg (g / 2)
      have := hQ g.num g.den (Rat.num_ne_zero.2 h0) (by exact_mod_cast g.den_nz) k
      apply this
      push_cast
      rw [mul_comm (2 : ℚ), ← div_div, Rat.num_div_den]
      exact hk.symm
  refine ⟨⟨key, hfin, hinf, hnc, fun d _ => AddCircle.card_addOrderOf_eq_totient (p := (1 : ℚ)),
      hsub, hbig, fun d hd x => AddCircle.addOrderOf_eq_pos_iff (p := (1 : ℚ)) (by omega)⟩,
    ⟨?_, hQ, hQc⟩, ?_, ?_⟩
  · intro d hd
    ext x
    have : d ≠ 0 := by omega
    simp [this]
  · intro G _ h H hH
    classical
    have := Fintype.ofFinite H
    apply isCyclic_of_card_pow_eq_one_le
    intro n hn
    have h1 : (((Finset.univ.filter fun a : H => a ^ n = 1).image Subtype.val : Finset G) : Set G)
        ⊆ {x : G | x ^ n = 1} := by
      intro x hx
      simp only [Finset.coe_image, Finset.coe_filter, Finset.mem_univ, true_and,
        Set.mem_image, Set.mem_ofPred_eq] at hx
      obtain ⟨a, ha, rfl⟩ := hx
      show (a : G) ^ n = 1
      rw [← SubmonoidClass.coe_pow, ha, OneMemClass.coe_one]
    have h2 := (Set.encard_le_encard h1).trans (h n hn)
    rw [Set.encard_coe_eq_coe_finsetCard,
      Finset.card_image_of_injective _ Subtype.val_injective] at h2
    exact_mod_cast h2
  · intro h
    have hc := h (Multiplicative (AddCircle (1 : ℚ))) (fun d hd => by
      have e : {x : Multiplicative (AddCircle (1 : ℚ)) | x ^ d = 1} =
          Multiplicative.ofAdd '' {x : AddCircle (1 : ℚ) | d • x = 0} := by
        ext x
        constructor
        · intro hx
          exact ⟨x.toAdd, congrArg Multiplicative.toAdd hx, rfl⟩
        · rintro ⟨y, hy, rfl⟩
          show Multiplicative.ofAdd y ^ d = 1
          rw [← ofAdd_nsmul, hy, ofAdd_zero]
      rw [e, Multiplicative.ofAdd.injective.encard_image,
        ← (AddCircle.finite_torsion (1 : ℚ) (show 0 < d by omega)).cast_ncard_eq, (key d hd).2])
    exact hnc (isCyclic_multiplicative_iff.1 hc)

/-- The upper unitriangular matrix with entries `x`, `y`, `z` over the field of three elements. -/
def mat (x y z : ZMod 3) : Matrix (Fin 3) (Fin 3) (ZMod 3) := !![1, x, z; 0, 1, y; 0, 0, 1]

lemma mat_mul (x y z x' y' z' : ZMod 3) :
    mat x y z * mat x' y' z' = mat (x + x') (y + y') (z + z' + x * y') := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

lemma mat_cube : ∀ x y z : ZMod 3, mat x y z ^ 3 = 1 := by decide

lemma mat_one : mat 0 0 0 = 1 := by decide

/-- The Heisenberg group over the field of three elements. -/
def heis : Subgroup (Matrix (Fin 3) (Fin 3) (ZMod 3))ˣ where
  carrier := {u | ∃ x y z, (u : Matrix (Fin 3) (Fin 3) (ZMod 3)) = mat x y z}
  one_mem' := ⟨0, 0, 0, by rw [mat_one]; rfl⟩
  mul_mem' := by
    rintro a b ⟨x, y, z, ha⟩ ⟨x', y', z', hb⟩
    exact ⟨_, _, _, by rw [Units.val_mul, ha, hb, mat_mul]⟩
  inv_mem' := by
    rintro a ⟨x, y, z, ha⟩
    have h3 : a ^ 3 = 1 := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, ha, mat_cube, Units.val_one]
    have : a⁻¹ = a ^ 2 := inv_eq_of_mul_eq_one_right (by rw [← pow_succ']; exact h3)
    rw [this]
    exact ⟨_, _, _, by rw [Units.val_pow_eq_pow_val, ha, pow_two, mat_mul]⟩

/-- The element of `heis` with entries `x`, `y`, `z`. -/
def el (x y z : ZMod 3) : heis :=
  ⟨⟨mat x y z, mat x y z ^ 2, by rw [← pow_succ']; exact mat_cube x y z,
    by rw [← pow_succ]; exact mat_cube x y z⟩, x, y, z, rfl⟩

lemma el_surj (g : heis) : ∃ x y z, g = el x y z := by
  obtain ⟨x, y, z, h⟩ := g.2
  exact ⟨x, y, z, Subtype.ext (Units.ext h)⟩

lemma el_inj {x y z x' y' z' : ZMod 3} (h : el x y z = el x' y' z') :
    x = x' ∧ y = y' ∧ z = z' := by
  have hm : mat x y z = mat x' y' z' := congrArg Units.val (congrArg Subtype.val h)
  exact ⟨congrFun (congrFun hm 0) 1, congrFun (congrFun hm 1) 2, congrFun (congrFun hm 0) 2⟩

lemma el_mul (x y z x' y' z' : ZMod 3) :
    el x y z * el x' y' z' = el (x + x') (y + y') (z + z' + x * y') :=
  Subtype.ext (Units.ext (mat_mul _ _ _ _ _ _))

lemma el_cube (g : heis) : g ^ 3 = 1 := by
  obtain ⟨x, y, z, rfl⟩ := el_surj g
  apply Subtype.ext
  apply Units.ext
  rw [SubmonoidClass.coe_pow, Units.val_pow_eq_pow_val]
  exact mat_cube x y z

/-- `grp.foundations.false-cube-law-abelian.witness` -/
theorem cube_law_abelian_witness :
    Nat.card heis = 27 ∧
    (∀ x y z : ZMod 3, (mat x y z - 1) ^ 3 = 0 ∧ mat x y z ^ 3 = 1) ∧
    (∀ g : heis, g⁻¹ = g ^ 2) ∧
    (∀ g : heis, g ^ 3 = 1) ∧
    (∀ a b : heis, (a * b) ^ 3 = a ^ 3 * b ^ 3) ∧
    (el 1 0 0 * el 0 1 0 = el 1 1 1 ∧ el 0 1 0 * el 1 0 0 = el 1 1 0 ∧
      ¬ Commute (el 1 0 0) (el 0 1 0)) ∧
    (∀ g : heis, g ≠ 1 → orderOf g = 3) ∧
    (∀ g : heis, g ^ 3 ∈ center heis) ∧
    (∀ a b : heis, (a * b) ^ 2 = b ^ 2 * a ^ 2 ∧ (a * b) ^ 4 = a ^ 4 * b ^ 4) ∧
    ¬ (∀ (G : Type) [Group G], (∀ a b : G, (a * b) ^ 3 = a ^ 3 * b ^ 3) →
      ∀ a b : G, a * b = b * a) := by
  have hcard : Nat.card heis = 27 := by
    have : Function.Bijective (fun p : ZMod 3 × ZMod 3 × ZMod 3 => el p.1 p.2.1 p.2.2) := by
      constructor
      · rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ h
        obtain ⟨h1, h2, h3⟩ := el_inj h
        exact Prod.ext h1 (Prod.ext h2 h3)
      · intro g
        obtain ⟨x, y, z, h⟩ := el_surj g
        exact ⟨(x, y, z), h.symm⟩
    rw [← Nat.card_eq_of_bijective _ this]
    simp
  have hXY : el 1 0 0 * el 0 1 0 = el 1 1 1 := by
    rw [el_mul]; congr 1
  have hYX : el 0 1 0 * el 1 0 0 = el 1 1 0 := by
    rw [el_mul]; congr 1
  have hne : ¬ Commute (el 1 0 0) (el 0 1 0) := by
    intro h
    have h' := h.eq
    rw [hXY, hYX] at h'
    exact absurd (el_inj h').2.2 (by decide)
  have hlaw : ∀ a b : heis, (a * b) ^ 3 = a ^ 3 * b ^ 3 := fun a b => by
    rw [el_cube, el_cube, el_cube, one_mul]
  have hinv : ∀ g : heis, g⁻¹ = g ^ 2 := fun g =>
    inv_eq_of_mul_eq_one_right (by rw [← pow_succ']; exact el_cube g)
  have h4 : ∀ g : heis, g ^ 4 = g := fun g => by rw [pow_succ, el_cube, one_mul]
  refine ⟨hcard, ?_, hinv, el_cube, hlaw, ⟨hXY, hYX, hne⟩, ?_, ?_,
    fun a b => ⟨by rw [← hinv, mul_inv_rev, hinv, hinv], by rw [h4, h4, h4]⟩, ?_⟩
  · have : ∀ x y z : ZMod 3, (mat x y z - 1) ^ 3 = 0 := by decide
    exact fun x y z => ⟨this x y z, mat_cube x y z⟩
  · intro g hg
    exact orderOf_eq_prime (el_cube g) hg
  · intro g
    rw [el_cube]
    exact one_mem _
  · intro h
    exact hne (h heis hlaw _ _)

/-- The map `x ↦ u * x + t` of the residues modulo 5. -/
def aff (u : (ZMod 5)ˣ) (t : ZMod 5) : Perm (ZMod 5) where
  toFun x := u * x + t
  invFun x := (u⁻¹ : (ZMod 5)ˣ) * (x - t)
  left_inv x := by simp
  right_inv x := by simp

lemma aff_apply (u : (ZMod 5)ˣ) (t x : ZMod 5) : aff u t x = u * x + t := rfl

lemma aff_mul (u v : (ZMod 5)ˣ) (t s : ZMod 5) : aff u t * aff v s = aff (u * v) (u * s + t) := by
  ext x
  simp only [Perm.mul_apply, aff_apply, Units.val_mul]
  ring_nf

lemma aff_one : aff 1 0 = 1 := by
  ext x; simp [aff_apply]

/-- The group of the maps `aff u t`. -/
def f20 : Subgroup (Perm (ZMod 5)) where
  carrier := {f | ∃ u t, f = aff u t}
  one_mem' := ⟨1, 0, aff_one.symm⟩
  mul_mem' := by
    rintro _ _ ⟨u, t, rfl⟩ ⟨v, s, rfl⟩
    exact ⟨_, _, aff_mul u v t s⟩
  inv_mem' := by
    rintro _ ⟨u, t, rfl⟩
    refine ⟨u⁻¹, -((u⁻¹ : (ZMod 5)ˣ) * t), inv_eq_of_mul_eq_one_right ?_⟩
    rw [aff_mul, mul_inv_cancel, ← aff_one]
    congr 1
    rw [mul_neg, Units.mul_inv_cancel_left, neg_add_cancel]

lemma card_f20 : Nat.card f20 = 20 := by
  have : Function.Bijective
      (fun p : (ZMod 5)ˣ × ZMod 5 => (⟨aff p.1 p.2, p.1, p.2, rfl⟩ : f20)) := by
    constructor
    · rintro ⟨u, t⟩ ⟨v, s⟩ h
      have h' : aff u t = aff v s := congrArg Subtype.val h
      have h0 := Equiv.congr_fun h' 0
      have h1 := Equiv.congr_fun h' 1
      simp only [aff_apply, mul_zero, zero_add, mul_one] at h0 h1
      subst h0
      rw [Units.ext (add_right_cancel h1)]
    · rintro ⟨f, u, t, rfl⟩
      exact ⟨(u, t), rfl⟩
  rw [← Nat.card_eq_of_bijective _ this, Nat.card_prod, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, ZMod.card,
    Nat.totient_prime Nat.prime_five]

/-- `grp.foundations.false-cube-law-for-one-pair.witness` -/
theorem cube_law_one_pair_witness :
    (∃ three : (ZMod 5)ˣ, (three : ZMod 5) = 3 ∧
      let a : f20 := ⟨aff 1 1, 1, 1, rfl⟩
      let b : f20 := ⟨aff three 0, three, 0, rfl⟩
      Nat.card f20 = 20 ∧ (∀ g : f20, orderOf g ≠ 3) ∧
      (∀ x, (a * b).1 x = 3 * x + 1) ∧ (∀ x, (b * a).1 x = 3 * x + 3) ∧ a * b ≠ b * a ∧
      (∀ x, ((a * b) ^ 3).1 x = 2 * x + 3) ∧ (∀ x, (b ^ 3).1 x = 2 * x) ∧
      (∀ x, (a ^ 3).1 x = x + 3) ∧ (∀ x, (a ^ 3 * b ^ 3).1 x = 2 * x + 3) ∧
      (a * b) ^ 3 = a ^ 3 * b ^ 3 ∧ (b * a) ^ 2 = a ^ 2 * b ^ 2 ∧
      Function.Injective (fun g : f20 => g ^ 3) ∧
      (∀ x, (b ^ 3 * a ^ 3).1 x = 2 * x + 1) ∧ b ^ 3 * a ^ 3 ≠ a ^ 3 * b ^ 3 ∧
      (∀ x, ((b * a) ^ 3).1 x = 2 * x + 4) ∧ (a * b) ^ 3 ≠ (b * a) ^ 3 ∧ (b * a) ^ 3 ≠ b ^ 3 * a ^ 3) ∧
    (∃ a b : alternatingGroup (Fin 4),
      a.1 = swap 1 2 * swap 2 3 ∧ b.1 = swap 0 1 * swap 1 3 ∧
      (a * b).1 = swap 0 2 * swap 2 3 ∧ (b * a).1 = swap 0 1 * swap 1 2 ∧ a * b ≠ b * a ∧
      orderOf a = 3 ∧ orderOf b = 3 ∧ orderOf (a * b) = 3 ∧
      (a * b) ^ 3 = 1 ∧ a ^ 3 * b ^ 3 = 1) ∧
    Nat.card (alternatingGroup (Fin 4)) < 20 ∧
    (∃ X Y : heis, (∀ g : heis, g ^ 3 = 1) ∧ (X * Y) ^ 3 = X ^ 3 * Y ^ 3 ∧ X * Y ≠ Y * X) ∧
    ((∀ a b : Perm (Fin 3), (a * b) ^ 3 = a ^ 3 * b ^ 3 → a * b = b * a) ∧
      (∀ a b : DihedralGroup 4, (a * b) ^ 3 = a ^ 3 * b ^ 3 → a * b = b * a) ∧
      (∀ a b : QuaternionGroup 2, (a * b) ^ 3 = a ^ 3 * b ^ 3 → a * b = b * a) ∧
      (∀ a b : DihedralGroup 5, (a * b) ^ 3 = a ^ 3 * b ^ 3 → a * b = b * a)) ∧
    ¬ (∀ (G : Type) [Group G], (∀ g : G, orderOf g ≠ 3) → ∀ a b : G,
      (a * b) ^ 3 = a ^ 3 * b ^ 3 → a * b = b * a) := by
  let three : (ZMod 5)ˣ := ⟨3, 2, by decide, by decide⟩
  let a : f20 := ⟨aff 1 1, 1, 1, rfl⟩
  let b : f20 := ⟨aff three 0, three, 0, rfl⟩
  have h3 : ∀ g : f20, orderOf g ≠ 3 := by
    intro g h
    have := orderOf_dvd_natCard g
    rw [h, card_f20] at this
    omega
  have hab : (a * b).1 ≠ (b * a).1 := by
    show aff 1 1 * aff three 0 ≠ aff three 0 * aff 1 1
    decide
  have hne : a * b ≠ b * a := fun h => hab (congrArg Subtype.val h)
  have hcube : (a * b) ^ 3 = a ^ 3 * b ^ 3 := by
    apply Subtype.ext
    show (aff 1 1 * aff three 0) ^ 3 = aff 1 1 ^ 3 * aff three 0 ^ 3
    decide
  have hinj : Function.Injective (fun g : f20 => g ^ 3) := by
    have key : ∀ g : f20, (g ^ 3) ^ 7 = g := by
      intro g
      have h20 : g ^ 20 = 1 := by rw [← card_f20]; exact pow_card_eq_one'
      rw [← pow_mul, show 3 * 7 = 20 + 1 from rfl, pow_add, h20, one_mul, pow_one]
    intro x y h
    have := congrArg (fun z => z ^ 7) h
    simpa only [key] using this
  refine ⟨⟨three, rfl, card_f20, h3, ?_, ?_, hne, ?_, ?_, ?_, ?_, hcube, ?_, hinj, ?_, ?_, ?_,
    ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · show ∀ x, (aff 1 1 * aff three 0) x = 3 * x + 1
    decide
  · show ∀ x, (aff three 0 * aff 1 1) x = 3 * x + 3
    decide
  · show ∀ x, ((aff 1 1 * aff three 0) ^ 3) x = 2 * x + 3
    decide
  · show ∀ x, (aff three 0 ^ 3) x = 2 * x
    decide
  · show ∀ x, (aff 1 1 ^ 3) x = x + 3
    decide
  · show ∀ x, (aff 1 1 ^ 3 * aff three 0 ^ 3) x = 2 * x + 3
    decide
  · apply Subtype.ext
    show (aff three 0 * aff 1 1) ^ 2 = aff 1 1 ^ 2 * aff three 0 ^ 2
    decide
  · show ∀ x, (aff three 0 ^ 3 * aff 1 1 ^ 3) x = 2 * x + 1
    decide
  · intro h
    have h' : aff three 0 ^ 3 * aff 1 1 ^ 3 = aff 1 1 ^ 3 * aff three 0 ^ 3 :=
      congrArg Subtype.val h
    exact absurd h' (by decide)
  · show ∀ x, ((aff three 0 * aff 1 1) ^ 3) x = 2 * x + 4
    decide
  · intro h
    have h' : (aff 1 1 * aff three 0) ^ 3 = (aff three 0 * aff 1 1) ^ 3 :=
      congrArg Subtype.val h
    exact absurd h' (by decide)
  · intro h
    have h' : (aff three 0 * aff 1 1) ^ 3 = aff three 0 ^ 3 * aff 1 1 ^ 3 :=
      congrArg Subtype.val h
    exact absurd h' (by decide)
  · have ha : swap (1 : Fin 4) 2 * swap 2 3 ∈ alternatingGroup (Fin 4) := by
      rw [Perm.mem_alternatingGroup]; decide
    have hb : swap (0 : Fin 4) 1 * swap 1 3 ∈ alternatingGroup (Fin 4) := by
      rw [Perm.mem_alternatingGroup]; decide
    let c : alternatingGroup (Fin 4) := ⟨_, ha⟩
    let d : alternatingGroup (Fin 4) := ⟨_, hb⟩
    have ord : ∀ g : alternatingGroup (Fin 4), g.1 ^ 3 = 1 → g.1 ≠ 1 → orderOf g = 3 := by
      intro g h1 h2
      exact orderOf_eq_prime (Subtype.ext h1) fun h => h2 (congrArg Subtype.val h)
    have hc3 : c ^ 3 = 1 := Subtype.ext (show (swap (1 : Fin 4) 2 * swap 2 3) ^ 3 = 1 by decide)
    have hd3 : d ^ 3 = 1 := Subtype.ext (show (swap (0 : Fin 4) 1 * swap 1 3) ^ 3 = 1 by decide)
    have hcd3 : (c * d) ^ 3 = 1 := Subtype.ext
      (show ((swap (1 : Fin 4) 2 * swap 2 3) * (swap 0 1 * swap 1 3)) ^ 3 = 1 by decide)
    refine ⟨c, d, rfl, rfl, ?_, ?_, ?_, ord c ?_ ?_, ord d ?_ ?_, ord (c * d) ?_ ?_, hcd3,
      by rw [hc3, hd3, one_mul]⟩
    · show (swap (1 : Fin 4) 2 * swap 2 3) * (swap 0 1 * swap 1 3) = swap 0 2 * swap 2 3
      decide
    · show (swap (0 : Fin 4) 1 * swap 1 3) * (swap 1 2 * swap 2 3) = swap 0 1 * swap 1 2
      decide
    · intro h
      have h' : (swap (1 : Fin 4) 2 * swap 2 3) * (swap 0 1 * swap 1 3) =
          (swap 0 1 * swap 1 3) * (swap 1 2 * swap 2 3) := congrArg Subtype.val h
      exact absurd h' (by decide)
    · show (swap (1 : Fin 4) 2 * swap 2 3) ^ 3 = 1
      decide
    · show swap (1 : Fin 4) 2 * swap 2 3 ≠ 1
      decide
    · show (swap (0 : Fin 4) 1 * swap 1 3) ^ 3 = 1
      decide
    · show swap (0 : Fin 4) 1 * swap 1 3 ≠ 1
      decide
    · show ((swap (1 : Fin 4) 2 * swap 2 3) * (swap 0 1 * swap 1 3)) ^ 3 = 1
      decide
    · show (swap (1 : Fin 4) 2 * swap 2 3) * (swap 0 1 * swap 1 3) ≠ 1
      decide
  · have h := two_mul_nat_card_alternatingGroup (α := Fin 4)
    rw [Nat.card_perm, Nat.card_fin] at h
    have : Nat.factorial 4 = 24 := rfl
    omega
  · refine ⟨el 1 0 0, el 0 1 0, el_cube, by rw [el_cube, el_cube, el_cube, one_mul], ?_⟩
    intro h
    rw [el_mul, el_mul] at h
    exact absurd (el_inj h).2.2 (by decide)
  · exact ⟨by decide, by decide, by decide, by decide⟩
  · intro h
    exact hne (h f20 h3 a b hcube)

/-- `grp.foundations.false-cyclic-unique-generator.witness` -/
theorem cyclic_unique_generator_witness :
    (AddSubgroup.zmultiples (1 : ZMod 3) = ⊤ ∧ AddSubgroup.zmultiples (2 : ZMod 3) = ⊤ ∧
      (1 : ZMod 3) ≠ 2 ∧ (1 : ℕ) • (2 : ZMod 3) = 2 ∧ (2 : ℕ) • (2 : ZMod 3) = 1 ∧
      (3 : ℕ) • (2 : ZMod 3) = 0) ∧
    (∀ (G : Type) [Group G] (g : G),
      zpowers g⁻¹ = zpowers g ∧ (g⁻¹ = g ↔ g ^ 2 = 1)) ∧
    (∀ (G : Type) [Group G] [IsCyclic G],
      (∃! g : G, zpowers g = ⊤) ↔ Nat.card G = 1 ∨ Nat.card G = 2) ∧
    (∀ n : ℤ, AddSubgroup.zmultiples n = ⊤ ↔ n = 1 ∨ n = -1) ∧
    (∀ g : ZMod 12, AddSubgroup.zmultiples g = ⊤ ↔ g = 1 ∨ g = 5 ∨ g = 7 ∨ g = 11) ∧
    ¬ (∀ (G : Type) [Group G] [IsCyclic G] (g h : G), zpowers g = ⊤ → zpowers h = ⊤ → g = h) := by
  have gen : ∀ (n : ℕ) [NeZero n] (g : ZMod n),
      AddSubgroup.zmultiples g = ⊤ ↔ ∃ k : ZMod n, k * g = 1 := by
    intro n _ g
    constructor
    · intro h
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (h ▸ AddSubgroup.mem_top (1 : ZMod n))
      exact ⟨k, by rw [← zsmul_eq_mul]; exact hk⟩
    · rintro ⟨k, hk⟩
      rw [eq_top_iff]
      intro x _
      refine AddSubgroup.mem_zmultiples_iff.2 ⟨((x * k).val : ℤ), ?_⟩
      rw [zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_zmod_val, mul_assoc, hk, mul_one]
  have g1 : AddSubgroup.zmultiples (1 : ZMod 3) = ⊤ := (gen 3 1).2 ⟨1, by decide⟩
  have g2 : AddSubgroup.zmultiples (2 : ZMod 3) = ⊤ := (gen 3 2).2 ⟨2, by decide⟩
  refine ⟨⟨g1, g2, by decide, by decide, by decide, by decide⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro G _ g
    refine ⟨zpowers_inv, ?_⟩
    rw [inv_eq_iff_mul_eq_one, pow_two]
  · intro G _ _
    constructor
    · rintro ⟨g, hg, huniq⟩
      have hinv : g⁻¹ = g := huniq _ (show zpowers g⁻¹ = ⊤ by rw [zpowers_inv]; exact hg)
      have h2 : g ^ 2 = 1 := by rw [pow_two]; exact inv_eq_iff_mul_eq_one.1 hinv
      have hcard : orderOf g = Nat.card G :=
        orderOf_eq_card_of_forall_mem_zpowers fun x => hg ▸ mem_top x
      have hd := orderOf_dvd_of_pow_eq_one h2
      rw [hcard] at hd
      exact (Nat.dvd_prime Nat.prime_two).1 hd
    · rintro (h | h)
      · obtain ⟨hs, _⟩ := Nat.card_eq_one_iff_unique.1 h
        exact ⟨1, Subsingleton.elim _ _, fun y _ => Subsingleton.elim _ _⟩
      · obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
        have hg' : zpowers g = ⊤ := by
          rw [eq_top_iff]; exact fun x _ => hg x
        refine ⟨g, hg', fun y hy => ?_⟩
        have ne1 : ∀ z : G, zpowers z = ⊤ → z ≠ 1 := by
          rintro z hz rfl
          have : orderOf (1 : G) = Nat.card G :=
            orderOf_eq_card_of_forall_mem_zpowers fun x => hz ▸ mem_top x
          rw [orderOf_one, h] at this
          omega
        obtain ⟨u, v, _, huv⟩ := Nat.card_eq_two_iff.1 h
        have hmem : ∀ z : G, z = u ∨ z = v := fun z => by
          have : z ∈ ({u, v} : Set G) := huv ▸ Set.mem_univ z
          simpa using this
        have hy1 := ne1 y hy
        have hg1 := ne1 g hg'
        rcases hmem 1 with h1 | h1 <;> rcases hmem y with h2 | h2 <;> rcases hmem g with h3 | h3 <;>
          first
            | exact h2.trans h3.symm
            | exact absurd (h2.trans h1.symm) hy1
            | exact absurd (h3.trans h1.symm) hg1
  · intro n
    constructor
    · intro h
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (h ▸ AddSubgroup.mem_top (1 : ℤ))
      rw [smul_eq_mul] at hk
      exact Int.isUnit_iff.1 (IsUnit.of_mul_eq_one_right k hk)
    · intro h
      rw [eq_top_iff]
      intro x _
      rcases h with rfl | rfl
      · exact AddSubgroup.mem_zmultiples_iff.2 ⟨x, by simp⟩
      · exact AddSubgroup.mem_zmultiples_iff.2 ⟨-x, by simp⟩
  · intro g
    rw [gen 12 g]
    revert g
    decide
  · intro h
    have hc : IsCyclic (Multiplicative (ZMod 3)) := inferInstance
    have key : ∀ x : ZMod 3, AddSubgroup.zmultiples x = ⊤ →
        zpowers (Multiplicative.ofAdd x) = ⊤ := by
      intro x hx
      rw [eq_top_iff]
      intro y _
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (hx ▸ AddSubgroup.mem_top y.toAdd)
      exact mem_zpowers_iff.2 ⟨k, by rw [← ofAdd_zsmul, hk, ofAdd_toAdd]⟩
    have := h (Multiplicative (ZMod 3)) _ _ (key 1 g1) (key 2 g2)
    exact absurd (Multiplicative.ofAdd.injective this) (by decide)

end Arche.Lessons.Sol.L1.B02

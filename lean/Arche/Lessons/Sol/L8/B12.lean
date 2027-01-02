import Mathlib

/-!
Certificates for the worked solutions of the exercises
`x.grp.zoo.cyclic-groups-and-integers.04` to `.11`.
The group written `ℤ/n` in the atoms is `ZMod n`; for `n ≥ 1` its representative `x.val` is the
integer in `{0, …, n - 1}`.
-/

namespace Arche.Lessons.Sol.L8.B12

universe u v

/-! ### Exercise 04 -/

/-- `x.grp.zoo.cyclic-groups-and-integers.04.solution` -/
theorem zmod_four_times_six_not_cyclic :
    ¬ IsAddCyclic (ZMod 4 × ZMod 6) ∧
    Nat.card (ZMod 4 × ZMod 6) = 24 ∧
    (∀ x : ZMod 4 × ZMod 6, 12 • x = 0) ∧
    (∀ x : ZMod 4 × ZMod 6, addOrderOf x ∣ 12) ∧
    addOrderOf ((1, 1) : ZMod 4 × ZMod 6) = 12 ∧
    addOrderOf (1 : ZMod 24) = 24 ∧
    (∀ (A : Type u) (B : Type v) [AddGroup A] [AddGroup B] (_ : A ≃+ B) (k : ℕ),
      (∃ a : A, addOrderOf a = k) ↔ ∃ b : B, addOrderOf b = k) ∧
    (∀ (A : Type u) [AddCommGroup A] [Finite A],
      (∃ a : A, addOrderOf a = AddMonoid.exponent A) ∧
      ∀ a : A, addOrderOf a ≤ AddMonoid.exponent A) ∧
    (∃ (G : Type) (_ : Group G) (_ : Finite G),
      ¬ ∃ g : G, orderOf g = Monoid.exponent G) := by
  have h12 : ∀ x : ZMod 4 × ZMod 6, 12 • x = 0 := by decide
  have hdvd : ∀ x : ZMod 4 × ZMod 6, addOrderOf x ∣ 12 := fun x =>
    addOrderOf_dvd_of_nsmul_eq_zero (h12 x)
  have hcard : Nat.card (ZMod 4 × ZMod 6) = 24 := by
    simp [Nat.card_eq_fintype_card]
  have h11 : addOrderOf ((1, 1) : ZMod 4 × ZMod 6) = 12 := by
    rw [Prod.addOrderOf]
    show Nat.lcm (addOrderOf (1 : ZMod 4)) (addOrderOf (1 : ZMod 6)) = 12
    rw [ZMod.addOrderOf_one, ZMod.addOrderOf_one]
    decide
  refine ⟨?_, hcard, h12, hdvd, h11, ZMod.addOrderOf_one 24, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨g, hg⟩ := h.exists_generator
    have ho : addOrderOf g = 24 := by
      rw [addOrderOf_eq_card_of_forall_mem_zmultiples hg, hcard]
    have := hdvd g
    rw [ho] at this
    omega
  · intro A B _ _ e k
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨e a, by rw [AddEquiv.addOrderOf_eq]; exact ha⟩
    · rintro ⟨b, hb⟩
      exact ⟨e.symm b, by rw [AddEquiv.addOrderOf_eq]; exact hb⟩
  · intro A _ _
    have hex : AddMonoid.ExponentExists A := AddMonoid.ExponentExists.of_finite
    refine ⟨?_, fun a => ?_⟩
    · obtain ⟨a, ha⟩ := AddMonoid.exists_addOrderOf_eq_exponent hex
      exact ⟨a, ha⟩
    · exact Nat.le_of_dvd (Nat.pos_of_ne_zero (AddMonoid.exponent_ne_zero_of_finite))
        (AddMonoid.addOrder_dvd_exponent a)
  · refine ⟨Equiv.Perm (Fin 3), inferInstance, inferInstance, ?_⟩
    have h6 : ∀ g : Equiv.Perm (Fin 3), g ^ 2 = 1 ∨ g ^ 3 = 1 := by decide
    have h2 : ∃ g : Equiv.Perm (Fin 3), orderOf g = 2 :=
      ⟨Equiv.swap 0 1, orderOf_eq_prime (by decide) (by decide)⟩
    have h3 : ∃ g : Equiv.Perm (Fin 3), orderOf g = 3 :=
      ⟨finRotate 3, orderOf_eq_prime (by decide) (by decide)⟩
    rintro ⟨g, hg⟩
    obtain ⟨a, ha⟩ := h2
    obtain ⟨b, hb⟩ := h3
    have d2 : 2 ∣ orderOf g := by
      have := Monoid.order_dvd_exponent a
      rwa [ha, ← hg] at this
    have d3 : 3 ∣ orderOf g := by
      have := Monoid.order_dvd_exponent b
      rwa [hb, ← hg] at this
    rcases h6 g with h | h
    · have := orderOf_dvd_of_pow_eq_one h
      have := Nat.dvd_trans d3 this
      omega
    · have := orderOf_dvd_of_pow_eq_one h
      have := Nat.dvd_trans d2 this
      omega

/-! ### Exercise 05 -/

theorem cyclic_orderTwo_unique {G : Type u} [Group G] [IsCyclic G] {x y : G}
    (hx : orderOf x = 2) (hy : orderOf y = 2) : x = y := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  have hfin : IsOfFinOrder g := by
    obtain ⟨a, ha⟩ := Subgroup.mem_zpowers_iff.mp (hg x)
    have hx2 : x ^ 2 = 1 := by rw [← hx]; exact pow_orderOf_eq_one x
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [zpow_zero] at ha
      rw [← ha, orderOf_one] at hx
      omega
    refine isOfFinOrder_iff_zpow_eq_one.mpr ⟨a * 2, by omega, ?_⟩
    rw [zpow_mul, ha]
    exact_mod_cast hx2
  have : Finite G := by
    have hf : (Subgroup.zpowers g : Set G).Finite := hfin.finite_zpowers
    have hu : (Subgroup.zpowers g : Set G) = Set.univ := Set.eq_univ_of_forall hg
    rw [hu] at hf
    exact Set.finite_univ_iff.mp hf
  have := Fintype.ofFinite G
  have h2 : 2 ∣ Fintype.card G := by rw [← hx]; exact orderOf_dvd_card
  have hc := IsCyclic.card_orderOf_eq_totient (α := G) h2
  rw [Nat.totient_two] at hc
  exact Finset.card_le_one.mp hc.le x (by simp [hx]) y (by simp [hy])

theorem cyclic_addAut_of_unit (n : ℕ) [NeZero n] (a : ZMod n) (ha : IsUnit a)
    (h : orderOf a = Nat.totient n) : IsAddCyclic (AddAut (ZMod n)) := by
  have hu : orderOf ha.unit = Nat.card (ZMod n)ˣ := by
    rw [← orderOf_units, IsUnit.unit_spec, h, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  have : IsCyclic (ZMod n)ˣ := isCyclic_of_orderOf_eq_card _ hu
  exact isAddCyclic_of_surjective (ZMod.AddAutEquivUnits n).symm
    (ZMod.AddAutEquivUnits n).symm.surjective

/-- `x.grp.zoo.cyclic-groups-and-integers.05.solution` -/
theorem smallest_odd_noncyclic_aut :
    (Odd 15 ∧ ¬ IsAddCyclic (AddAut (ZMod 15))) ∧
    (∀ n : ℕ, Odd n → n < 15 → IsAddCyclic (AddAut (ZMod n))) ∧
    (∀ n : ℕ, Nonempty (AddAut (ZMod n) ≃+ Additive (ZMod n)ˣ)) ∧
    (∀ (G : Type u) [Group G] [IsCyclic G] (x y : G), orderOf x = 2 → orderOf y = 2 → x = y) ∧
    Nat.totient 2 = 1 ∧
    (Finset.univ.image (fun u : (ZMod 15)ˣ => (u : ZMod 15)) = {1, 2, 4, 7, 8, 11, 13, 14}) ∧
    ((4 : ZMod 15) ^ 2 = 1 ∧ (11 : ZMod 15) ^ 2 = 1 ∧ (14 : ZMod 15) ^ 2 = 1) ∧
    (orderOf (4 : ZMod 15) = 2 ∧ orderOf (11 : ZMod 15) = 2 ∧ orderOf (14 : ZMod 15) = 2) ∧
    (Nat.totient 3 = 2 ∧ Nat.totient 5 = 4 ∧ Nat.totient 7 = 6 ∧ Nat.totient 9 = 6 ∧
      Nat.totient 11 = 10 ∧ Nat.totient 13 = 12) ∧
    (orderOf (2 : ZMod 3) = 2 ∧ orderOf (2 : ZMod 5) = 4 ∧ orderOf (3 : ZMod 7) = 6 ∧
      orderOf (2 : ZMod 9) = 6 ∧ orderOf (2 : ZMod 11) = 10 ∧ orderOf (2 : ZMod 13) = 12) ∧
    ((List.range 12).map (fun k => (2 : ZMod 13) ^ (k + 1)) =
      [2, 4, 8, 3, 6, 12, 11, 9, 5, 10, 7, 1]) := by
  have o4 : orderOf (4 : ZMod 15) = 2 := orderOf_eq_prime (by decide) (by decide)
  have o11 : orderOf (11 : ZMod 15) = 2 := orderOf_eq_prime (by decide) (by decide)
  have o14 : orderOf (14 : ZMod 15) = 2 := orderOf_eq_prime (by decide) (by decide)
  have key : ∀ (n : ℕ) (a : ZMod n) (k : ℕ), 0 < k → a ^ k = 1 →
      (∀ m < k, 0 < m → a ^ m ≠ 1) → orderOf a = k := fun n a k h0 h1 h2 =>
    (orderOf_eq_iff h0).mpr ⟨h1, h2⟩
  have p3 : orderOf (2 : ZMod 3) = 2 := key 3 2 2 (by decide) (by decide) (by decide)
  have p5 : orderOf (2 : ZMod 5) = 4 := key 5 2 4 (by decide) (by decide) (by decide)
  have p7 : orderOf (3 : ZMod 7) = 6 := key 7 3 6 (by decide) (by decide) (by decide)
  have p9 : orderOf (2 : ZMod 9) = 6 := key 9 2 6 (by decide) (by decide) (by decide)
  have p11 : orderOf (2 : ZMod 11) = 10 := key 11 2 10 (by decide) (by decide) (by decide)
  have p13 : orderOf (2 : ZMod 13) = 12 := key 13 2 12 (by decide) (by decide) (by decide)
  have t : Nat.totient 3 = 2 ∧ Nat.totient 5 = 4 ∧ Nat.totient 7 = 6 ∧ Nat.totient 9 = 6 ∧
      Nat.totient 11 = 10 ∧ Nat.totient 13 = 12 := by decide
  have unitOf : ∀ (n k : ℕ) (a : ZMod n), 0 < k → orderOf a = k → IsUnit a := by
    intro n k a hk h
    exact IsUnit.of_pow_eq_one (h ▸ pow_orderOf_eq_one a) (by omega)
  refine ⟨⟨by decide, ?_⟩, ?_, fun n => ⟨ZMod.AddAutEquivUnits n⟩,
    fun G _ _ x y hx hy => cyclic_orderTwo_unique hx hy, Nat.totient_two, by decide,
    by decide, ⟨o4, o11, o14⟩, t, ⟨p3, p5, p7, p9, p11, p13⟩, by decide⟩
  · intro h
    have : IsCyclic (ZMod 15)ˣ := isAddCyclic_additive_iff.mp
      (isAddCyclic_of_surjective (ZMod.AddAutEquivUnits 15) (ZMod.AddAutEquivUnits 15).surjective)
    have u4 := unitOf 15 2 4 (by omega) o4
    have u11 := unitOf 15 2 11 (by omega) o11
    have h4 : orderOf u4.unit = 2 := by rw [← orderOf_units, IsUnit.unit_spec, o4]
    have h11 : orderOf u11.unit = 2 := by rw [← orderOf_units, IsUnit.unit_spec, o11]
    have := congrArg Units.val (cyclic_orderTwo_unique h4 h11)
    rw [IsUnit.unit_spec, IsUnit.unit_spec] at this
    exact absurd this (by decide)
  · intro n hodd hlt
    obtain ⟨t3, t5, t7, t9, t11, t13⟩ := t
    have cyc : ∀ (n k : ℕ) [NeZero n] (a : ZMod n), 0 < k → orderOf a = k → Nat.totient n = k →
        IsAddCyclic (AddAut (ZMod n)) := fun n k _ a hk ha htot =>
      cyclic_addAut_of_unit n a (unitOf n k a hk ha) (ha.trans htot.symm)
    obtain ⟨j, rfl⟩ := hodd
    have hj : j < 7 := by omega
    interval_cases j
    · exact cyclic_addAut_of_unit 1 1 isUnit_one (by rw [orderOf_one, Nat.totient_one])
    · exact cyc 3 2 2 (by omega) p3 t3
    · exact cyc 5 4 2 (by omega) p5 t5
    · exact cyc 7 6 3 (by omega) p7 t7
    · exact cyc 9 6 2 (by omega) p9 t9
    · exact cyc 11 10 2 (by omega) p11 t11
    · exact cyc 13 12 2 (by omega) p13 t13

/-! ### Exercise 06 -/

/-- The order constraints that the answer states between the seven lines used. -/
def Respects (l : List Char) : Prop :=
  ∀ p ∈ [('b', 'e'), ('e', 'f'), ('e', 'h'), ('f', 'a'), ('h', 'a'), ('a', 'c'), ('c', 'g'),
      ('h', 'g')], l.idxOf p.1 < l.idxOf p.2

instance (l : List Char) : Decidable (Respects l) := by unfold Respects; infer_instance

set_option maxRecDepth 100000 in
/-- `x.grp.zoo.cyclic-groups-and-integers.06.solution` -/
theorem subgroups_of_int_lines :
    (∀ H : AddSubgroup ℤ, ∃ n : ℤ, 0 ≤ n ∧ H = AddSubgroup.zmultiples n) ∧
    (∀ H : AddSubgroup ℤ, H ≠ ⊥ →
      ∃ n : ℤ, n ∈ H ∧ 0 < n ∧ (∀ m ∈ H, 0 < m → n ≤ m) ∧
        AddSubgroup.zmultiples n ≤ H ∧
        ∀ h ∈ H, ∃ q s : ℤ, h = q * n + s ∧ 0 ≤ s ∧ s < n ∧ s = h - q * n ∧ s ∈ H ∧ s = 0) ∧
    (∀ H : AddSubgroup ℤ, ∀ h ∈ H, 2 * h ∈ H) ∧
    (∀ H : AddSubgroup ℤ, (∃ n ∈ H, ∀ m ∈ H, m ≤ n) ↔ H = ⊥) ∧
    (Infinite ℤ ∧ Finite (⊥ : AddSubgroup ℤ)) ∧
    (∀ l : List Char, l.Perm ['a', 'b', 'c', 'e', 'f', 'g', 'h'] → (Respects l ↔ l = ['b', 'e', 'h', 'f', 'a', 'c', 'g'] ∨
        l = ['b', 'e', 'f', 'h', 'a', 'c', 'g'])) := by
  have main : ∀ H : AddSubgroup ℤ, H ≠ ⊥ →
      ∃ n : ℤ, n ∈ H ∧ 0 < n ∧ (∀ m ∈ H, 0 < m → n ≤ m) ∧
        AddSubgroup.zmultiples n ≤ H ∧
        ∀ h ∈ H, ∃ q s : ℤ, h = q * n + s ∧ 0 ≤ s ∧ s < n ∧ s = h - q * n ∧ s ∈ H ∧ s = 0 := by
    intro H hH
    classical
    obtain ⟨⟨h, hh⟩, hne⟩ := AddSubgroup.ne_bot_iff_exists_ne_zero.mp hH
    have h0 : h ≠ 0 := fun e => hne (Subtype.ext e)
    have hex : ∃ k : ℕ, 0 < k ∧ (k : ℤ) ∈ H := by
      refine ⟨h.natAbs, by omega, ?_⟩
      rcases Int.natAbs_eq h with e | e
      · rw [← e]; exact hh
      · have : (h.natAbs : ℤ) = -h := by omega
        rw [this]; exact H.neg_mem hh
    have hn := Nat.find_spec hex
    have hmin : ∀ m ∈ H, 0 < m → (Nat.find hex : ℤ) ≤ m := by
      intro m hm hm0
      have : Nat.find hex ≤ m.toNat := Nat.find_min' hex
        ⟨by omega, by rwa [Int.toNat_of_nonneg hm0.le]⟩
      omega
    have hle : AddSubgroup.zmultiples (Nat.find hex : ℤ) ≤ H := by
      rw [AddSubgroup.zmultiples_le]; exact hn.2
    have hpos : (0 : ℤ) < Nat.find hex := by exact_mod_cast hn.1
    refine ⟨Nat.find hex, hn.2, hpos, hmin, hle, fun a ha => ?_⟩
    set n : ℤ := (Nat.find hex : ℤ)
    have e : a = a / n * n + a % n := by
      have := Int.ediv_mul_add_emod a n; omega
    have s0 : 0 ≤ a % n := Int.emod_nonneg a (by omega)
    have s1 : a % n < n := Int.emod_lt_of_pos a hpos
    have e2 : a % n = a - a / n * n := by omega
    have qn : a / n * n ∈ H := hle (AddSubgroup.mem_zmultiples_iff.mpr ⟨a / n, by simp⟩)
    have sH : a % n ∈ H := by rw [e2]; exact H.sub_mem ha qn
    refine ⟨a / n, a % n, e, s0, s1, e2, sH, ?_⟩
    by_contra hne
    have := hmin _ sH (lt_of_le_of_ne s0 (Ne.symm hne))
    omega
  refine ⟨fun H => ?_, main, fun H h hh => ?_, fun H => ?_, ⟨inferInstance, ?_⟩, ?_⟩
  · by_cases hH : H = ⊥
    · exact ⟨0, le_refl 0, by rw [hH, AddSubgroup.zmultiples_zero_eq_bot]⟩
    obtain ⟨n, _, hpos, _, hle, hall⟩ := main H hH
    refine ⟨n, hpos.le, le_antisymm (fun a ha => ?_) hle⟩
    obtain ⟨q, s, e, _, _, _, _, s0⟩ := hall a ha
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨q, by rw [e, s0]; simp⟩
  · rw [two_mul]; exact H.add_mem hh hh
  · constructor
    · rintro ⟨n, hn, hmax⟩
      rw [AddSubgroup.eq_bot_iff_forall]
      intro x hx
      have a := hmax _ (H.add_mem hn hn)
      have b := hmax x hx
      have c := hmax _ (H.neg_mem hx)
      have d := hmax 0 H.zero_mem
      have f := hmax _ (H.sub_mem hn (H.add_mem hx hx))
      have g := hmax _ (H.add_mem hn (H.add_mem hx hx))
      omega
    · rintro rfl
      exact ⟨0, AddSubgroup.zero_mem _, fun m hm => le_of_eq (AddSubgroup.mem_bot.mp hm)⟩
  · infer_instance
  · have all : ∀ l ∈ ['a', 'b', 'c', 'e', 'f', 'g', 'h'].permutations',
        (Respects l ↔ l = ['b', 'e', 'h', 'f', 'a', 'c', 'g'] ∨
          l = ['b', 'e', 'f', 'h', 'a', 'c', 'g']) := by decide +kernel
    exact fun l hl => all l (List.mem_permutations'.mpr hl)

/-! ### Exercise 07 -/

/-- The rule `ψ(x) = r_m(x)` on the representatives `0, …, n - 1`. -/
def psi (n m : ℕ) (x : ZMod n) : ZMod m := (x.val : ZMod m)

/-- `x.grp.zoo.cyclic-groups-and-integers.07.solution` -/
theorem reduction_rule_flaw :
    ((2 : ZMod 3) + 2 = 1 ∧ psi 3 2 (2 + 2) = 1 ∧ psi 3 2 2 + psi 3 2 2 = 0 ∧
      (¬ ∀ x y : ZMod 3, psi 3 2 (x + y) = psi 3 2 x + psi 3 2 y)) ∧
    (∀ n m : ℕ, 1 ≤ n → 1 ≤ m →
      ((∀ a b : ℤ, (n : ℤ) ∣ a - b → a % (m : ℤ) = b % (m : ℤ)) ↔ m ∣ n)) ∧
    (∀ m a b : ℤ, ¬ m ∣ a - b → a % m ≠ b % m) ∧
    (∀ m x y : ℤ, (x + y) % m = (x % m + y % m) % m) ∧
    (∀ n m : ℕ, 1 ≤ n → 1 ≤ m → m ∣ n →
      ∀ x y : ZMod n, psi n m (x + y) = psi n m x + psi n m y) ∧
    (∀ n m : ℕ, 2 ≤ n → 2 ≤ m →
      psi n m 1 = 1 ∧ (n : ℕ) • (1 : ZMod n) = 0 ∧
      ∀ f : ZMod n →+ ZMod m, f 1 = 1 → m ∣ n) ∧
    (∀ n m : ℕ, 2 ≤ n → 1 ≤ m →
      ((∀ x y : ZMod n, psi n m (x + y) = psi n m x + psi n m y) ↔ m ∣ n)) ∧
    (∀ m : ℕ, 1 ≤ m → (∀ x : ZMod 1, x = 0) ∧
      ∀ x y : ZMod 1, psi 1 m (x + y) = psi 1 m x + psi 1 m y) := by
  have valid : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → m ∣ n →
      ∀ x y : ZMod n, psi n m (x + y) = psi n m x + psi n m y := by
    intro n m hn _ hmn x y
    have : NeZero n := ⟨by omega⟩
    unfold psi
    rw [ZMod.val_add, ← Nat.cast_add, ZMod.natCast_eq_natCast_iff', 
      Nat.mod_mod_of_dvd _ hmn]
  have hom : ∀ n m : ℕ, ∀ f : ZMod n →+ ZMod m, f 1 = 1 → m ∣ n := by
    intro n m f hf
    have h : f ((n : ℕ) • (1 : ZMod n)) = 0 := by
      rw [nsmul_one, ZMod.natCast_self, map_zero]
    rw [map_nsmul, hf, nsmul_one, ZMod.natCast_eq_zero_iff] at h
    exact h
  have one : ∀ n m : ℕ, 2 ≤ n → psi n m 1 = 1 := by
    intro n m hn
    have : Fact (1 < n) := ⟨by omega⟩
    unfold psi
    rw [ZMod.val_one, Nat.cast_one]
  refine ⟨⟨by decide, by decide, by decide, by decide⟩, ?_, ?_, ?_, valid, ?_, ?_, ?_⟩
  · intro n m _ _
    constructor
    · intro h
      have := h n 0 (by simp)
      rw [Int.zero_emod] at this
      exact_mod_cast Int.dvd_of_emod_eq_zero this
    · intro h a b hab
      have : (m : ℤ) ∣ a - b := dvd_trans (by exact_mod_cast h) hab
      exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd this)
  · intro m a b h e
    exact h (Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp e))
  · intro m x y
    exact Int.add_emod x y m
  · intro n m hn _
    refine ⟨one n m hn, by rw [nsmul_one, ZMod.natCast_self], hom n m⟩
  · intro n m hn hm
    refine ⟨fun h => ?_, valid n m (by omega) hm⟩
    exact hom n m (AddMonoidHom.mk' (psi n m) h) (one n m hn)
  · intro m _
    refine ⟨fun x => Subsingleton.elim _ _, fun x y => ?_⟩
    have z : ∀ x : ZMod 1, psi 1 m x = 0 := by
      intro x
      have : x = 0 := Subsingleton.elim _ _
      subst this
      simp [psi]
    rw [z, z, z, add_zero]

/-! ### Exercise 08 -/

/-- `x.grp.zoo.cyclic-groups-and-integers.08.solution` -/
theorem coprime_product_missing_step :
    (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → Nat.gcd m n = 1 →
      (∀ k : ℕ, k • ((1, 1) : ZMod m × ZMod n) = 0 ↔ m ∣ k ∧ n ∣ k) ∧
      (∀ k : ℕ, (m ∣ k ∧ n ∣ k) ↔ m * n ∣ k) ∧
      addOrderOf ((1, 1) : ZMod m × ZMod n) = m * n ∧
      (∀ z : ZMod m × ZMod n, z ∈ AddSubgroup.zmultiples ((1, 1) : ZMod m × ZMod n)) ∧
      IsAddCyclic (ZMod m × ZMod n)) ∧
    (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → Nat.gcd m n ≠ 1 → Nat.lcm m n < m * n) := by
  constructor
  · intro m n hm hn hg
    have : NeZero m := ⟨by omega⟩
    have : NeZero n := ⟨by omega⟩
    have h1 : ∀ k : ℕ, k • ((1, 1) : ZMod m × ZMod n) = 0 ↔ m ∣ k ∧ n ∣ k := by
      intro k
      rw [Prod.smul_mk, nsmul_one, nsmul_one, Prod.mk_eq_zero, ZMod.natCast_eq_zero_iff,
        ZMod.natCast_eq_zero_iff]
    have h2 : ∀ k : ℕ, (m ∣ k ∧ n ∣ k) ↔ m * n ∣ k := by
      intro k
      constructor
      · rintro ⟨a, b⟩
        exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hg a b
      · intro h
        exact ⟨dvd_trans (dvd_mul_right m n) h, dvd_trans (dvd_mul_left n m) h⟩
    have h3 : addOrderOf ((1, 1) : ZMod m × ZMod n) = m * n := by
      apply Nat.dvd_antisymm
      · exact addOrderOf_dvd_of_nsmul_eq_zero ((h1 _).mpr ((h2 _).mpr (dvd_refl _)))
      · exact (h2 _).mp ((h1 _).mp (addOrderOf_nsmul_eq_zero _))
    have htop : AddSubgroup.zmultiples ((1, 1) : ZMod m × ZMod n) = ⊤ := by
      apply AddSubgroup.eq_top_of_card_eq
      rw [Nat.card_zmultiples, h3, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
    have h4 : ∀ z : ZMod m × ZMod n, z ∈ AddSubgroup.zmultiples ((1, 1) : ZMod m × ZMod n) := by
      intro z; rw [htop]; trivial
    exact ⟨h1, h2, h3, h4, ⟨⟨(1, 1), h4⟩⟩⟩
  · intro m n hm hn hg
    have h := Nat.gcd_mul_lcm m n
    have g0 : 0 < Nat.gcd m n := Nat.gcd_pos_of_pos_left n hm
    have l0 : 0 < Nat.lcm m n := Nat.lcm_pos hm hn
    have g2 : 2 ≤ Nat.gcd m n := by omega
    have : 2 * Nat.lcm m n ≤ Nat.gcd m n * Nat.lcm m n := Nat.mul_le_mul_right _ g2
    omega

/-! ### Exercise 09 -/

theorem solutions_eq (n d : ℕ) (hn : 1 ≤ n) (x : ZMod n) :
    d • x = 0 ↔ x ∈ AddSubgroup.zmultiples ((n / Nat.gcd d n : ℕ) : ZMod n) := by
  have : NeZero n := ⟨by omega⟩
  have g0 : 0 < Nat.gcd d n := Nat.gcd_pos_of_pos_right d hn
  set g := Nat.gcd d n with hg
  have hd : d = g * (d / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left d n)).symm
  have hn' : n = g * (n / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right d n)).symm
  have cop : Nat.Coprime (n / g) (d / g) := (Nat.coprime_div_gcd_div_gcd g0).symm
  have e : d • x = ((d * x.val : ℕ) : ZMod n) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, nsmul_eq_mul]
  have key : d • x = 0 ↔ n / g ∣ x.val := by
    rw [e, ZMod.natCast_eq_zero_iff]
    have : n ∣ d * x.val ↔ g * (n / g) ∣ g * (d / g * x.val) := by
      rw [← mul_assoc, ← hd, ← hn']
    rw [this, Nat.mul_dvd_mul_iff_left g0, cop.dvd_mul_left]
  rw [key, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨(k : ℤ), ?_⟩
    rw [natCast_zsmul, nsmul_eq_mul, ← Nat.cast_mul, mul_comm, ← hk, ZMod.natCast_zmod_val]
  · rintro ⟨k, hk⟩
    have h0 : d • x = 0 := by
      rw [← hk, smul_comm, nsmul_eq_mul, ← Nat.cast_mul]
      have : n ∣ d * (n / g) := by
        refine ⟨d / g, ?_⟩
        calc d * (n / g) = g * (d / g) * (n / g) := by rw [← hd]
          _ = g * (n / g) * (d / g) := by ring
          _ = n * (d / g) := by rw [← hn']
      rw [(ZMod.natCast_eq_zero_iff _ _).mpr this, smul_zero]
    exact key.mp h0

/-- `x.grp.zoo.cyclic-groups-and-integers.09.solution` -/
theorem card_solutions (n d : ℕ) (hn : 1 ≤ n) (_hd : 1 ≤ d) :
    Nat.card {x : ZMod n // d • x = 0} = Nat.gcd d n ∧
    (∀ x : ZMod n, d • x = 0 ↔ ∃ k < Nat.gcd d n, x = ((k * (n / Nat.gcd d n) : ℕ) : ZMod n)) ∧
    (∀ x : ZMod n, d • x = 0 ↔
      x ∈ AddSubgroup.zmultiples ((n / Nat.gcd d n : ℕ) : ZMod n)) := by
  have : NeZero n := ⟨by omega⟩
  have g0 : 0 < Nat.gcd d n := Nat.gcd_pos_of_pos_right d hn
  have gn : Nat.gcd d n ∣ n := Nat.gcd_dvd_right d n
  have q0 : 0 < n / Nat.gcd d n := Nat.div_pos (Nat.le_of_dvd hn gn) g0
  have ord : addOrderOf ((n / Nat.gcd d n : ℕ) : ZMod n) = Nat.gcd d n := by
    rw [ZMod.addOrderOf_coe _ (by omega), Nat.gcd_eq_right (Nat.div_dvd_of_dvd gn),
      Nat.div_div_self gn (by omega)]
  have card : Nat.card {x : ZMod n // d • x = 0} = Nat.gcd d n := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight (solutions_eq n d hn))]
    exact (Nat.card_zmultiples _).trans ord
  refine ⟨card, fun x => ?_, solutions_eq n d hn⟩
  rw [solutions_eq n d hn]
  constructor
  · intro h
    have hfin : IsOfFinAddOrder ((n / Nat.gcd d n : ℕ) : ZMod n) := isOfFinAddOrder_of_finite _
    rw [← hfin.mem_multiples_iff_mem_zmultiples,
      hfin.mem_multiples_iff_mem_range_addOrderOf, ord] at h
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp h
    exact ⟨k, Finset.mem_range.mp hk, by rw [nsmul_eq_mul, Nat.cast_mul]⟩
  · rintro ⟨k, _, rfl⟩
    rw [Nat.cast_mul, ← nsmul_eq_mul]
    exact AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples _) _

/-! ### Exercise 10 -/

/-- `x.grp.zoo.cyclic-groups-and-integers.10.solution` -/
theorem powers_of_an_element {G : Type u} [Group G] (g : G) :
    (∀ j k : ℤ, g ^ (j + k) = g ^ j * g ^ k) ∧
    Set.range (fun k : ℤ => g ^ k) = (Subgroup.zpowers g : Set G) ∧
    (∃! n : ℕ, ∀ k : ℤ, g ^ k = 1 ↔ (n : ℤ) ∣ k) ∧
    (¬ IsOfFinOrder g → Nonempty (Subgroup.zpowers g ≃* Multiplicative ℤ)) ∧
    (∀ n : ℕ, 1 ≤ n → orderOf g = n →
      Nonempty (Subgroup.zpowers g ≃* Multiplicative (ZMod n))) := by
  have iso : Nonempty (Subgroup.zpowers g ≃* Multiplicative (ZMod (orderOf g))) :=
    ⟨(zmodMulEquivOfGenerator (G := Subgroup.zpowers g)
      (g := ⟨g, Subgroup.mem_zpowers g⟩) (fun x => by
        obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp x.2
        exact Subgroup.mem_zpowers_iff.mpr ⟨k, Subtype.ext (by simpa using hk)⟩)
      (by rw [Nat.card_zpowers])).symm⟩
  refine ⟨fun j k => zpow_add g j k, rfl, ?_, ?_, ?_⟩
  · refine ⟨orderOf g, fun k => orderOf_dvd_iff_zpow_eq_one.symm, fun n hn => ?_⟩
    apply Nat.dvd_antisymm
    · have : g ^ (orderOf g : ℤ) = 1 := by rw [zpow_natCast]; exact pow_orderOf_eq_one g
      exact_mod_cast (hn _).mp this
    · have : g ^ (n : ℤ) = 1 := (hn _).mpr (dvd_refl _)
      rw [zpow_natCast] at this
      exact orderOf_dvd_of_pow_eq_one this
  · intro h
    have h0 : orderOf g = 0 := orderOf_eq_zero h
    rw [h0] at iso
    exact iso
  · intro n _ h
    rw [h] at iso
    exact iso

/-! ### Exercise 11 -/

/-- `x.grp.zoo.cyclic-groups-and-integers.11.solution` -/
theorem count_homs_zmod :
    (Nat.card (ZMod 12 →+ ZMod 18) = 6 ∧
      ∀ y : ZMod 18, (∃ f : ZMod 12 →+ ZMod 18, f 1 = y) ↔
        y ∈ ({0, 3, 6, 9, 12, 15} : Finset (ZMod 18))) ∧
    (∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
      Nat.card (ZMod m →+ ZMod n) = Nat.gcd m n ∧
      (∀ (f : ZMod m →+ ZMod n) (x : ZMod m), f x = x.val • f 1) ∧
      (∀ y : ZMod n, (∃ f : ZMod m →+ ZMod n, f 1 = y) ↔ m • y = 0)) := by
  have general : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
      Nat.card (ZMod m →+ ZMod n) = Nat.gcd m n ∧
      (∀ (f : ZMod m →+ ZMod n) (x : ZMod m), f x = x.val • f 1) ∧
      (∀ y : ZMod n, (∃ f : ZMod m →+ ZMod n, f 1 = y) ↔ m • y = 0) := by
    intro m n hm hn
    have : NeZero m := ⟨by omega⟩
    have : NeZero n := ⟨by omega⟩
    have fixed : ∀ (f : ZMod m →+ ZMod n) (x : ZMod m), f x = x.val • f 1 := by
      intro f x
      rw [← map_nsmul, nsmul_one, ZMod.natCast_zmod_val]
    have nec : ∀ f : ZMod m →+ ZMod n, m • f 1 = 0 := by
      intro f
      rw [← map_nsmul, nsmul_one, ZMod.natCast_self, map_zero]
    have occurs : ∀ y : ZMod n, m • y = 0 → ∃ f : ZMod m →+ ZMod n, f 1 = y := by
      intro y hy
      have hz : (zmultiplesHom (ZMod n) y) (m : ℤ) = 0 := by
        rw [zmultiplesHom_apply, natCast_zsmul, hy]
      refine ⟨ZMod.lift m ⟨zmultiplesHom (ZMod n) y, hz⟩, ?_⟩
      have := ZMod.lift_coe m ⟨zmultiplesHom (ZMod n) y, hz⟩ 1
      rw [Int.cast_one, zmultiplesHom_apply, one_zsmul] at this
      exact this
    have iff : ∀ y : ZMod n, (∃ f : ZMod m →+ ZMod n, f 1 = y) ↔ m • y = 0 :=
      fun y => ⟨fun ⟨f, hf⟩ => hf ▸ nec f, occurs y⟩
    refine ⟨?_, fixed, iff⟩
    let e : (ZMod m →+ ZMod n) ≃ {y : ZMod n // m • y = 0} :=
      Equiv.ofBijective (fun f => ⟨f 1, nec f⟩) ⟨fun f g h => by
        have h' : f 1 = g 1 := congrArg Subtype.val h
        exact AddMonoidHom.ext fun x => by rw [fixed f x, fixed g x, h'],
      fun y => by
        obtain ⟨f, hf⟩ := occurs y.1 y.2
        exact ⟨f, Subtype.ext hf⟩⟩
    rw [Nat.card_congr e]
    exact (card_solutions n m hn hm).1
  refine ⟨⟨(general 12 18 (by omega) (by omega)).1.trans (by decide), fun y => ?_⟩, general⟩
  rw [(general 12 18 (by omega) (by omega)).2.2 y]
  revert y
  decide

end Arche.Lessons.Sol.L8.B12

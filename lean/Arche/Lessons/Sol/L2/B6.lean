import Mathlib

/-!
Witnesses for false claims on orders and subgroup lattices.
-/

namespace Arche.Lessons.Sol.L2.B6

open Pointwise

/-! ### A maximal antichain need not meet every maximal chain -/

inductive P4 | a | b | c | d
  deriving DecidableEq, Fintype

def P4.le (x y : P4) : Prop :=
  x = y ∨ (x = .a ∧ y = .c) ∨ (x = .b ∧ y = .c) ∨ (x = .b ∧ y = .d)

instance : DecidableRel P4.le := fun x y => by unfold P4.le; infer_instance

instance : PartialOrder P4 where
  le := P4.le
  le_refl x := Or.inl rfl
  le_trans := by
    have h : ∀ x y z : P4, P4.le x y → P4.le y z → P4.le x z := by decide
    exact h
  le_antisymm := by
    have h : ∀ x y : P4, P4.le x y → P4.le y x → x = y := by decide
    exact h

instance : DecidableLE P4 := fun x y => inferInstanceAs (Decidable (P4.le x y))

lemma ad_max : IsMaxAntichain (· ≤ ·) ({.a, .d} : Set P4) := by
  refine ⟨?_, fun t ht hsub => Set.Subset.antisymm hsub fun x hx => ?_⟩
  · intro x hx y hy hxy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      first | exact absurd rfl hxy | (change ¬ P4.le _ _; decide)
  · have ha : P4.a ∈ t := hsub (by simp)
    have hd : P4.d ∈ t := hsub (by simp)
    cases x
    · simp
    · exact absurd (show P4.b ≤ P4.d by decide) (ht hx hd (by decide))
    · exact absurd (show P4.a ≤ P4.c by decide) (ht ha hx (by decide))
    · simp

lemma bc_max : IsMaxChain (· ≤ ·) ({.b, .c} : Set P4) := by
  refine ⟨?_, fun t ht hsub => Set.Subset.antisymm hsub fun x hx => ?_⟩
  · intro x hx y hy hxy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      first | exact absurd rfl hxy | (change P4.le _ _ ∨ P4.le _ _; decide)
  · have hb : P4.b ∈ t := hsub (by simp)
    have hc : P4.c ∈ t := hsub (by simp)
    cases x
    · rcases ht hx hb (by decide) with h | h <;> exact absurd h (by decide)
    · simp
    · simp
    · rcases ht hx hc (by decide) with h | h <;> exact absurd h (by decide)

/-- The first level: the minimal elements. -/
def L0 : Set P4 := {x | IsMin x}
/-- The second level: the minimal elements of what remains. -/
def L1 : Set P4 := {x | Minimal (fun y => y ∉ L0) x}

lemma L0_eq : L0 = {.a, .b} := by
  have h : ∀ x : P4, (∀ y, y ≤ x → x ≤ y) ↔ (x = .a ∨ x = .b) := by decide
  ext x
  exact h x

lemma L1_eq : L1 = {.c, .d} := by
  have h : ∀ x : P4, ((¬ (x = .a ∨ x = .b)) ∧ ∀ y, ¬ (y = .a ∨ y = .b) → y ≤ x → x ≤ y) ↔
      (x = .c ∨ x = .d) := by decide
  ext x
  change Minimal (fun y => y ∉ L0) x ↔ _
  rw [L0_eq]
  exact h x

lemma chain_pair {x y : P4} (h : x ≤ y) : IsChain (· ≤ ·) ({x, y} : Set P4) :=
  IsChain.pair h

lemma meets_levels (C : Set P4) (hC : IsMaxChain (· ≤ ·) C) :
    (∃! x, x ∈ C ∧ x ∈ L0) ∧ (∃! x, x ∈ C ∧ x ∈ L1) := by
  have key : ∀ (u v : P4), u ≤ v → C ⊆ {u, v} → u ∈ C ∧ v ∈ C := by
    intro u v huv hsub
    have := hC.2 (chain_pair huv) hsub
    rw [this]; simp
  have inc : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → x ≤ y ∨ y ≤ x := fun x hx y hy h => hC.1 hx hy h
  have e0 : ∃ x, x ∈ C ∧ (x = .a ∨ x = .b) := by
    by_contra hne
    have hsub : ∀ x ∈ C, x = .c ∨ x = .d := by
      intro x hx
      cases x
      · exact absurd ⟨_, hx, Or.inl rfl⟩ hne
      · exact absurd ⟨_, hx, Or.inr rfl⟩ hne
      · exact Or.inl rfl
      · exact Or.inr rfl
    by_cases hd : P4.d ∈ C
    · have : C ⊆ {.b, .d} := by
        intro x hx
        rcases hsub x hx with rfl | rfl
        · rcases inc _ hx _ hd (by decide) with h | h <;> exact absurd h (by decide)
        · simp
      exact hne ⟨.b, (key .b .d (by decide) this).1, Or.inr rfl⟩
    · have : C ⊆ {.b, .c} := by
        intro x hx
        rcases hsub x hx with rfl | rfl
        · simp
        · exact absurd hx hd
      exact hne ⟨.b, (key .b .c (by decide) this).1, Or.inr rfl⟩
  have e1 : ∃ x, x ∈ C ∧ (x = .c ∨ x = .d) := by
    by_contra hne
    have hsub : ∀ x ∈ C, x = .a ∨ x = .b := by
      intro x hx
      cases x
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd ⟨_, hx, Or.inl rfl⟩ hne
      · exact absurd ⟨_, hx, Or.inr rfl⟩ hne
    by_cases ha : P4.a ∈ C
    · have : C ⊆ {.a, .c} := by
        intro x hx
        rcases hsub x hx with rfl | rfl
        · simp
        · rcases inc _ hx _ ha (by decide) with h | h <;> exact absurd h (by decide)
      exact hne ⟨.c, (key .a .c (by decide) this).2, Or.inl rfl⟩
    · have : C ⊆ {.b, .c} := by
        intro x hx
        rcases hsub x hx with rfl | rfl
        · exact absurd hx ha
        · simp
      exact hne ⟨.c, (key .b .c (by decide) this).2, Or.inl rfl⟩
  rw [L0_eq, L1_eq]
  constructor
  · obtain ⟨x, hx, h⟩ := e0
    refine ⟨x, ⟨hx, h⟩, fun y ⟨hy, h'⟩ => ?_⟩
    by_contra hne
    have h' : y = .a ∨ y = .b := h'
    have := inc y hy x hx hne
    rcases h with rfl | rfl <;> rcases h' with rfl | rfl <;>
      first | exact hne rfl | (rcases this with t | t <;> exact absurd t (by decide))
  · obtain ⟨x, hx, h⟩ := e1
    refine ⟨x, ⟨hx, h⟩, fun y ⟨hy, h'⟩ => ?_⟩
    by_contra hne
    have h' : y = .c ∨ y = .d := h'
    have := inc y hy x hx hne
    rcases h with rfl | rfl <;> rcases h' with rfl | rfl <;>
      first | exact hne rfl | (rcases this with t | t <;> exact absurd t (by decide))

/-- grp.order.false-maximal-antichain-meets-chains.witness -/
theorem antichain_chains :
    (∀ x y : P4, x < y ↔ (x = .a ∧ y = .c) ∨ (x = .b ∧ y = .c) ∨ (x = .b ∧ y = .d)) ∧
    IsMaxAntichain (· ≤ ·) ({.a, .d} : Set P4) ∧ IsMaxChain (· ≤ ·) ({.b, .c} : Set P4) ∧
    Disjoint ({.a, .d} : Set P4) {.b, .c} ∧
    L0 = {.a, .b} ∧ L1 = {.c, .d} ∧
    (∀ C : Set P4, IsMaxChain (· ≤ ·) C → (∃! x, x ∈ C ∧ x ∈ L0) ∧ (∃! x, x ∈ C ∧ x ∈ L1)) ∧
    ({.a, .d} : Set P4) ≠ L0 ∧ ({.a, .d} : Set P4) ≠ L1 ∧
    ¬ ∀ (P : Type) [PartialOrder P] [Finite P] (A C : Set P),
      IsMaxAntichain (· ≤ ·) A → IsMaxChain (· ≤ ·) C → (A ∩ C).Nonempty := by
  have disj : Disjoint ({.a, .d} : Set P4) {.b, .c} := by
    rw [Set.disjoint_left]; intro x hx hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with h | h <;> cases h
  refine ⟨?_, ad_max, bc_max, disj, L0_eq, L1_eq, meets_levels, ?_, ?_, ?_⟩
  · intro x y
    rw [lt_iff_le_not_ge]
    revert x y; decide
  · rw [L0_eq]; intro h
    have : P4.d ∈ ({.a, .b} : Set P4) := h ▸ (by simp)
    simp at this
  · rw [L1_eq]; intro h
    have : P4.a ∈ ({.c, .d} : Set P4) := h ▸ (by simp)
    simp at this
  · intro h
    obtain ⟨x, hx, hy⟩ := h P4 _ _ ad_max bc_max
    exact Set.disjoint_left.mp disj hx hy

/-! ### Maximal subgroups avoiding an element -/

lemma mem_zpowers_two {G : Type*} [Group G] {x y : G} (h : x * x = 1) :
    y ∈ Subgroup.zpowers x ↔ y = 1 ∨ y = x := by
  have hx : x ^ ((2 : ℕ) : ℤ) = 1 := by rw [zpow_natCast, pow_two, h]
  constructor
  · rintro ⟨k, rfl⟩
    have e : x ^ k = x ^ (k % ((2 : ℕ) : ℤ)) := zpow_eq_zpow_emod' k (by exact_mod_cast hx)
    have : k % 2 = 0 ∨ k % 2 = 1 := by omega
    rcases this with t | t <;> simp [e, t]
  · rintro (rfl | rfl)
    · exact one_mem _
    · exact Subgroup.mem_zpowers _

abbrev V4 := Multiplicative (ZMod 2) × Multiplicative (ZMod 2)
def va : V4 := (Multiplicative.ofAdd 1, 1)
def vb : V4 := (1, Multiplicative.ofAdd 1)

lemma v4_sq (x : V4) : x * x = 1 := by revert x; decide
lemma v4_cases (x : V4) : x = 1 ∨ x = va ∨ x = vb ∨ x = va * vb := by revert x; decide

lemma mem_V {x y : V4} : y ∈ Subgroup.zpowers x ↔ y = 1 ∨ y = x := mem_zpowers_two (v4_sq x)

lemma v4_two {H : Subgroup V4} (h : (va ∈ H ∧ vb ∈ H) ∨ (va ∈ H ∧ va * vb ∈ H) ∨
    (vb ∈ H ∧ va * vb ∈ H)) : H = ⊤ := by
  have key : va ∈ H → vb ∈ H → H = ⊤ := by
    intro ha hb
    rw [eq_top_iff]; intro x _
    rcases v4_cases x with rfl | rfl | rfl | rfl
    exacts [one_mem _, ha, hb, mul_mem ha hb]
  rcases h with ⟨ha, hb⟩ | ⟨ha, hab⟩ | ⟨hb, hab⟩
  · exact key ha hb
  · refine key ha ?_
    have := mul_mem ha hab
    rwa [show va * (va * vb) = vb by decide] at this
  · refine key ?_ hb
    have := mul_mem hab hb
    rwa [show va * vb * vb = va by decide] at this

lemma v4_subgroups (H : Subgroup V4) : H = ⊥ ∨ H = Subgroup.zpowers va ∨
    H = Subgroup.zpowers vb ∨ H = Subgroup.zpowers (va * vb) ∨ H = ⊤ := by
  by_cases htop : H = ⊤
  · exact Or.inr (Or.inr (Or.inr (Or.inr htop)))
  have one : ∀ x : V4, x ∈ H → (∀ y ∈ H, y = 1 ∨ y = x) → H = Subgroup.zpowers x := by
    intro x hx h
    ext y; rw [mem_V]
    exact ⟨h y, fun h' => by rcases h' with rfl | rfl; exacts [one_mem _, hx]⟩
  by_cases ha : va ∈ H
  · refine Or.inr (Or.inl (one _ ha fun y hy => ?_))
    rcases v4_cases y with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd (v4_two (Or.inl ⟨ha, hy⟩)) htop
    · exact absurd (v4_two (Or.inr (Or.inl ⟨ha, hy⟩))) htop
  by_cases hb : vb ∈ H
  · refine Or.inr (Or.inr (Or.inl (one _ hb fun y hy => ?_)))
    rcases v4_cases y with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact absurd hy ha
    · exact Or.inr rfl
    · exact absurd (v4_two (Or.inr (Or.inr ⟨hb, hy⟩))) htop
  by_cases hab : va * vb ∈ H
  · refine Or.inr (Or.inr (Or.inr (Or.inl (one _ hab fun y hy => ?_))))
    rcases v4_cases y with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact absurd hy ha
    · exact absurd hy hb
    · exact Or.inr rfl
  · left
    rw [Subgroup.eq_bot_iff_forall]
    intro y hy
    rcases v4_cases y with rfl | rfl | rfl | rfl
    exacts [rfl, absurd hy ha, absurd hy hb, absurd hy hab]

lemma v4_above {x : V4} (hx : x ≠ 1) {K : Subgroup V4} (h : Subgroup.zpowers x < K) : K = ⊤ := by
  have hxK : x ∈ K := h.le (Subgroup.mem_zpowers _)
  obtain ⟨y, hyK, hy⟩ := Set.exists_of_ssubset (SetLike.coe_ssubset_coe.mpr h)
  rw [SetLike.mem_coe, mem_V, not_or] at hy
  replace hyK : y ∈ K := hyK
  refine v4_two ?_
  have e : ∀ x y : V4, x ≠ 1 → y ≠ 1 → y ≠ x →
      (va = x ∨ va = y ∨ va = x * y) ∧ (vb = x ∨ vb = y ∨ vb = x * y) := by decide
  have := e x y hx hy.1 hy.2
  have mem : ∀ z, z = x ∨ z = y ∨ z = x * y → z ∈ K := by
    rintro z (rfl | rfl | rfl)
    exacts [hxK, hyK, mul_mem hxK hyK]
  exact Or.inl ⟨mem _ this.1, mem _ this.2⟩

lemma cyclic_le {G : Type*} [Group G] [Finite G] [IsCyclic G] (H K : Subgroup G)
    (h : Nat.card H ∣ Nat.card K) : H ≤ K := by
  classical
  have := Fintype.ofFinite G
  set n := Nat.card K with hn
  have hpos : 0 < n := Nat.card_pos
  have hle := IsCyclic.card_pow_eq_one_le (α := G) hpos
  have hK : ∀ g ∈ K, g ^ n = 1 := fun g hg => by
    have : (⟨g, hg⟩ : K) ^ n = 1 := by rw [hn]; exact pow_card_eq_one'
    simpa using congrArg Subtype.val this
  have hH : ∀ g ∈ H, g ^ n = 1 := fun g hg => by
    have : (⟨g, hg⟩ : H) ^ n = 1 := orderOf_dvd_iff_pow_eq_one.mp
      ((orderOf_dvd_natCard _).trans h)
    simpa using congrArg Subtype.val this
  have eqS : (K : Set G).toFinset = Finset.univ.filter (fun g : G => g ^ n = 1) := by
    refine Finset.eq_of_subset_of_card_le (fun g hg => ?_) ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hK g (by simpa using hg)
    · refine hle.trans (le_of_eq ?_)
      rw [hn, Set.toFinset_card, Nat.card_eq_fintype_card]
      exact Fintype.card_congr (Equiv.refl _)
  intro g hg
  have : g ∈ (K : Set G).toFinset := by rw [eqS]; simp [hH g hg]
  simpa using this

lemma klein_of_two_maximal {G : Type*} [Group G] [Finite G] (hG : Nat.card G ≤ 4)
    (p : Subgroup G → Prop) (M N : Subgroup G) (hM : Maximal p M) (hN : Maximal p N)
    (hne : M ≠ N) : IsKleinFour G := by
  have h1 : ¬ M ≤ N := fun h => hne (le_antisymm h (hM.2 hN.1 h))
  have h2 : ¬ N ≤ M := fun h => hne (le_antisymm (hN.2 hM.1 h) h)
  have pos : 0 < Nat.card G := Nat.card_pos
  have ncyc : ¬ IsCyclic G := by
    intro hc
    have a := Subgroup.card_subgroup_dvd_card M
    have b := Subgroup.card_subgroup_dvd_card N
    have : Nat.card M ∣ Nat.card N ∨ Nat.card N ∣ Nat.card M := by
      have key : ∀ n i j : Fin 5, 0 < n.val → i.val ∣ n.val → j.val ∣ n.val →
          i.val ∣ j.val ∨ j.val ∣ i.val := by decide
      have i4 := Nat.le_of_dvd pos a
      have j4 := Nat.le_of_dvd pos b
      exact key ⟨Nat.card G, by omega⟩ ⟨Nat.card M, by omega⟩ ⟨Nat.card N, by omega⟩ pos a b
    rcases this with h | h
    · exact h1 (cyclic_le _ _ h)
    · exact h2 (cyclic_le _ _ h)
  have h4 : Nat.card G = 4 := by
    have : Nat.card G = 1 ∨ Nat.card G = 2 ∨ Nat.card G = 3 ∨ Nat.card G = 4 := by omega
    rcases this with h | h | h | h
    · have := (Nat.card_eq_one_iff_unique.mp h).1
      exact absurd isCyclic_of_subsingleton ncyc
    · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      exact absurd (isCyclic_of_prime_card h) ncyc
    · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      exact absurd (isCyclic_of_prime_card h) ncyc
    · exact h
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact ⟨h4, (not_isCyclic_iff_exponent_eq_prime Nat.prime_two (by rw [h4]; rfl)).mp ncyc⟩

lemma c4_subgroups (H : Subgroup (Multiplicative (ZMod 4))) :
    H = ⊥ ∨ H = Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 4)) ∨ H = ⊤ := by
  have hc : Nat.card (Multiplicative (ZMod 4)) = 4 := by
    rw [Nat.card_eq_fintype_card]; rfl
  have hd := Subgroup.card_subgroup_dvd_card H
  rw [hc] at hd
  have : Nat.card H = 1 ∨ Nat.card H = 2 ∨ Nat.card H = 4 := by
    have key : ∀ n < 5, n ∣ 4 → n = 1 ∨ n = 2 ∨ n = 4 := by decide
    exact key _ (by have := Nat.le_of_dvd (by norm_num) hd; omega) hd
  rcases this with h | h | h
  · exact Or.inl (Subgroup.eq_bot_of_card_eq H h)
  · right; left
    have hz : ∀ y : Multiplicative (ZMod 4),
        y ∈ Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 4)) ↔
          y = 1 ∨ y = Multiplicative.ofAdd 2 := fun y => mem_zpowers_two (by decide)
    have le : H ≤ Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 4)) := by
      intro y hy
      have : (⟨y, hy⟩ : H) ^ 2 = 1 := by rw [← h]; exact pow_card_eq_one'
      have : y ^ 2 = 1 := by simpa using congrArg Subtype.val this
      have key : ∀ y : Multiplicative (ZMod 4), y ^ 2 = 1 → y = 1 ∨ y = Multiplicative.ofAdd 2 := by
        decide
      exact (hz y).mpr (key y this)
    refine Subgroup.eq_of_le_of_card_ge le ?_
    rw [h, Nat.card_zpowers, orderOf_eq_prime (p := 2) (by decide) (by decide)]
  · exact Or.inr (Or.inr (Subgroup.eq_top_of_card_eq H (h.trans hc.symm)))

lemma int_maximal (H : AddSubgroup ℤ) :
    Maximal (fun K : AddSubgroup ℤ => (1 : ℤ) ∉ K) H ↔
      ∃ p : ℕ, p.Prime ∧ H = AddSubgroup.zmultiples (p : ℤ) := by
  have gen : ∀ K : AddSubgroup ℤ, ∃ n : ℕ, K = AddSubgroup.zmultiples (n : ℤ) := by
    intro K
    obtain ⟨a, ha⟩ : ∃ a : ℤ, AddSubgroup.zmultiples a = K := by
      obtain ⟨g, hg⟩ := (AddSubgroup.isAddCyclic K).exists_zsmul_surjective
      refine ⟨g.1, le_antisymm (AddSubgroup.zmultiples_le.mpr g.2) fun x hx => ?_⟩
      obtain ⟨k, hk⟩ := hg ⟨x, hx⟩
      exact ⟨k, by simpa using congrArg Subtype.val hk⟩
    refine ⟨a.natAbs, ?_⟩
    rw [Int.zmultiples_natAbs, ha]
  have le_iff : ∀ m n : ℕ, AddSubgroup.zmultiples (m : ℤ) ≤ AddSubgroup.zmultiples (n : ℤ) ↔ n ∣ m := by
    intro m n
    rw [AddSubgroup.zmultiples_le, Int.mem_zmultiples_iff, Int.natCast_dvd_natCast]
  have one : ∀ n : ℕ, (1 : ℤ) ∈ AddSubgroup.zmultiples (n : ℤ) ↔ n = 1 := by
    intro n
    rw [Int.mem_zmultiples_iff, show (1 : ℤ) = ((1 : ℕ) : ℤ) by simp, Int.natCast_dvd_natCast,
      Nat.dvd_one]
  obtain ⟨n, rfl⟩ := gen H
  constructor
  · rintro ⟨h1, hmax⟩
    have hn1 : n ≠ 1 := fun h => h1 ((one n).mpr h)
    have key : ∀ d : ℕ, d ∣ n → d ≠ 1 → n ∣ d := fun d hd hd1 =>
      (le_iff d n).mp (hmax (y := AddSubgroup.zmultiples (d : ℤ)) (fun h => hd1 ((one d).mp h))
        ((le_iff n d).mpr hd))
    have hn0 : n ≠ 0 := by
      intro h; subst h
      exact absurd (key 2 (dvd_zero _) (by norm_num)) (by norm_num)
    refine ⟨n, Nat.prime_def.mpr ⟨by omega, fun d hd => ?_⟩, rfl⟩
    by_cases h : d = 1
    · exact Or.inl h
    · exact Or.inr (Nat.dvd_antisymm hd (key d hd h))
  · rintro ⟨p, hp, e⟩
    rw [e]
    refine ⟨fun h => hp.ne_one ((one p).mp h), fun K hK hle => ?_⟩
    obtain ⟨m, rfl⟩ := gen K
    have hm := (le_iff p m).mp hle
    rcases (Nat.dvd_prime hp).mp hm with h | h
    · exact absurd ((one m).mpr h) hK
    · rw [h]

/-- grp.order.false-maximal-avoiding-unique.witness -/
theorem avoiding_not_unique :
    (∀ H : Subgroup V4, va * vb ∉ H ↔ H = ⊥ ∨ H = Subgroup.zpowers va ∨ H = Subgroup.zpowers vb) ∧
    (∀ K : Subgroup V4, Subgroup.zpowers va < K → K = ⊤) ∧
    (∀ K : Subgroup V4, Subgroup.zpowers vb < K → K = ⊤) ∧
    Maximal (fun H => va * vb ∉ H) (Subgroup.zpowers va) ∧
    Maximal (fun H => va * vb ∉ H) (Subgroup.zpowers vb) ∧
    Subgroup.zpowers va ≠ Subgroup.zpowers vb ∧
    va * vb ∈ Subgroup.closure ((Subgroup.zpowers va : Set V4) ∪ Subgroup.zpowers vb) ∧
    Subgroup.closure ((Subgroup.zpowers va : Set V4) ∪ Subgroup.zpowers vb) = ⊤ ∧
    (⊥ < Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 4)) ∧
      Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 4)) < ⊤) ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G ≤ 4 → ∀ (x : G) (M N : Subgroup G),
      Maximal (fun H => x ∉ H) M → Maximal (fun H => x ∉ H) N → M ≠ N →
      Nat.card G = 4 ∧ Nonempty (G ≃* V4)) ∧
    (∀ H : Subgroup (Multiplicative (ZMod 4)),
      H = ⊥ ∨ H = Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 4)) ∨ H = ⊤) ∧
    (∀ x : Multiplicative (ZMod 4), x ≠ 1 → ∀ M N : Subgroup (Multiplicative (ZMod 4)),
      Maximal (fun H => x ∉ H) M → Maximal (fun H => x ∉ H) N → M = N) ∧
    (∀ H : AddSubgroup ℤ, Maximal (fun K : AddSubgroup ℤ => (1 : ℤ) ∉ K) H ↔
      ∃ p : ℕ, p.Prime ∧ H = AddSubgroup.zmultiples (p : ℤ)) ∧
    {H : AddSubgroup ℤ | Maximal (fun K : AddSubgroup ℤ => (1 : ℤ) ∉ K) H}.Infinite ∧
    ¬ ∀ (G : Type) [Group G] (x : G) (M N : Subgroup G),
      Maximal (fun H => x ∉ H) M → Maximal (fun H => x ∉ H) N → M = N := by
  have nz : ∀ z : V4, z = va ∨ z = vb → va * vb ∉ Subgroup.zpowers z := by
    intro z hz h
    rw [mem_V] at h
    rcases hz with rfl | rfl <;> revert h <;> decide
  have maxz : ∀ z : V4, z = va ∨ z = vb → Maximal (fun H => va * vb ∉ H) (Subgroup.zpowers z) := by
    intro z hz
    refine ⟨nz z hz, fun K hK hle => ?_⟩
    by_contra h
    have : K = ⊤ := v4_above (by rcases hz with rfl | rfl <;> decide) (lt_of_le_not_ge hle h)
    exact hK (this ▸ Subgroup.mem_top _)
  have ne : Subgroup.zpowers va ≠ Subgroup.zpowers vb := by
    intro h
    have : va ∈ Subgroup.zpowers vb := h ▸ Subgroup.mem_zpowers va
    rw [mem_V] at this; revert this; decide
  refine ⟨?_, fun K => v4_above (by decide), fun K => v4_above (by decide), maxz _ (Or.inl rfl),
    maxz _ (Or.inr rfl), ne, ?_, ?_, ?_, ?_, c4_subgroups, ?_, int_maximal, ?_, ?_⟩
  · intro H
    constructor
    · intro h
      rcases v4_subgroups H with e | e | e | e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr e)
      · exact absurd (e ▸ Subgroup.mem_zpowers (va * vb)) h
      · exact absurd (e ▸ Subgroup.mem_top (va * vb)) h
    · rintro (rfl | rfl | rfl)
      · rw [Subgroup.mem_bot]; decide
      · exact nz _ (Or.inl rfl)
      · exact nz _ (Or.inr rfl)
  · exact mul_mem (Subgroup.subset_closure (Or.inl (Subgroup.mem_zpowers va)))
      (Subgroup.subset_closure (Or.inr (Subgroup.mem_zpowers vb)))
  · exact v4_two (Or.inl ⟨Subgroup.subset_closure (Or.inl (Subgroup.mem_zpowers va)),
      Subgroup.subset_closure (Or.inr (Subgroup.mem_zpowers vb))⟩)
  · constructor
    · rw [bot_lt_iff_ne_bot, Ne, Subgroup.zpowers_eq_bot]; decide
    · rw [lt_top_iff_ne_top]
      intro h
      have := h ▸ Subgroup.mem_top (Multiplicative.ofAdd (1 : ZMod 4))
      rw [mem_zpowers_two (by decide)] at this
      revert this; decide
  · intro G _ _ hG x M N hM hN hne
    have := klein_of_two_maximal hG _ M N hM hN hne
    have : IsKleinFour V4 := ⟨by rw [Nat.card_eq_fintype_card]; rfl, by
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      exact (Monoid.exponent_eq_prime_iff Nat.prime_two).mpr fun g hg =>
        orderOf_eq_prime (by rw [pow_two, v4_sq]) hg⟩
    exact ⟨IsKleinFour.card_four, IsKleinFour.nonempty_mulEquiv⟩
  · intro x hx M N hM hN
    by_contra hne
    have hc : Nat.card (Multiplicative (ZMod 4)) = 4 := by
      rw [Nat.card_eq_fintype_card]; rfl
    have := klein_of_two_maximal hc.le _ M N hM hN hne
    have h2 := IsKleinFour.exponent_two (G := Multiplicative (ZMod 4))
    have := Monoid.pow_exponent_eq_one (Multiplicative.ofAdd (1 : ZMod 4))
    rw [h2] at this
    revert this; decide
  · refine Set.infinite_of_injective_forall_mem
      (f := fun p : Nat.Primes => AddSubgroup.zmultiples ((p : ℕ) : ℤ)) ?_
      (fun p => (int_maximal _).mpr ⟨p, p.2, rfl⟩)
    intro p q h
    have h' : AddSubgroup.zmultiples ((p : ℕ) : ℤ) = AddSubgroup.zmultiples ((q : ℕ) : ℤ) := h
    have a : ((q : ℕ) : ℤ) ∣ ((p : ℕ) : ℤ) := by
      rw [← Int.mem_zmultiples_iff, ← h']; exact AddSubgroup.mem_zmultiples _
    have b : ((p : ℕ) : ℤ) ∣ ((q : ℕ) : ℤ) := by
      rw [← Int.mem_zmultiples_iff, h']; exact AddSubgroup.mem_zmultiples _
    exact Subtype.ext (Nat.dvd_antisymm (Int.natCast_dvd_natCast.mp b)
      (Int.natCast_dvd_natCast.mp a))
  · intro h
    exact ne (h V4 (va * vb) _ _ (maxz _ (Or.inl rfl)) (maxz _ (Or.inr rfl)))

/-! ### A maximal element need not be greatest -/

inductive Two | p | q
  deriving DecidableEq, Fintype

instance : PartialOrder Two where
  le := Eq
  le_refl _ := rfl
  le_trans _ _ _ := Eq.trans
  le_antisymm _ _ h _ := h

/-- grp.order.false-maximal-is-greatest.witness -/
theorem maximal_not_greatest :
    ((∀ x y : Two, x ≤ y ↔ x = y) ∧ Two.p ≠ Two.q ∧ IsMax Two.p ∧ IsMax Two.q ∧
      (¬ ∀ x : Two, x ≤ .p) ∧ (¬ ∀ x : Two, x ≤ .q)) ∧
    (∀ (P : Type*) [PartialOrder P] [Subsingleton P] (m x : P), x ≤ m) ∧
    (∀ H : Subgroup V4, H ≠ ⊤ ↔ H = ⊥ ∨ H = Subgroup.zpowers va ∨ H = Subgroup.zpowers vb ∨
      H = Subgroup.zpowers (va * vb)) ∧
    (∀ H : Subgroup V4, H ≠ ⊤ → Nat.card H = 1 ∨ Nat.card H = 2) ∧
    (IsCoatom (Subgroup.zpowers va) ∧ IsCoatom (Subgroup.zpowers vb) ∧
      IsCoatom (Subgroup.zpowers (va * vb))) ∧
    (¬ Subgroup.zpowers va ≤ Subgroup.zpowers vb ∧ ¬ Subgroup.zpowers vb ≤ Subgroup.zpowers va ∧
      ¬ Subgroup.zpowers va ≤ Subgroup.zpowers (va * vb) ∧
      ¬ Subgroup.zpowers (va * vb) ≤ Subgroup.zpowers va ∧
      ¬ Subgroup.zpowers vb ≤ Subgroup.zpowers (va * vb) ∧
      ¬ Subgroup.zpowers (va * vb) ≤ Subgroup.zpowers vb) ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G ≤ 4 → ∀ M K : Subgroup G,
      Maximal (fun H : Subgroup G => H ≠ ⊤) M → K ≠ ⊤ → ¬ K ≤ M →
      Nat.card G = 4 ∧ Nonempty (G ≃* V4)) ∧
    (¬ ∀ (P : Type) [PartialOrder P] (m : P), IsMax m → ∀ x, x ≤ m) := by
  have mp : IsMax Two.p := fun x h => Eq.symm h
  have mq : IsMax Two.q := fun x h => Eq.symm h
  have np : ¬ ∀ x : Two, x ≤ .p := fun h => by
    have : Two.q = Two.p := h .q
    cases this
  have nq : ¬ ∀ x : Two, x ≤ .q := fun h => by
    have : Two.p = Two.q := h .p
    cases this
  have proper : ∀ x : V4, Subgroup.zpowers x ≠ ⊤ := by
    intro x h
    have e : ∀ x : V4, ∃ y, y ≠ 1 ∧ y ≠ x := by decide
    obtain ⟨y, h1, h2⟩ := e x
    have : y ∈ Subgroup.zpowers x := h ▸ Subgroup.mem_top y
    rw [mem_V] at this
    rcases this with t | t
    exacts [h1 t, h2 t]
  have coat : ∀ x : V4, x ≠ 1 → IsCoatom (Subgroup.zpowers x) := fun x hx =>
    ⟨proper x, fun K hK => v4_above hx hK⟩
  have inc : ∀ x y : V4, x ≠ 1 → x ≠ y → ¬ Subgroup.zpowers x ≤ Subgroup.zpowers y := by
    intro x y h1 h2 h
    have := h (Subgroup.mem_zpowers x)
    rw [mem_V] at this
    rcases this with t | t
    exacts [h1 t, h2 t]
  refine ⟨⟨fun _ _ => Iff.rfl, by decide, mp, mq, np, nq⟩, ?_, ?_, ?_,
    ⟨coat _ (by decide), coat _ (by decide), coat _ (by decide)⟩,
    ⟨inc _ _ (by decide) (by decide), inc _ _ (by decide) (by decide),
      inc _ _ (by decide) (by decide), inc _ _ (by decide) (by decide),
      inc _ _ (by decide) (by decide), inc _ _ (by decide) (by decide)⟩, ?_, ?_⟩
  · intro P _ _ m x
    exact (Subsingleton.elim x m).le
  · intro H
    constructor
    · intro h
      rcases v4_subgroups H with e | e | e | e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (Or.inl e))
      · exact Or.inr (Or.inr (Or.inr e))
      · exact absurd e h
    · rintro (rfl | rfl | rfl | rfl)
      · intro h
        have : va ∈ (⊥ : Subgroup V4) := h ▸ Subgroup.mem_top va
        rw [Subgroup.mem_bot] at this; revert this; decide
      all_goals exact proper _
  · intro H h
    have card2 : ∀ x : V4, x ≠ 1 → Nat.card (Subgroup.zpowers x) = 2 := fun x hx => by
      rw [Nat.card_zpowers, orderOf_eq_prime (p := 2) (by rw [pow_two, v4_sq]) hx]
    rcases v4_subgroups H with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl Subgroup.card_bot
    · exact Or.inr (card2 _ (by decide))
    · exact Or.inr (card2 _ (by decide))
    · exact Or.inr (card2 _ (by decide))
    · exact absurd rfl h
  · intro G _ _ hG M K hM hK hKM
    obtain ⟨N, hKN, hN⟩ := Finite.exists_le_maximal (p := fun H : Subgroup G => H ≠ ⊤) hK
    have hne : M ≠ N := fun h => hKM (h ▸ hKN)
    have : IsKleinFour G := klein_of_two_maximal hG _ M N hM hN hne
    have : IsKleinFour V4 := ⟨by rw [Nat.card_eq_fintype_card]; rfl, by
      exact (Monoid.exponent_eq_prime_iff Nat.prime_two).mpr fun g hg =>
        orderOf_eq_prime (by rw [pow_two, v4_sq]) hg⟩
    exact ⟨IsKleinFour.card_four, IsKleinFour.nonempty_mulEquiv⟩
  · intro h
    exact np (h Two .p mp)

/-! ### A maximal normal subgroup need not be maximal -/

lemma prime_card_of_trivial_lattice {Q : Type*} [Group Q] [Nontrivial Q]
    (h : ∀ H : Subgroup Q, H = ⊥ ∨ H = ⊤) : (Nat.card Q).Prime := by
  have : IsSimpleOrder (Subgroup Q) := ⟨h⟩
  obtain ⟨g, hg⟩ := exists_ne (1 : Q)
  have gen : Subgroup.zpowers g = ⊤ := (h _).resolve_left (by simpa using hg)
  have : IsCyclic Q := ⟨⟨g, fun x => by
    change x ∈ Subgroup.zpowers g
    rw [gen]; exact Subgroup.mem_top x⟩⟩
  let _ : CommGroup Q := IsCyclic.commGroup
  have : IsSimpleGroup Q := ⟨fun H _ => h H⟩
  exact IsSimpleGroup.prime_card

lemma coatom_iff_index_prime {G : Type*} [Group G] (N : Subgroup G) [N.Normal] (hN : N ≠ ⊤) :
    IsCoatom N ↔ N.index.Prime := by
  constructor
  · intro hc
    have : Nontrivial (G ⧸ N) := QuotientGroup.nontrivial_iff.mpr hN
    have : ∀ H : Subgroup (G ⧸ N), H = ⊥ ∨ H = ⊤ := by
      intro H
      have le : N ≤ H.comap (QuotientGroup.mk' N) := by
        intro x hx
        rw [Subgroup.mem_comap]
        have : (QuotientGroup.mk' N) x = 1 := (QuotientGroup.eq_one_iff x).mpr hx
        rw [this]; exact one_mem _
      have surj := QuotientGroup.mk'_surjective N
      have back := Subgroup.map_comap_eq_self_of_surjective surj H
      rcases hc.le_iff.mp le with h | h
      · right; rw [← back, h, Subgroup.map_top_of_surjective _ surj]
      · left; rw [← back, h, QuotientGroup.map_mk'_self]
    exact prime_card_of_trivial_lattice this
  · exact Subgroup.isCoatom_of_index_prime

/-- grp.order.false-maximal-normal-is-maximal.witness -/
theorem maximal_normal_not_maximal :
    let A5 := alternatingGroup (Fin 5)
    (IsSimpleGroup A5) ∧
    (∀ K : Subgroup A5, K.Normal → ⊥ < K → K = ⊤) ∧
    ¬ IsCoatom (⊥ : Subgroup A5) ∧
    (∃ g : A5, (g : Equiv.Perm (Fin 5)) = Equiv.swap 0 1 * Equiv.swap 1 2 ∧
      ⊥ < Subgroup.zpowers g ∧ Subgroup.zpowers g < ⊤) ∧
    (∀ K : Subgroup A5, K ≠ ⊥ → K ≠ ⊤ → ¬ K.Normal) ∧
    (∀ (G : Type*) [Group G] (N : Subgroup G) [N.Normal], N ≠ ⊤ →
      (∀ K : Subgroup G, K.Normal → N < K → K = ⊤) →
      IsSimpleGroup (G ⧸ N) ∧ (IsCoatom N ↔ (N.index).Prime) ∧
      (¬ (N.index).Prime → ¬ ∀ a b : G ⧸ N, a * b = b * a)) ∧
    ¬ ∀ (G : Type) [Group G] (N : Subgroup G), N.Normal → N ≠ ⊤ →
      (∀ K : Subgroup G, K.Normal → N < K → K = ⊤) → IsCoatom N := by
  intro A5
  have simple : IsSimpleGroup A5 := alternatingGroup.isSimpleGroup (by simp)
  have normal : ∀ K : Subgroup A5, K.Normal → ⊥ < K → K = ⊤ := fun K hK h =>
    (hK.eq_bot_or_eq_top).resolve_left h.ne'
  have card : Nat.card A5 = 60 := by
    rw [Nat.card_eq_fintype_card]; rfl
  let g : A5 := ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by
    rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
  have hg1 : g ≠ 1 := by
    intro h
    have := congrArg (fun x : A5 => (x : Equiv.Perm (Fin 5))) h
    revert this; decide
  have hg3 : g ^ 3 = 1 := by
    apply Subtype.ext
    change (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 5)) ^ 3 = 1
    decide
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have ord : Nat.card (Subgroup.zpowers g) = 3 := by
    rw [Nat.card_zpowers, orderOf_eq_prime hg3 hg1]
  have bot_lt : ⊥ < Subgroup.zpowers g := by
    rw [bot_lt_iff_ne_bot, Ne, Subgroup.zpowers_eq_bot]; exact hg1
  have lt_top : Subgroup.zpowers g < ⊤ := by
    rw [lt_top_iff_ne_top]; intro h
    rw [h, Subgroup.card_top, card] at ord
    omega
  have notco : ¬ IsCoatom (⊥ : Subgroup A5) := fun h => lt_top.ne (h.2 _ bot_lt)
  refine ⟨simple, normal, notco, ⟨g, rfl, bot_lt, lt_top⟩, ?_, ?_, ?_⟩
  · intro K h1 h2 hn
    exact h2 (normal K hn (bot_lt_iff_ne_bot.mpr h1))
  · intro G _ N _ hN hmax
    have nt : Nontrivial (G ⧸ N) := QuotientGroup.nontrivial_iff.mpr hN
    have surj := QuotientGroup.mk'_surjective N
    have simp : IsSimpleGroup (G ⧸ N) := by
      refine ⟨fun H hH => ?_⟩
      have le : N ≤ H.comap (QuotientGroup.mk' N) := by
        intro x hx
        rw [Subgroup.mem_comap]
        have : (QuotientGroup.mk' N) x = 1 := (QuotientGroup.eq_one_iff x).mpr hx
        rw [this]; exact one_mem _
      have back := Subgroup.map_comap_eq_self_of_surjective surj H
      rcases le.eq_or_lt with h | h
      · left; rw [← back, ← h, QuotientGroup.map_mk'_self]
      · right
        have := hmax _ (hH.comap _) h
        rw [← back, this, Subgroup.map_top_of_surjective _ surj]
    refine ⟨simp, coatom_iff_index_prime N hN, fun hnp hab => hnp ?_⟩
    let _ : CommGroup (G ⧸ N) := { (inferInstance : Group (G ⧸ N)) with mul_comm := hab }
    exact IsSimpleGroup.prime_card (α := G ⧸ N)
  · intro h
    exact notco (h A5 ⊥ inferInstance (bot_lt.trans lt_top).ne normal)

/-! ### Meets do not give a lattice -/

inductive M3 | z | a | b
  deriving DecidableEq, Fintype

def M3.le (x y : M3) : Prop := x = y ∨ x = .z

instance : DecidableRel M3.le := fun x y => by unfold M3.le; infer_instance

instance : PartialOrder M3 where
  le := M3.le
  le_refl _ := Or.inl rfl
  le_trans := by
    have h : ∀ x y z : M3, M3.le x y → M3.le y z → M3.le x z := by decide
    exact h
  le_antisymm := by
    have h : ∀ x y : M3, M3.le x y → M3.le y x → x = y := by decide
    exact h

lemma join_of_top {P : Type*} [PartialOrder P] [Finite P]
    (meets : ∀ x y : P, ∃ m, IsGLB {x, y} m) (t : P) (ht : IsTop t) (x y : P) :
    ∃ j, IsLUB {x, y} j := by
  have fin : ∀ s : Set P, s.Finite → s.Nonempty → ∃ m, IsGLB s m := by
    intro s hs
    induction s, hs using Set.Finite.induction_on with
    | empty => exact fun h => absurd h Set.not_nonempty_empty
    | @insert a s _ _ ih =>
      intro _
      rcases s.eq_empty_or_nonempty with h | h
      · subst h
        exact ⟨a, by simp [isGLB_singleton]⟩
      · obtain ⟨m, hm⟩ := ih h
        obtain ⟨n, hn⟩ := meets a m
        refine ⟨n, ?_, ?_⟩
        · rintro z (rfl | hz)
          · exact hn.1 (Or.inl rfl)
          · exact (hn.1 (Or.inr rfl)).trans (hm.1 hz)
        · intro l hl
          refine hn.2 ?_
          rintro z (rfl | rfl)
          · exact hl (Or.inl rfl)
          · exact hm.2 fun w hw => hl (Or.inr hw)
  obtain ⟨j, hj⟩ := fin (upperBounds {x, y}) (Set.toFinite _) ⟨t, fun z _ => ht z⟩
  refine ⟨j, fun z hz => hj.2 fun u hu => hu hz, fun u hu => hj.1 hu⟩

/-- grp.order.false-meets-suffice.witness -/
theorem meets_do_not_suffice :
    (M3.z < M3.a ∧ M3.z < M3.b ∧ ¬ M3.a ≤ M3.b ∧ ¬ M3.b ≤ M3.a) ∧
    (∀ x y : M3, ∃ m, IsGLB {x, y} m) ∧
    (¬ ∃ u : M3, M3.a ≤ u ∧ M3.b ≤ u) ∧
    (∀ (P : Type*) [PartialOrder P] (t : P), IsGLB (∅ : Set P) t ↔ IsTop t) ∧
    (∀ (P : Type*) [PartialOrder P] [Finite P] [Nonempty P],
      (∀ x y : P, ∃ m, IsGLB {x, y} m) →
      ((∀ x y : P, ∃ j, IsLUB {x, y} j) ↔ ∃ t : P, IsTop t)) ∧
    ¬ ∀ (P : Type) [PartialOrder P] [Finite P], (∀ x y : P, ∃ m, IsGLB {x, y} m) →
      ∀ x y : P, ∃ j, IsLUB {x, y} j := by
  have meets : ∀ x y : M3, ∃ m, IsGLB {x, y} m := by
    intro x y
    have h : ∀ x y : M3, ∃ m, (M3.le m x ∧ M3.le m y) ∧
        ∀ l, M3.le l x → M3.le l y → M3.le l m := by decide
    obtain ⟨m, ⟨h1, h2⟩, h3⟩ := h x y
    refine ⟨m, ?_, ?_⟩
    · rintro z (rfl | rfl)
      exacts [h1, h2]
    · intro l hl
      exact h3 l (hl (Or.inl rfl)) (hl (Or.inr rfl))
  have noub : ¬ ∃ u : M3, M3.a ≤ u ∧ M3.b ≤ u := by
    change ¬ ∃ u : M3, M3.le .a u ∧ M3.le .b u
    decide
  refine ⟨?_, meets, noub, ?_, ?_, ?_⟩
  · simp only [lt_iff_le_not_ge]
    change ((M3.le .z .a ∧ ¬ M3.le .a .z) ∧ (M3.le .z .b ∧ ¬ M3.le .b .z) ∧
      ¬ M3.le .a .b ∧ ¬ M3.le .b .a)
    decide
  · intro P _ t
    simp [IsGLB, IsGreatest, IsTop, upperBounds]
  · intro P _ _ _ hm
    constructor
    · intro hj
      obtain ⟨t, _, ht⟩ := Set.Finite.exists_maximal (s := (Set.univ : Set P)) (Set.toFinite _)
        Set.univ_nonempty
      refine ⟨t, fun x => ?_⟩
      obtain ⟨j, h⟩ := hj t x
      exact (h.1 (Or.inr rfl)).trans (ht (Set.mem_univ j) (h.1 (Or.inl rfl)))
    · rintro ⟨t, ht⟩ x y
      exact join_of_top hm t ht x y
  · intro h
    obtain ⟨j, hj⟩ := h M3 meets .a .b
    exact noub ⟨j, hj.1 (Or.inl rfl), hj.1 (Or.inr rfl)⟩

/-! ### Minimal generating sets -/

abbrev QZ := ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)

def Pr : AddSubgroup QZ where
  carrier := {x | ∃ k : ℕ, (2 ^ k : ℕ) • x = 0}
  zero_mem' := ⟨0, smul_zero _⟩
  add_mem' := by
    rintro x y ⟨k, hk⟩ ⟨l, hl⟩
    refine ⟨k + l, ?_⟩
    rw [smul_add, pow_add]
    nth_rw 1 [mul_comm]
    rw [mul_smul, hk, mul_smul, hl, smul_zero, smul_zero, add_zero]
  neg_mem' := by
    rintro x ⟨k, hk⟩
    exact ⟨k, by rw [smul_neg, hk, neg_zero]⟩

abbrev mk (q : ℚ) : QZ := (q : QZ)

lemma mk_eq_zero (q : ℚ) : mk q = 0 ↔ ∃ z : ℤ, (z : ℚ) = q := by
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
  simp

lemma nsmul_mk (n : ℕ) (q : ℚ) : n • mk q = mk (n * q) := by
  rw [← nsmul_eq_mul]; rfl
lemma zsmul_mk (n : ℤ) (q : ℚ) : n • mk q = mk (n * q) := by
  rw [← zsmul_eq_mul]; rfl

lemma rep {x : QZ} {j : ℕ} (h : (2 ^ j : ℕ) • x = 0) : ∃ a : ℤ, x = mk (a / 2 ^ j) := by
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective x
  change (2 ^ j : ℕ) • mk q = 0 at h
  rw [nsmul_mk, mk_eq_zero] at h
  obtain ⟨z, hz⟩ := h
  refine ⟨z, ?_⟩
  change mk q = _
  congr 1
  push_cast at hz
  rw [hz]; field_simp

lemma order_gen (m n : ℕ) : (2 ^ m : ℕ) • mk (1 / 2 ^ n) = 0 ↔ n ≤ m := by
  rw [nsmul_mk, mk_eq_zero]
  constructor
  · rintro ⟨z, hz⟩
    by_contra h
    push_cast at hz
    have h2 : (2 : ℚ) ^ m < 2 ^ n := pow_lt_pow_right₀ (by norm_num) (by omega)
    have p : (0 : ℚ) < 2 ^ m * (1 / 2 ^ n) := by positivity
    have l : (2 : ℚ) ^ m * (1 / 2 ^ n) < 1 := by
      rw [mul_one_div, div_lt_one (by positivity)]; exact h2
    rw [← hz] at p l
    have p' : 0 < z := by exact_mod_cast p
    have l' : z < 1 := by exact_mod_cast l
    omega
  · intro h
    refine ⟨2 ^ (m - n), ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    push_cast
    rw [Nat.add_sub_cancel_left, pow_add]
    field_simp

/-- An element of order exactly `2 ^ (j+1)` generates everything killed by `2 ^ (j+1)`. -/
lemma gen_mem {x y : QZ} {j m : ℕ} (hx : (2 ^ (j + 1) : ℕ) • x = 0) (hx' : (2 ^ j : ℕ) • x ≠ 0)
    (hy : (2 ^ m : ℕ) • y = 0) (hm : m ≤ j + 1) : y ∈ AddSubgroup.zmultiples x := by
  obtain ⟨a, rfl⟩ := rep hx
  have odd : ¬ (2 : ℤ) ∣ a := by
    rintro ⟨c, rfl⟩
    apply hx'
    rw [nsmul_mk, mk_eq_zero]
    refine ⟨c, ?_⟩
    push_cast
    rw [pow_succ]; field_simp
  have cop : IsCoprime a (2 ^ (j + 1)) :=
    (((Int.prime_two.coprime_iff_not_dvd).mpr odd).symm).pow_right
  obtain ⟨u, v, huv⟩ := cop
  have g : u • mk ((a : ℚ) / 2 ^ (j + 1)) = mk (1 / 2 ^ (j + 1)) := by
    have e : (u : ℚ) * (a / 2 ^ (j + 1)) = 1 / 2 ^ (j + 1) - v := by
      have : (u : ℚ) * a + v * 2 ^ (j + 1) = 1 := by exact_mod_cast huv
      have h2 : (2 : ℚ) ^ (j + 1) ≠ 0 := by positivity
      field_simp
      linear_combination this
    have v0 : mk (v : ℚ) = 0 := (mk_eq_zero _).mpr ⟨v, rfl⟩
    rw [zsmul_mk, e]
    change mk (1 / 2 ^ (j + 1)) - mk (v : ℚ) = _
    rw [v0, sub_zero]
  obtain ⟨b, rfl⟩ := rep hy
  have : mk ((b : ℚ) / 2 ^ m) = (b * 2 ^ (j + 1 - m) : ℤ) • mk (1 / 2 ^ (j + 1)) := by
    rw [zsmul_mk]
    congr 1
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hm
    rw [hk, Nat.add_sub_cancel_left, pow_add]
    push_cast
    field_simp
  rw [this, ← g, smul_smul]
  exact AddSubgroup.zsmul_mem_zmultiples _ _

lemma kill_mono {x : QZ} {a b : ℕ} (h : a ≤ b) (hx : (2 ^ a : ℕ) • x = 0) : (2 ^ b : ℕ) • x = 0 := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add, mul_comm, mul_smul, hx, smul_zero]

lemma exists_exact {x : QZ} {m : ℕ} (hx : (2 ^ m : ℕ) • x ≠ 0) (hk : ∃ k : ℕ, (2 ^ k : ℕ) • x = 0) :
    ∃ j, m ≤ j ∧ (2 ^ (j + 1) : ℕ) • x = 0 ∧ (2 ^ j : ℕ) • x ≠ 0 := by
  classical
  have h := Nat.find_spec hk
  have gt : m < Nat.find hk := by
    by_contra c
    exact hx (kill_mono (by omega) h)
  refine ⟨Nat.find hk - 1, by omega, ?_, Nat.find_min hk (by omega)⟩
  rwa [show Nat.find hk - 1 + 1 = Nat.find hk by omega]

lemma proper_join (K : AddSubgroup Pr) (hK : K ≠ ⊤) (s : Pr) :
    K ⊔ AddSubgroup.zmultiples s ≠ ⊤ := by
  obtain ⟨y, hy⟩ : ∃ y, y ∉ K := by
    by_contra h
    push Not at h
    exact hK ((AddSubgroup.eq_top_iff' K).mpr h)
  obtain ⟨m, hm⟩ := y.2
  obtain ⟨l, hl⟩ := s.2
  have bound : ∀ x ∈ K, (2 ^ m : ℕ) • (x : QZ) = 0 := by
    intro x hx
    by_contra c
    obtain ⟨j, hj, h1, h2⟩ := exists_exact c x.2
    have := gen_mem h1 h2 hm (by omega)
    obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.mp this
    apply hy
    have : y = z • x := Subtype.ext (by simpa using hz.symm)
    rw [this]; exact K.zsmul_mem hx z
  intro htop
  have all : ∀ w ∈ K ⊔ AddSubgroup.zmultiples s, (2 ^ (m + l) : ℕ) • (w : QZ) = 0 := by
    intro w hw
    obtain ⟨u, hu, v, hv, rfl⟩ := AddSubgroup.mem_sup.mp hw
    obtain ⟨z, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hv
    push_cast
    rw [smul_add, kill_mono (Nat.le_add_right m l) (bound u hu), zero_add, smul_comm,
      kill_mono (Nat.le_add_left l m) hl, smul_zero]
  have mem : mk (1 / 2 ^ (m + l + 1)) ∈ Pr := ⟨m + l + 1, (order_gen _ _).mpr le_rfl⟩
  have := all ⟨_, mem⟩ (htop ▸ AddSubgroup.mem_top _)
  have := (order_gen _ _).mp this
  omega

lemma Pr_nontrivial : (⊥ : AddSubgroup Pr) ≠ ⊤ := by
  intro h
  have mem : mk (1 / 2 ^ 1) ∈ Pr := ⟨1, (order_gen _ _).mpr le_rfl⟩
  have : (⟨_, mem⟩ : Pr) ∈ (⊥ : AddSubgroup Pr) := h ▸ AddSubgroup.mem_top _
  rw [AddSubgroup.mem_bot] at this
  have e : mk (1 / 2 ^ 1) = 0 := congrArg Subtype.val this
  have : (2 ^ 0 : ℕ) • mk (1 / 2 ^ 1) = 0 := by rw [e, smul_zero]
  have := (order_gen _ _).mp this
  omega

lemma removable (S : Set Pr) (hS : AddSubgroup.closure S = ⊤) (s : Pr) :
    AddSubgroup.closure (S \ {s}) = ⊤ := by
  by_contra h
  apply proper_join _ h s
  rw [eq_top_iff, ← hS, AddSubgroup.closure_le]
  intro x hx
  by_cases e : x = s
  · exact AddSubgroup.mem_sup_right (e ▸ AddSubgroup.mem_zmultiples s)
  · exact AddSubgroup.mem_sup_left (AddSubgroup.subset_closure ⟨hx, e⟩)

lemma int_one {S : Set ℤ} (h : (1 : ℤ) ∈ AddSubgroup.closure S) : AddSubgroup.closure S = ⊤ := by
  rw [eq_top_iff]; intro x _
  have := AddSubgroup.zsmul_mem _ h x
  simpa using this

/-- grp.order.false-minimal-generating-set.witness -/
theorem no_minimal_generating_set :
    (let S : ℕ → Set ℤ := fun n => {k : ℤ | (n : ℤ) ≤ k}
     IsChain (fun s t : Set ℤ => t ⊆ s) (Set.range S) ∧
     (∀ n, AddSubgroup.closure (S n) = ⊤) ∧ (⋂ n, S n) = ∅ ∧
     AddSubgroup.closure (⋂ n, S n) = ⊥) ∧
    (AddSubgroup.closure ({1} : Set ℤ) = ⊤ ∧
      (∀ T : Set ℤ, T ⊂ {1} → AddSubgroup.closure T ≠ ⊤)) ∧
    (AddSubgroup.closure ({2, 3} : Set ℤ) = ⊤ ∧
      (∀ T : Set ℤ, T ⊂ {2, 3} → AddSubgroup.closure T ≠ ⊤)) ∧
    (∀ S : Set Pr, AddSubgroup.closure S = ⊤ → S.Nonempty ∧
      (∀ s ∈ S, AddSubgroup.closure (S \ {s}) = ⊤) ∧
      ¬ ∀ T : Set Pr, T ⊂ S → AddSubgroup.closure T ≠ ⊤) ∧
    ¬ ∀ (G : Type) [Group G] (S : Set G), Subgroup.closure S = ⊤ →
      ∃ T ⊆ S, Subgroup.closure T = ⊤ ∧ ∀ U : Set G, U ⊂ T → Subgroup.closure U ≠ ⊤ := by
  have nonempty : ∀ S : Set Pr, AddSubgroup.closure S = ⊤ → S.Nonempty := by
    intro S hS
    rcases S.eq_empty_or_nonempty with h | h
    · rw [h, AddSubgroup.closure_empty] at hS
      exact absurd hS Pr_nontrivial
    · exact h
  have nomin : ∀ S : Set Pr, AddSubgroup.closure S = ⊤ →
      ¬ ∀ T : Set Pr, T ⊂ S → AddSubgroup.closure T ≠ ⊤ := by
    intro S hS h
    obtain ⟨s, hs⟩ := nonempty S hS
    refine h (S \ {s}) ⟨Set.sdiff_subset, fun c => ?_⟩ (removable S hS s)
    exact (c hs).2 rfl
  refine ⟨?_, ?_, ?_, fun S hS => ⟨nonempty S hS, fun s _ => removable S hS s, nomin S hS⟩, ?_⟩
  · intro S
    have empty : (⋂ n, S n) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro k hk
      have := Set.mem_iInter.mp hk (k.toNat + 1)
      simp only [S, Set.mem_ofPred_eq] at this
      omega
    refine ⟨?_, fun n => int_one ?_, empty, by rw [empty, AddSubgroup.closure_empty]⟩
    · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ _
      rcases le_total m n with h | h
      · left; intro k hk
        simp only [S, Set.mem_ofPred_eq] at hk ⊢; omega
      · right; intro k hk
        simp only [S, Set.mem_ofPred_eq] at hk ⊢; omega
    · have a : ((n : ℤ) + 1) ∈ S n := by simp [S]
      have b : (n : ℤ) ∈ S n := by simp [S]
      have := sub_mem (AddSubgroup.subset_closure a) (AddSubgroup.subset_closure b)
      simpa using this
  · refine ⟨int_one (AddSubgroup.subset_closure rfl), fun T hT h => ?_⟩
    rw [Set.ssubset_singleton_iff] at hT
    rw [hT, AddSubgroup.closure_empty] at h
    have : (1 : ℤ) ∈ (⊥ : AddSubgroup ℤ) := h ▸ AddSubgroup.mem_top _
    simp at this
  · refine ⟨int_one ?_, fun T hT h => ?_⟩
    · have := sub_mem (AddSubgroup.subset_closure (show (3 : ℤ) ∈ ({2, 3} : Set ℤ) by simp))
        (AddSubgroup.subset_closure (show (2 : ℤ) ∈ ({2, 3} : Set ℤ) by simp))
      simpa using this
    · have one : ∀ d : ℤ, T ⊆ {d} → d = 2 ∨ d = 3 → False := by
        intro d hd h23
        have : AddSubgroup.closure T ≤ AddSubgroup.zmultiples d := by
          rw [AddSubgroup.closure_le]
          intro x hx
          rw [Set.mem_singleton_iff.mp (hd hx)]
          exact AddSubgroup.mem_zmultiples d
        rw [h] at this
        have := Int.mem_zmultiples_iff.mp (this (AddSubgroup.mem_top 1))
        rcases h23 with rfl | rfl <;> omega
      obtain ⟨x, hx, hxT⟩ := Set.exists_of_ssubset hT
      rcases hx with rfl | rfl
      · refine one 3 (fun y hy => ?_) (Or.inr rfl)
        rcases hT.1 hy with rfl | h'
        exacts [absurd hy hxT, h']
      · refine one 2 (fun y hy => ?_) (Or.inl rfl)
        rcases hT.1 hy with h' | rfl
        exacts [h', absurd hy hxT]
  · intro h
    obtain ⟨T, _, hT, hmin⟩ := h (Multiplicative Pr) Set.univ Subgroup.closure_univ
    have conv : ∀ U : Set (Multiplicative Pr), Subgroup.closure U = ⊤ ↔
        AddSubgroup.closure (Multiplicative.ofAdd ⁻¹' U) = ⊤ := by
      intro U
      rw [← AddSubgroup.toSubgroup.injective.eq_iff, AddSubgroup.toSubgroup_closure, map_top]
      rfl
    refine nomin _ ((conv T).mp hT) fun U hU c => ?_
    refine hmin (Multiplicative.toAdd ⁻¹' U) ?_ ((conv _).mpr c)
    exact hU

/-! ### A modular subgroup lattice without permutability -/

lemma modular_of {G : Type*} [Group G]
    (h : ∀ H K : Subgroup G, H.Normal ∨ K.Normal ∨ H ≤ K ∨ K ≤ H ∨ (IsCoatom H ∧ IsCoatom K)) :
    IsModularLattice (Subgroup G) := by
  refine ⟨fun {H} K {L} hHL => ?_⟩
  have norm : H.Normal ∨ K.Normal → (H ⊔ K) ⊓ L ≤ H ⊔ (K ⊓ L) := by
    intro hn x hx
    obtain ⟨hx1, hx2⟩ := hx
    have : x ∈ (H : Set G) * (K : Set G) := by
      rcases hn with _ | _
      · rw [← Subgroup.normal_mul]; exact hx1
      · rw [← Subgroup.mul_normal]; exact hx1
    obtain ⟨u, hu, v, hv, rfl⟩ := Set.mem_mul.mp this
    have : v ∈ L := by
      have := mul_mem (inv_mem (hHL hu)) hx2
      simpa using this
    exact mul_mem (Subgroup.mem_sup_left hu) (Subgroup.mem_sup_right ⟨hv, this⟩)
  rcases h H K with hn | hn | hle | hle | ⟨cH, cK⟩
  · exact norm (Or.inl hn)
  · exact norm (Or.inr hn)
  · rw [sup_eq_right.mpr hle]
    exact le_sup_right
  · rw [sup_eq_left.mpr hle]
    exact inf_le_left.trans le_sup_left
  · by_cases hKH : K ≤ H
    · rw [sup_eq_left.mpr hKH]
      exact inf_le_left.trans le_sup_left
    have top : H ⊔ K = ⊤ := by
      refine cH.2 _ (lt_of_le_not_ge le_sup_left fun c => ?_)
      have hKH' : K ≤ H := le_sup_right.trans c
      exact hKH hKH'
    rcases cH.le_iff.mp hHL with rfl | rfl
    · rw [inf_top_eq, inf_top_eq]
    · exact inf_le_right.trans le_sup_left

abbrev S3 := Equiv.Perm (Fin 3)

lemma card_S3 : Nat.card S3 = 6 := by
  rw [Nat.card_eq_fintype_card]; rfl

lemma S3_cond (H : Subgroup S3) : H.Normal ∨ IsCoatom H := by
  have hd := Subgroup.card_subgroup_dvd_card H
  rw [card_S3] at hd
  have : Nat.card H = 1 ∨ Nat.card H = 2 ∨ Nat.card H = 3 ∨ Nat.card H = 6 := by
    have key : ∀ n < 7, n ∣ 6 → n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 6 := by decide
    exact key _ (by have := Nat.le_of_dvd (by norm_num) hd; omega) hd
  have idx := H.card_mul_index
  rw [card_S3] at idx
  rcases this with h | h | h | h
  · left; rw [Subgroup.eq_bot_of_card_eq H h]; infer_instance
  · right
    rw [h] at idx
    have : H.index = 3 := by omega
    exact Subgroup.isCoatom_of_index_prime (by rw [this]; exact Nat.prime_three)
  · left
    rw [h] at idx
    exact Subgroup.normal_of_index_eq_two (by omega)
  · left; rw [Subgroup.eq_top_of_card_eq H (h.trans card_S3.symm)]; infer_instance

lemma card_lt_of {G : Type*} [Group G] [Finite G] {H K : Subgroup G} (h : H < K) :
    Nat.card H ∣ Nat.card K ∧ Nat.card H < Nat.card K := by
  refine ⟨Subgroup.card_dvd_of_le h.le, lt_of_le_of_ne (Subgroup.card_le_of_le h.le) fun e => ?_⟩
  exact h.ne (Subgroup.eq_of_le_of_card_ge h.le e.ge)

lemma S3_no_four (H1 H2 H3 H4 : Subgroup S3) (a : H1 < H2) (b : H2 < H3) (c : H3 < H4) : False := by
  have x := card_lt_of a
  have y := card_lt_of b
  have z := card_lt_of c
  have w := Subgroup.card_subgroup_dvd_card H4
  rw [card_S3] at w
  have key : ∀ a b c d : Fin 7, d.val ∣ 6 → c.val ∣ d.val → c.val < d.val → b.val ∣ c.val →
      b.val < c.val → a.val ∣ b.val → a.val < b.val → False := by decide
  have l4 := Nat.le_of_dvd (by norm_num) w
  have z2 := z.2
  have y2 := y.2
  have x2 := x.2
  exact key ⟨Nat.card H1, by omega⟩ ⟨Nat.card H2, by omega⟩ ⟨Nat.card H3, by omega⟩
    ⟨Nat.card H4, by omega⟩ w z.1 z.2 y.1 y.2 x.1 x.2

lemma mem_zpowers_small {G : Type*} [Group G] {x y : G} (n : ℕ) (hn : 0 < n) (h : x ^ n = 1) :
    y ∈ Subgroup.zpowers x ↔ ∃ k < n, x ^ k = y := by
  constructor
  · rintro ⟨k, rfl⟩
    have e : x ^ k = x ^ (k % (n : ℤ)) := zpow_eq_zpow_emod' k h
    have p : 0 ≤ k % (n : ℤ) := Int.emod_nonneg _ (by omega)
    have q : k % (n : ℤ) < n := Int.emod_lt_of_pos _ (by omega)
    refine ⟨(k % (n : ℤ)).toNat, by omega, ?_⟩
    change _ = x ^ k
    rw [e, ← zpow_natCast, Int.toNat_of_nonneg p]
  · rintro ⟨k, _, rfl⟩
    exact Subgroup.npow_mem_zpowers _ _

def s12 : S3 := Equiv.swap 0 1
def s13 : S3 := Equiv.swap 0 2

lemma prod_eq (s t : S3) (hs : s * s = 1) (ht : t * t = 1) :
    (Subgroup.zpowers s : Set S3) * (Subgroup.zpowers t : Set S3) = {1, s, t, s * t} := by
  ext x
  simp only [Set.mem_mul, SetLike.mem_coe, mem_zpowers_two hs, mem_zpowers_two ht,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨u, (rfl | rfl), v, (rfl | rfl), rfl⟩ <;> simp
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨1, Or.inl rfl, 1, Or.inl rfl, one_mul _⟩
    · exact ⟨_, Or.inr rfl, 1, Or.inl rfl, mul_one _⟩
    · exact ⟨1, Or.inl rfl, _, Or.inr rfl, one_mul _⟩
    · exact ⟨_, Or.inr rfl, _, Or.inr rfl, rfl⟩

abbrev Dic3 := QuaternionGroup 3

lemma card_Dic3 : Nat.card Dic3 = 12 := by
  rw [Nat.card_eq_fintype_card, QuaternionGroup.card]

lemma Dic3_cond (H : Subgroup Dic3) : H.Normal ∨ IsCoatom H := by
  have hd := Subgroup.card_subgroup_dvd_card H
  rw [card_Dic3] at hd
  have : Nat.card H = 1 ∨ Nat.card H = 2 ∨ Nat.card H = 3 ∨ Nat.card H = 4 ∨ Nat.card H = 6 ∨
      Nat.card H = 12 := by
    have key : ∀ n < 13, n ∣ 12 → n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6 ∨ n = 12 := by decide
    exact key _ (by have := Nat.le_of_dvd (by norm_num) hd; omega) hd
  have idx := H.card_mul_index
  rw [card_Dic3] at idx
  have pw : ∀ x ∈ H, x ^ Nat.card H = (1 : Dic3) := fun x hx => by
    have : (⟨x, hx⟩ : H) ^ Nat.card H = 1 := pow_card_eq_one'
    exact congrArg Subtype.val this
  rcases this with h | h | h | h | h | h
  · left; rw [Subgroup.eq_bot_of_card_eq H h]; infer_instance
  · left
    refine ⟨fun x hx g => ?_⟩
    have key : ∀ x g : Dic3, x ^ 2 = 1 → g * x * g⁻¹ = x := by decide
    rw [key x g (by have t := pw x hx; rw [h] at t; exact t)]; exact hx
  · left
    refine ⟨fun x hx g => ?_⟩
    have key : ∀ x g : Dic3, x ^ 3 = 1 → g * x * g⁻¹ = x ∨ g * x * g⁻¹ = x⁻¹ := by decide
    rcases key x g (by have t := pw x hx; rw [h] at t; exact t) with e | e <;> rw [e]
    exacts [hx, inv_mem hx]
  · right
    rw [h] at idx
    have : H.index = 3 := by omega
    exact Subgroup.isCoatom_of_index_prime (by rw [this]; exact Nat.prime_three)
  · left
    rw [h] at idx
    exact Subgroup.normal_of_index_eq_two (by omega)
  · left; rw [Subgroup.eq_top_of_card_eq H (h.trans card_Dic3.symm)]; infer_instance

lemma modular_of_cond {G : Type*} [Group G] (h : ∀ H : Subgroup G, H.Normal ∨ IsCoatom H) :
    IsModularLattice (Subgroup G) := by
  refine modular_of fun H K => ?_
  rcases h H with a | a
  · exact Or.inl a
  rcases h K with b | b
  · exact Or.inr (Or.inl b)
  exact Or.inr (Or.inr (Or.inr (Or.inr ⟨a, b⟩)))

/-- grp.order.false-modular-means-permutable.witness -/
theorem modular_not_permutable :
    (∀ H1 H2 H3 H4 : Subgroup S3, H1 < H2 → H2 < H3 → H3 < H4 → False) ∧
    (∀ H L : Subgroup S3, H ≤ L → H = L ∨ H = ⊥ ∨ L = ⊤) ∧
    IsModularLattice (Subgroup S3) ∧
    ((Subgroup.zpowers s12 : Set S3) * (Subgroup.zpowers s13 : Set S3) = {1, s12, s13, s12 * s13}) ∧
    Set.ncard ((Subgroup.zpowers s12 : Set S3) * (Subgroup.zpowers s13 : Set S3)) = 4 ∧
    ¬ (4 ∣ Nat.card S3) ∧
    (¬ ∃ H : Subgroup S3, (H : Set S3) =
      (Subgroup.zpowers s12 : Set S3) * (Subgroup.zpowers s13 : Set S3)) ∧
    (Subgroup.zpowers s12 : Set S3) * (Subgroup.zpowers s13 : Set S3) ≠
      (Subgroup.zpowers s13 : Set S3) * (Subgroup.zpowers s12 : Set S3) ∧
    (IsModularLattice (Subgroup Dic3) ∧ ∃ H K : Subgroup Dic3,
      (H : Set Dic3) * (K : Set Dic3) ≠ (K : Set Dic3) * (H : Set Dic3)) ∧
    ¬ ∀ (G : Type) [Group G], IsModularLattice (Subgroup G) → ∀ H K : Subgroup G,
      (H : Set G) * (K : Set G) = (K : Set G) * (H : Set G) := by
  have h12 : s12 * s12 = 1 := by decide
  have h13 : s13 * s13 = 1 := by decide
  have e := prod_eq s12 s13 h12 h13
  have e' := prod_eq s13 s12 h13 h12
  have card4 : Set.ncard ({1, s12, s13, s12 * s13} : Set S3) = 4 := by
    rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_pair]
    · decide
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]; decide
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]; decide
  have ndvd : ¬ (4 ∣ Nat.card S3) := by rw [card_S3]; decide
  have ne : (Subgroup.zpowers s12 : Set S3) * (Subgroup.zpowers s13 : Set S3) ≠
      (Subgroup.zpowers s13 : Set S3) * (Subgroup.zpowers s12 : Set S3) := by
    rw [e, e']
    intro c
    have : s12 * s13 ∈ ({1, s13, s12, s13 * s12} : Set S3) := by
      rw [← c]; simp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
    revert this; decide
  have m3 := modular_of_cond S3_cond
  refine ⟨S3_no_four, ?_, m3, e, by rw [e]; exact card4, ndvd, ?_, ne, ?_, ?_⟩
  · intro H L h
    by_contra c
    rw [not_or, not_or] at c
    obtain ⟨c1, c2, c3⟩ := c
    exact S3_no_four ⊥ H L ⊤ (bot_lt_iff_ne_bot.mpr c2) (lt_of_le_of_ne h c1)
      (lt_top_iff_ne_top.mpr c3)
  · rintro ⟨H, hH⟩
    apply ndvd
    have : Nat.card H = 4 := by
      change Nat.card (H : Set S3) = 4
      rw [Nat.card_coe_set_eq, hH, e, card4]
    rw [← this]
    exact Subgroup.card_subgroup_dvd_card H
  · refine ⟨modular_of_cond Dic3_cond, Subgroup.zpowers (QuaternionGroup.xa 0),
      Subgroup.zpowers (QuaternionGroup.xa 1), fun c => ?_⟩
    have h0 : (QuaternionGroup.xa 0 : Dic3) ^ 4 = 1 := by decide
    have h1 : (QuaternionGroup.xa 1 : Dic3) ^ 4 = 1 := by decide
    have mem : (QuaternionGroup.xa 0 * QuaternionGroup.xa 1 : Dic3) ∈
        (Subgroup.zpowers (QuaternionGroup.xa 1 : Dic3) : Set Dic3) *
        (Subgroup.zpowers (QuaternionGroup.xa 0 : Dic3) : Set Dic3) := by
      rw [← c]
      exact Set.mul_mem_mul (Subgroup.mem_zpowers _) (Subgroup.mem_zpowers _)
    obtain ⟨u, hu, v, hv, huv⟩ := Set.mem_mul.mp mem
    obtain ⟨i, hi, rfl⟩ := (mem_zpowers_small 4 (by norm_num) (by exact_mod_cast h1)).mp hu
    obtain ⟨j, hj, rfl⟩ := (mem_zpowers_small 4 (by norm_num) (by exact_mod_cast h0)).mp hv
    have key : ∀ i < 4, ∀ j < 4, (QuaternionGroup.xa 1 : Dic3) ^ i * (QuaternionGroup.xa 0) ^ j ≠
        QuaternionGroup.xa 0 * QuaternionGroup.xa 1 := by decide
    exact key i hi j hj huv
  · intro h
    exact ne (h S3 m3 _ _)

/-! ### A monotone bijection need not be an isomorphism -/

lemma iso_of_card {P Q : Type*} [PartialOrder P] [PartialOrder Q] [Finite P] [Finite Q]
    (f : P ≃ Q) (hf : Monotone f)
    (h : Nat.card {r : P × P // r.1 ≤ r.2} = Nat.card {r : Q × Q // r.1 ≤ r.2}) :
    ∀ x y, f x ≤ f y ↔ x ≤ y := by
  let F : {r : P × P // r.1 ≤ r.2} → {r : Q × Q // r.1 ≤ r.2} :=
    fun r => ⟨(f r.1.1, f r.1.2), hf r.2⟩
  have inj : Function.Injective F := by
    rintro ⟨⟨a, b⟩, _⟩ ⟨⟨c, d⟩, _⟩ e
    have := congrArg Subtype.val e
    simp only [F, Prod.mk.injEq, f.apply_eq_iff_eq] at this
    exact Subtype.ext (Prod.ext this.1 this.2)
  have bij := (Nat.bijective_iff_injective_and_card F).mpr ⟨inj, h⟩
  refine fun x y => ⟨fun hxy => ?_, fun hxy => hf hxy⟩
  obtain ⟨⟨⟨a, b⟩, hab⟩, e⟩ := bij.2 ⟨(f x, f y), hxy⟩
  have := congrArg Subtype.val e
  simp only [F, Prod.mk.injEq, f.apply_eq_iff_eq] at this
  rw [← this.1, ← this.2]; exact hab

def f2 : Two ≃ Fin 2 where
  toFun x := match x with | .p => 0 | .q => 1
  invFun i := if i = 0 then .p else .q
  left_inv x := by cases x <;> rfl
  right_inv i := by revert i; decide

/-- grp.order.false-monotone-bijection-is-isomorphism.witness -/
theorem monotone_bijection :
    ((∀ x y : Two, x ≤ y ↔ x = y) ∧ f2 .p < f2 .q ∧ Monotone f2 ∧ ¬ Monotone f2.symm ∧
      f2 .p ≤ f2 .q ∧ ¬ Two.p ≤ Two.q) ∧
    (∀ (P Q : Type*) [PartialOrder P] [PartialOrder Q] [Finite P] [Finite Q] (f : P ≃ Q),
      Monotone f → Nat.card {r : P × P // r.1 ≤ r.2} = Nat.card {r : Q × Q // r.1 ≤ r.2} →
      ∀ x y, f x ≤ f y ↔ x ≤ y) ∧
    (∀ (P Q : Type*) [PartialOrder P] [PartialOrder Q] (f : P ≃o Q),
      ∃ e : {r : P × P // r.1 ≤ r.2} ≃ {r : Q × Q // r.1 ≤ r.2},
        ∀ r, (e r).1 = (f r.1.1, f r.1.2)) ∧
    (Nat.card Two = Nat.card (Fin 2) ∧ Nat.card {r : Two × Two // r.1 ≤ r.2} = 2 ∧
      Nat.card {r : Fin 2 × Fin 2 // r.1 ≤ r.2} = 3) ∧
    (∀ (P Q : Type*) [LinearOrder P] [PartialOrder Q] (f : P → Q), Monotone f →
      Function.Injective f → ∀ x y, f x ≤ f y → x ≤ y) ∧
    ¬ ∀ (P Q : Type) [PartialOrder P] [PartialOrder Q] (f : P ≃ Q), Monotone f →
      ∀ x y, f x ≤ f y → x ≤ y := by
  have mono : Monotone f2 := by
    intro x y h
    have h : x = y := h
    rw [h]
  have lt : f2 .p < f2 .q := by decide
  have npq : ¬ Two.p ≤ Two.q := fun h => by
    have : Two.p = Two.q := h
    cases this
  have nm : ¬ Monotone f2.symm := by
    intro h
    have := h lt.le
    rw [f2.symm_apply_apply, f2.symm_apply_apply] at this
    exact npq this
  refine ⟨⟨fun _ _ => Iff.rfl, lt, mono, nm, lt.le, npq⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro P Q _ _ _ _ f hf h
    exact iso_of_card f hf h
  · intro P Q _ _ f
    exact ⟨(f.toEquiv.prodCongr f.toEquiv).subtypeEquiv fun r => (f.le_iff_le).symm, fun _ => rfl⟩
  · have c : Nat.card {r : Two × Two // r.1 = r.2} = 2 := by
      rw [Nat.card_eq_fintype_card]; decide
    refine ⟨?_, c, ?_⟩
    · rw [Nat.card_congr f2]
    · rw [Nat.card_eq_fintype_card]; decide
  · intro P Q _ _ f hf inj x y h
    by_contra c
    have c := not_le.mp c
    exact c.ne' (inj (le_antisymm h (hf c.le)))
  · intro h
    exact npq (h Two (Fin 2) f2 mono .p .q lt.le)

end Arche.Lessons.Sol.L2.B6

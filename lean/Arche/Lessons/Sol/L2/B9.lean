import Mathlib
import Arche.Lessons.Astra.PgroupsOrderPCubed1.Eight

/-!
Witnesses for false claims in the cluster `order`.
-/

namespace Arche.Lessons.Sol.L2.B9

open Subgroup
open scoped Pointwise

/-! ### A proper subgroup in no maximal subgroup -/

abbrev QC := ℚ × ZMod 2

private def Q0 : AddSubgroup QC := AddSubgroup.prod ⊤ ⊥

private lemma mem_Q0 (x : QC) : x ∈ Q0 ↔ x.2 = 0 := by
  simp [Q0, AddSubgroup.mem_prod]

private lemma top_of_Q0_lt (L : AddSubgroup QC) (h : Q0 < L) : L = ⊤ := by
  obtain ⟨x, hxL, hx⟩ := Set.exists_of_ssubset (SetLike.coe_ssubset_coe.2 h)
  rw [SetLike.mem_coe, mem_Q0] at hx
  have two : ∀ c : ZMod 2, c ≠ 0 → c = 1 := by decide
  rw [eq_top_iff]
  intro y _
  by_cases hy : y.2 = 0
  · exact h.le ((mem_Q0 y).2 hy)
  · have : y - x ∈ Q0 := by
      rw [mem_Q0, Prod.snd_sub, two _ hy, two _ hx, sub_self]
    have := add_mem (h.le this) hxL
    simpa using this

private lemma coatom_Q0 : IsCoatom Q0 := by
  refine ⟨fun h => ?_, top_of_Q0_lt⟩
  have : ((0, 1) : QC) ∈ Q0 := h ▸ AddSubgroup.mem_top _
  rw [mem_Q0] at this
  exact absurd this (by decide)

private lemma coatom_iff (M : AddSubgroup QC) : IsCoatom M ↔ M = Q0 := by
  constructor
  · intro hM
    have : IsSimpleOrder (Set.Ici M) := Set.isSimpleOrder_Ici_iff_isCoatom.2 hM
    have so : IsSimpleOrder (AddSubgroup (QC ⧸ M)) :=
      (QuotientAddGroup.comapMk'OrderIso M).isSimpleOrder
    have : Nontrivial (QC ⧸ M) := by
      by_contra hn
      rw [not_nontrivial_iff_subsingleton] at hn
      exact bot_ne_top (α := AddSubgroup (QC ⧸ M)) (Subsingleton.elim _ _)
    have : IsSimpleAddGroup (QC ⧸ M) := ⟨fun H _ => so.eq_bot_or_eq_top H⟩
    have hp := IsSimpleAddGroup.prime_card (α := QC ⧸ M)
    have le : Q0 ≤ M := by
      intro x hx
      rw [mem_Q0] at hx
      set n := Nat.card (QC ⧸ M) with hn
      have n0 : (n : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have e : x = n • ((x.1 / n, 0) : QC) := by
        refine Prod.ext ?_ (by simp [hx])
        change x.1 = n • (x.1 / n)
        rw [nsmul_eq_mul]
        field_simp
      rw [e, ← QuotientAddGroup.eq_zero_iff]
      change n • (QuotientAddGroup.mk' M ((x.1 / n, 0) : QC)) = 0
      exact card_nsmul_eq_zero'
    rcases le.lt_or_eq with h | h
    · exact absurd (top_of_Q0_lt M h) hM.1
    · exact h.symm
  · rintro rfl; exact coatom_Q0

private def C2 : AddSubgroup QC := AddSubgroup.prod ⊥ ⊤

private lemma not_C2_le : ¬ C2 ≤ Q0 := by
  intro h
  have : ((0, 1) : QC) ∈ C2 := by simp [C2, AddSubgroup.mem_prod]
  have := (mem_Q0 _).1 (h this)
  exact absurd this (by decide)

private lemma C2_ne_top : C2 ≠ ⊤ := by
  intro h
  have : ((1, 0) : QC) ∈ C2 := h ▸ AddSubgroup.mem_top _
  simp [C2, AddSubgroup.mem_prod] at this

private def Zfac (n : ℕ) : AddSubgroup ℚ := AddSubgroup.zmultiples (1 / (n.factorial : ℚ))

/-- grp.order.false-proper-subgroup-in-maximal.witness -/
theorem proper_subgroup_in_maximal :
    (∀ M : AddSubgroup QC, IsCoatom M ↔ M = AddSubgroup.prod ⊤ ⊥) ∧
    (AddSubgroup.prod ⊥ ⊤ : AddSubgroup QC) ≠ ⊤ ∧
    (∀ M : AddSubgroup QC, IsCoatom M → ¬ AddSubgroup.prod ⊥ ⊤ ≤ M) ∧
    (∀ L : AddSubgroup QC, AddSubgroup.prod ⊥ ⊤ ≤ L →
      ∃ A : AddSubgroup ℚ, L = A.prod ⊤) ∧
    (∀ A B : AddSubgroup ℚ,
      A.prod (⊤ : AddSubgroup (ZMod 2)) ≤ B.prod ⊤ ↔ A ≤ B) ∧
    (∀ A : AddSubgroup ℚ, A.prod (⊤ : AddSubgroup (ZMod 2)) ≠ ⊤ ↔ A ≠ ⊤) ∧
    (∃ c : ℕ → AddSubgroup ℚ,
      (∀ n, c n = AddSubgroup.zmultiples (1 / (n.factorial : ℚ))) ∧ Monotone c ∧
      (∀ n, (c n).prod (⊤ : AddSubgroup (ZMod 2)) ≠ ⊤) ∧
      (∀ L : AddSubgroup QC, (∀ n, (c n).prod ⊤ ≤ L) → L = ⊤)) ∧
    ¬ (∀ (G : Type) [Group G], (∃ M : Subgroup G, IsCoatom M) →
        ∀ H : Subgroup G, H ≠ ⊤ → ∃ M : Subgroup G, IsCoatom M ∧ H ≤ M) := by
  have no : ∀ M : AddSubgroup QC, IsCoatom M → ¬ C2 ≤ M := by
    intro M hM h
    rw [(coatom_iff M).1 hM] at h
    exact not_C2_le h
  have le_iff : ∀ A B : AddSubgroup ℚ,
      A.prod (⊤ : AddSubgroup (ZMod 2)) ≤ B.prod ⊤ ↔ A ≤ B := by
    intro A B
    refine ⟨fun h a ha => ?_, fun h x hx => ⟨h hx.1, hx.2⟩⟩
    have : ((a, 0) : QC) ∈ B.prod (⊤ : AddSubgroup (ZMod 2)) := h ⟨ha, AddSubgroup.mem_top _⟩
    exact this.1
  have ne_iff : ∀ A : AddSubgroup ℚ, A.prod (⊤ : AddSubgroup (ZMod 2)) ≠ ⊤ ↔ A ≠ ⊤ := by
    intro A
    refine not_congr ⟨fun h => ?_, fun h => by rw [h, AddSubgroup.top_prod_top]⟩
    rw [eq_top_iff, ← le_iff, AddSubgroup.top_prod_top, h]
  refine ⟨coatom_iff, C2_ne_top, no, ?_, le_iff, ne_iff, ⟨Zfac, fun _ => rfl, ?_, ?_, ?_⟩, ?_⟩
  · intro L hL
    refine ⟨L.comap (AddMonoidHom.inl ℚ (ZMod 2)), ?_⟩
    ext ⟨a, c⟩
    have hc : ((0, c) : QC) ∈ L := hL (by simp [AddSubgroup.mem_prod])
    simp only [AddSubgroup.mem_prod, AddSubgroup.mem_top, and_true, AddSubgroup.mem_comap,
      AddMonoidHom.inl_apply]
    constructor
    · intro h
      simpa using sub_mem h hc
    · intro h
      simpa using add_mem h hc
  · intro m n hmn
    rw [Zfac, Zfac, AddSubgroup.zmultiples_le, AddSubgroup.mem_zmultiples_iff]
    obtain ⟨k, hk⟩ := Nat.factorial_dvd_factorial hmn
    refine ⟨k, ?_⟩
    have h1 : (m.factorial : ℚ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
    have h2 : (k : ℚ) ≠ 0 := by
      have : k ≠ 0 := by
        rintro rfl
        simp at hk
        exact n.factorial_ne_zero hk
      exact_mod_cast this
    rw [hk]; push_cast; rw [zsmul_eq_mul]; push_cast; field_simp
  · intro n h
    have : ((1 / (2 * n.factorial : ℚ), 0) : QC) ∈ (Zfac n).prod (⊤ : AddSubgroup (ZMod 2)) :=
      h ▸ AddSubgroup.mem_top _
    rw [AddSubgroup.mem_prod, Zfac, AddSubgroup.mem_zmultiples_iff] at this
    obtain ⟨⟨k, hk⟩, -⟩ := this
    have h1 : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    rw [zsmul_eq_mul] at hk
    field_simp at hk
    have : k * 2 = 1 := by exact_mod_cast hk
    omega
  · intro L hL
    rw [eq_top_iff]
    rintro ⟨q, c⟩ -
    apply hL q.den
    rw [AddSubgroup.mem_prod]
    refine ⟨?_, AddSubgroup.mem_top _⟩
    rw [Zfac, AddSubgroup.mem_zmultiples_iff]
    obtain ⟨k, hk⟩ := Nat.dvd_factorial q.pos (le_refl q.den)
    refine ⟨q.num * k, ?_⟩
    have h1 : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
    have h2 : (k : ℚ) ≠ 0 := by
      have : k ≠ 0 := by
        rintro rfl
        simp at hk
        exact q.den.factorial_ne_zero hk
      exact_mod_cast this
    change _ = q
    conv_rhs => rw [← Rat.num_div_den q]
    rw [hk, zsmul_eq_mul]; push_cast; field_simp
  · intro h
    let e : AddSubgroup QC ≃o Subgroup (Multiplicative QC) := AddSubgroup.toSubgroup
    have co : ∀ M, IsCoatom (e M) ↔ IsCoatom M := fun M => e.isCoatom_iff M
    obtain ⟨M, hM, hle⟩ := h (Multiplicative QC) ⟨e Q0, (co _).2 coatom_Q0⟩ (e C2)
      (fun hh => C2_ne_top (e.injective (hh.trans e.map_top.symm)))
    refine no (e.symm M) ((co _).1 (by simpa using hM)) ?_
    exact e.le_symm_apply.2 hle

/-! ### Residues with any moduli -/

/-- grp.order.false-residues-any-moduli.witness -/
theorem residues_any_moduli :
    ((0 : ℤ) : ZMod 2) = ((2 : ℤ) : ZMod 2) ∧ ((0 : ℤ) : ZMod 3) ≠ ((2 : ℤ) : ZMod 3) ∧
    (∀ m n : ℕ, (∃ f : ZMod m → ZMod n, ∀ x : ℤ, f (x : ZMod m) = (x : ZMod n)) ↔ n ∣ m) ∧
    ¬ (∀ m n : ℕ, ∃ f : ZMod m → ZMod n, ∀ x : ℤ, f (x : ZMod m) = (x : ZMod n)) := by
  have key : ∀ m n : ℕ,
      (∃ f : ZMod m → ZMod n, ∀ x : ℤ, f (x : ZMod m) = (x : ZMod n)) ↔ n ∣ m := by
    intro m n
    constructor
    · rintro ⟨f, hf⟩
      have h0 := hf 0
      have hm := hf m
      rw [Int.cast_natCast, ZMod.natCast_self] at hm
      rw [Int.cast_zero, Int.cast_zero] at h0
      rw [h0, Int.cast_natCast] at hm
      exact (ZMod.natCast_eq_zero_iff _ _).1 hm.symm
    · intro h
      exact ⟨ZMod.castHom h (ZMod n), fun x => map_intCast _ x⟩
  refine ⟨by decide, by decide, key, fun h => ?_⟩
  exact absurd ((key 2 3).1 (h 2 3)) (by decide)

/-! ### The set of cycle lengths -/

/-- grp.order.false-set-of-cycle-lengths.witness -/
theorem set_of_cycle_lengths :
    (let σ : Equiv.Perm (Fin 5) := Equiv.swap 0 1
     let τ : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 2 3
     σ.partition.parts = {2, 1, 1, 1} ∧ τ.partition.parts = {2, 2, 1} ∧
     σ.partition.parts.toFinset = τ.partition.parts.toFinset ∧
     Equiv.Perm.sign σ = -1 ∧ Equiv.Perm.sign τ = 1 ∧ ¬ IsConj σ τ) ∧
    (∀ n ≤ 4, ∀ σ τ : Equiv.Perm (Fin n),
      σ.partition.parts.toFinset = τ.partition.parts.toFinset → IsConj σ τ) ∧
    ¬ (∀ (n : ℕ) (σ τ : Equiv.Perm (Fin n)),
      σ.partition.parts.toFinset = τ.partition.parts.toFinset → IsConj σ τ) := by
  have w : (let σ : Equiv.Perm (Fin 5) := Equiv.swap 0 1
     let τ : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 2 3
     σ.partition.parts = {2, 1, 1, 1} ∧ τ.partition.parts = {2, 2, 1} ∧
     σ.partition.parts.toFinset = τ.partition.parts.toFinset ∧
     Equiv.Perm.sign σ = -1 ∧ Equiv.Perm.sign τ = 1 ∧ ¬ IsConj σ τ) := by
    intro σ τ
    have h1 : σ.partition.parts = {2, 1, 1, 1} := by decide
    have h2 : τ.partition.parts = {2, 2, 1} := by decide
    have s1 : Equiv.Perm.sign σ = -1 := by decide
    have s2 : Equiv.Perm.sign τ = 1 := by decide
    refine ⟨h1, h2, by rw [h1, h2]; decide, s1, s2, fun h => ?_⟩
    have := isConj_iff_eq.1 (Equiv.Perm.sign.map_isConj h)
    rw [s1, s2] at this
    exact absurd this (by decide)
  refine ⟨w, ?_, fun h => w.2.2.2.2.2 (h 5 _ _ w.2.2.1)⟩
  intro n hn σ τ h
  rw [← Equiv.Perm.partition_eq_of_isConj.symm]
  have key : ∀ n ≤ 4, ∀ p q : Nat.Partition n,
      p.parts.toFinset = q.parts.toFinset → p = q := by
    intro n hn p q h
    have sub : ∀ r : Nat.Partition n, r.parts.toFinset ⊆ {1, 2, 3, 4} := by
      intro r a ha
      rw [Multiset.mem_toFinset] at ha
      have h1 := r.parts_pos ha
      have h2 : a ≤ r.parts.sum := Multiset.le_sum_of_mem ha
      rw [r.parts_sum] at h2
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have total : ∀ r : Nat.Partition n, r.parts.count 1 + r.parts.count 2 * 2 +
        r.parts.count 3 * 3 + r.parts.count 4 * 4 = n := by
      intro r
      have := Finset.sum_multiset_count_of_subset r.parts _ (sub r)
      rw [r.parts_sum] at this
      simp [Finset.sum_insert] at this
      omega
    have pos : ∀ a, 0 < p.parts.count a ↔ 0 < q.parts.count a := by
      intro a
      rw [Multiset.count_pos, Multiset.count_pos, ← Multiset.mem_toFinset, h, Multiset.mem_toFinset]
    apply Nat.Partition.ext
    ext a
    by_cases ha : a ∈ ({1, 2, 3, 4} : Finset ℕ)
    · have t1 := total p
      have t2 := total q
      have c1 := pos 1
      have c2 := pos 2
      have c3 := pos 3
      have c4 := pos 4
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl <;> omega
    · rw [Multiset.count_eq_zero.2 (fun m => ha (sub p (Multiset.mem_toFinset.2 m))),
        Multiset.count_eq_zero.2 (fun m => ha (sub q (Multiset.mem_toFinset.2 m)))]
  have hc : Fintype.card (Fin n) ≤ 4 := by simpa using hn
  exact key _ hc _ _ h

/-! ### Sharing a power -/

private def Share {G : Type*} [Group G] (x y : G) : Prop := zpowers x ⊓ zpowers y ≠ ⊥

private lemma share_trans_of_prime_pow {G : Type*} [Group G] (x y z : G) (p k : ℕ)
    (hp : p.Prime) (hy : orderOf y = p ^ k) (h1 : zpowers x ⊓ zpowers y ≠ ⊥)
    (h2 : zpowers y ⊓ zpowers z ≠ ⊥) : zpowers x ⊓ zpowers z ≠ ⊥ := by
  have : Fact p.Prime := ⟨hp⟩
  have fy : IsOfFinOrder y := orderOf_pos_iff.1 (hy ▸ pow_pos hp.pos k)
  have : Finite (zpowers y) := fy.finite_zpowers
  have key : ∀ H : Subgroup G, H ⊓ zpowers y ≠ ⊥ →
      ∃ u : zpowers y, (u : G) ∈ H ∧ orderOf u = p := by
    intro H hH
    obtain ⟨w, hw, w1⟩ := (bot_or_exists_ne_one _).resolve_left hH
    have d : orderOf (⟨w, hw.2⟩ : zpowers y) ∣ p ^ k := by
      rw [← hy, ← Nat.card_zpowers y]; exact orderOf_dvd_natCard _
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).1 d
    cases j with
    | zero =>
      rw [pow_zero, orderOf_eq_one_iff] at hj
      exact absurd (congrArg Subtype.val hj) w1
    | succ j =>
      refine ⟨(⟨w, hw.2⟩ : zpowers y) ^ p ^ j, ?_, ?_⟩
      · simpa using pow_mem hw.1 (p ^ j)
      · apply orderOf_eq_prime
        · rw [← pow_mul, ← pow_succ, ← hj, pow_orderOf_eq_one]
        · intro h
          have := orderOf_dvd_of_pow_eq_one h
          rw [hj, Nat.pow_dvd_pow_iff_le_right hp.one_lt] at this
          omega
  obtain ⟨u, ux, hu⟩ := key _ h1
  obtain ⟨v, vz, hv⟩ := key _ (by rwa [inf_comm] at h2)
  have := Fintype.ofFinite (zpowers y)
  classical
  have le := IsCyclic.card_pow_eq_one_le (α := zpowers y) hp.pos
  have sub : (zpowers u : Set (zpowers y)).toFinset ⊆ Finset.univ.filter (fun a : zpowers y => a ^ p = 1) := by
    intro a ha
    rw [Set.mem_toFinset] at ha
    obtain ⟨m, rfl⟩ := ha
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← hu, pow_orderOf_eq_one,
      one_zpow]
  have cu : (zpowers u : Set (zpowers y)).toFinset.card = p := by
    rw [Set.toFinset_card, ← Nat.card_eq_fintype_card]
    exact (Nat.card_zpowers u).trans hu
  have eq := Finset.eq_of_subset_of_card_le sub (by rw [cu]; exact le)
  have vu : v ∈ zpowers u := by
    have : v ∈ (zpowers u : Set (zpowers y)).toFinset := by
      rw [eq, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hv ▸ pow_orderOf_eq_one v⟩
    simpa using this
  obtain ⟨m, hm⟩ := vu
  have v1 : (v : G) ≠ 1 := by
    intro h
    have : v = 1 := Subtype.ext h
    rw [this, orderOf_one] at hv
    exact hp.one_lt.ne hv
  have vx : (v : G) ∈ zpowers x := by
    rw [← hm]; simpa using zpow_mem ux m
  intro h
  have : (v : G) ∈ zpowers x ⊓ zpowers z := ⟨vx, vz⟩
  rw [h, mem_bot] at this
  exact v1 this

private lemma mem_inv2 {G : Type*} [Group G] (g : G) (hg : g * g = 1) (x : G) :
    x ∈ zpowers g ↔ x = 1 ∨ x = g := by
  constructor
  · rintro ⟨k, rfl⟩
    have h2 : g ^ (2 : ℤ) = 1 := by rw [zpow_two, hg]
    rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
    · left; simp only [zpow_mul, h2, one_zpow]
    · right; simp only [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one]
  · rintro (rfl | rfl)
    · exact one_mem _
    · exact mem_zpowers _

/-- grp.order.false-sharing-a-power.witness -/
theorem sharing_a_power :
    (let g : Multiplicative (ZMod 6) := Multiplicative.ofAdd 1
     (∀ a, a ∈ zpowers g) ∧ orderOf (g ^ 3) = 2 ∧ orderOf g = 6 ∧ orderOf (g ^ 2) = 3 ∧
     zpowers (g ^ 3) ⊓ zpowers g = zpowers (g ^ 3) ∧ zpowers (g ^ 3) ≠ ⊥ ∧
     zpowers g ⊓ zpowers (g ^ 2) = zpowers (g ^ 2) ∧ zpowers (g ^ 2) ≠ ⊥ ∧
     zpowers (g ^ 3) ⊓ zpowers (g ^ 2) = ⊥) ∧
    (∀ (G : Type*) [Group G] (x y z : G) (p k : ℕ), p.Prime → orderOf y = p ^ k →
      zpowers x ⊓ zpowers y ≠ ⊥ → zpowers y ⊓ zpowers z ≠ ⊥ → zpowers x ⊓ zpowers z ≠ ⊥) ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G < 6 →
      Equivalence (fun x y : {g : G // g ≠ 1} => zpowers x.1 ⊓ zpowers y.1 ≠ ⊥)) ∧
    ¬ (∀ (G : Type) [Group G],
      Equivalence (fun x y : {g : G // g ≠ 1} => zpowers x.1 ⊓ zpowers y.1 ≠ ⊥)) := by
  have w : (let g : Multiplicative (ZMod 6) := Multiplicative.ofAdd 1
     (∀ a, a ∈ zpowers g) ∧ orderOf (g ^ 3) = 2 ∧ orderOf g = 6 ∧ orderOf (g ^ 2) = 3 ∧
     zpowers (g ^ 3) ⊓ zpowers g = zpowers (g ^ 3) ∧ zpowers (g ^ 3) ≠ ⊥ ∧
     zpowers g ⊓ zpowers (g ^ 2) = zpowers (g ^ 2) ∧ zpowers (g ^ 2) ≠ ⊥ ∧
     zpowers (g ^ 3) ⊓ zpowers (g ^ 2) = ⊥) := by
    intro g
    have gen : ∀ a, a ∈ zpowers g := by
      intro a
      refine ⟨((Multiplicative.toAdd a).val : ℤ), ?_⟩
      revert a; decide
    have o3 : orderOf (g ^ 3) = 2 := orderOf_eq_prime (by decide) (by decide)
    have o2 : orderOf (g ^ 2) = 3 := orderOf_eq_prime (by decide) (by decide)
    have o1 : orderOf g = 6 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers gen]; simp [Nat.card_eq_fintype_card]
    refine ⟨gen, o3, o1, o2, ?_, ?_, ?_, ?_, ?_⟩
    · exact inf_eq_left.2 (zpowers_le.2 (gen _))
    · rw [Ne, zpowers_eq_bot]; decide
    · exact inf_eq_right.2 (zpowers_le.2 (gen _))
    · rw [Ne, zpowers_eq_bot]; decide
    · rw [eq_bot_iff]
      rintro a ⟨a3, a2⟩
      rw [mem_bot]
      have h2 : g ^ 3 * g ^ 3 = 1 := by decide
      rcases (mem_inv2 _ h2 a).1 a3 with h | rfl
      · exact h
      · have := orderOf_dvd_of_mem_zpowers a2
        rw [o3, o2] at this
        exact absurd this (by decide)
  refine ⟨w, fun G _ x y z p k => share_trans_of_prime_pow x y z p k, ?_, ?_⟩
  · intro G _ _ hG
    refine ⟨fun x => ?_, fun h => by rwa [inf_comm], ?_⟩
    · rw [inf_idem, Ne, zpowers_eq_bot]; exact x.2
    · intro x y z h1 h2
      have le : orderOf y.1 ≤ Nat.card G := orderOf_le_card
      have pos : 0 < orderOf y.1 := orderOf_pos y.1
      have ne : orderOf y.1 ≠ 1 := fun h => y.2 (orderOf_eq_one_iff.1 h)
      have : ∃ p k, p.Prime ∧ orderOf y.1 = p ^ k := by
        have : orderOf y.1 = 2 ∨ orderOf y.1 = 3 ∨ orderOf y.1 = 4 ∨ orderOf y.1 = 5 := by omega
        rcases this with h | h | h | h
        · exact ⟨2, 1, Nat.prime_two, by rw [h, pow_one]⟩
        · exact ⟨3, 1, Nat.prime_three, by rw [h, pow_one]⟩
        · exact ⟨2, 2, Nat.prime_two, by rw [h]; rfl⟩
        · exact ⟨5, 1, Nat.prime_five, by rw [h, pow_one]⟩
      obtain ⟨p, k, hp, hy⟩ := this
      exact share_trans_of_prime_pow _ _ _ p k hp hy h1 h2
  · intro h
    obtain ⟨-, o3, o1, o2, i1, n1, i2, n2, i3⟩ := w
    have ne : ∀ (a : Multiplicative (ZMod 6)) (n : ℕ), orderOf a = n → n ≠ 1 → a ≠ 1 :=
      fun a n ha hn h1 => hn (by rw [← ha, h1, orderOf_one])
    have := (h (Multiplicative (ZMod 6))).trans (x := ⟨_, ne _ _ o3 (by decide)⟩)
      (y := ⟨_, ne _ _ o1 (by decide)⟩) (z := ⟨_, ne _ _ o2 (by decide)⟩)
      (i1.symm ▸ n1) (i2.symm ▸ n2)
    exact this i3

/-! ### The subgroup lattice of the dihedral group of order 8 -/

abbrev D4 := DihedralGroup 4

private def K1 : Subgroup D4 where
  carrier := {g | g = 1 ∨ g = .r 2 ∨ g = .sr 0 ∨ g = .sr 2}
  one_mem' := Or.inl rfl
  mul_mem' {a b} ha hb := by
    have : ∀ a b : D4, (a = 1 ∨ a = .r 2 ∨ a = .sr 0 ∨ a = .sr 2) →
        (b = 1 ∨ b = .r 2 ∨ b = .sr 0 ∨ b = .sr 2) →
        (a * b = 1 ∨ a * b = .r 2 ∨ a * b = .sr 0 ∨ a * b = .sr 2) := by decide
    exact this a b ha hb
  inv_mem' {a} ha := by
    have : ∀ a : D4, (a = 1 ∨ a = .r 2 ∨ a = .sr 0 ∨ a = .sr 2) →
        (a⁻¹ = 1 ∨ a⁻¹ = .r 2 ∨ a⁻¹ = .sr 0 ∨ a⁻¹ = .sr 2) := by decide
    exact this a ha

private lemma mem_K1 (g : D4) : g ∈ K1 ↔ g = 1 ∨ g = .r 2 ∨ g = .sr 0 ∨ g = .sr 2 := Iff.rfl

private lemma top_D4 (M : Subgroup D4) (h0 : DihedralGroup.sr 0 ∈ M)
    (h3 : DihedralGroup.sr 3 ∈ M) : M = ⊤ := by
  rw [eq_top_iff]
  intro g _
  have r1 : (DihedralGroup.r 1 : D4) ∈ M := by
    have e : (DihedralGroup.sr 3 : D4) * .sr 0 = .r 1 := by decide
    exact e ▸ mul_mem h3 h0
  have r : ∀ i : ZMod 4, (DihedralGroup.r i : D4) ∈ M := by
    intro i
    have e : ∀ i : ZMod 4, (DihedralGroup.r 1 : D4) ^ i.val = .r i := by decide
    exact e i ▸ pow_mem r1 _
  cases g with
  | r i => exact r i
  | sr i =>
    have e : ∀ i : ZMod 4, (DihedralGroup.sr 0 : D4) * .r i = .sr i := by decide
    exact e i ▸ mul_mem h0 (r i)

private lemma sup_inf_le_of_normal {G : Type*} [Group G]
    (hn : ∀ H : Subgroup G, H.Normal) : IsModularLattice (Subgroup G) := by
  refine ⟨fun {H} K {L} hHL x hx => ?_⟩
  have := hn H
  obtain ⟨h, hh, k, hk, rfl⟩ := mem_sup_of_normal_left.1 hx.1
  have : k ∈ L := by
    have := mul_mem (inv_mem (hHL hh)) hx.2
    rwa [inv_mul_cancel_left] at this
  exact mul_mem (Subgroup.mem_sup_left hh) (Subgroup.mem_sup_right ⟨hk, this⟩)

private lemma modular_of_card_lt_eight (G : Type*) [Group G] [Finite G] (hG : Nat.card G < 8) :
    IsModularLattice (Subgroup G) := by
  refine ⟨fun {H} K {L} hHL => ?_⟩
  by_cases h1 : H = ⊥
  · subst h1; simp
  by_cases h2 : H = L
  · subst h2; exact le_trans inf_le_right le_sup_left
  by_cases h3 : L = ⊤
  · subst h3; simp
  exfalso
  have double : ∀ A B : Subgroup G, A ≤ B → A ≠ B → 2 * Nat.card A ≤ Nat.card B := by
    intro A B hAB ne
    obtain ⟨c, hc⟩ := card_dvd_of_le hAB
    have pos : 0 < Nat.card B := Nat.card_pos
    match c, hc with
    | 0, hc => omega
    | 1, hc => exact absurd (eq_of_le_of_card_ge hAB (by omega)) ne
    | c + 2, hc => rw [hc, mul_comm 2]; exact Nat.mul_le_mul_left _ (by omega)
  have a := (one_lt_card_iff_ne_bot H).2 h1
  have b := double H L hHL h2
  have c := double L ⊤ le_top h3
  rw [card_top] at c
  omega

/-- grp.order.false-subgroup-lattice-modular.witness -/
theorem subgroup_lattice_modular :
    (∃ H K L : Subgroup D4, H = zpowers (.sr 0) ∧ K = zpowers (.r 1 * .sr 0) ∧
      (L : Set D4) = {1, .r 2, .sr 0, .sr 2} ∧
      H ≤ L ∧ H ⊔ (K ⊓ L) = H ∧ (H ⊔ K) ⊓ L = L ∧ H ≠ L ∧
      ⊥ < H ∧ H < L ∧ L < ⊤ ∧ ⊥ < K ∧ K < ⊤ ∧
      H ⊓ K = ⊥ ∧ L ⊓ K = ⊥ ∧ H ⊔ K = ⊤ ∧ L ⊔ K = ⊤ ∧
      ((H : Set D4) * (K : Set D4)).ncard = 4 ∧ Nat.card (H ⊔ K : Subgroup D4) = 8) ∧
    Nat.card D4 = 8 ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G < 8 → IsModularLattice (Subgroup G)) ∧
    (∀ (G : Type*) [Group G], Nat.card G = 8 → ¬ IsModularLattice (Subgroup G) →
      Nonempty (G ≃* D4)) ∧
    ¬ (∀ (G : Type) [Group G], IsModularLattice (Subgroup G)) := by
  have card8 : Nat.card D4 = 8 := by rw [DihedralGroup.nat_card]
  have h0 : (DihedralGroup.sr 0 : D4) * .sr 0 = 1 := by decide
  have h3 : (DihedralGroup.sr 3 : D4) * .sr 3 = 1 := by decide
  have rs : (DihedralGroup.r 1 : D4) * .sr 0 = .sr 3 := by decide
  set H : Subgroup D4 := zpowers (.sr 0) with hH
  set K : Subgroup D4 := zpowers (.sr 3) with hK
  have mH : ∀ x : D4, x ∈ H ↔ x = 1 ∨ x = .sr 0 := mem_inv2 _ h0
  have mK : ∀ x : D4, x ∈ K ↔ x = 1 ∨ x = .sr 3 := mem_inv2 _ h3
  have HL : H ≤ K1 := zpowers_le.2 ((mem_K1 _).2 (by decide))
  have LK : K1 ⊓ K = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨x1, x2⟩
    rw [mem_bot]
    rcases (mK x).1 x2 with rfl | rfl
    · rfl
    · exact absurd ((mem_K1 _).1 x1) (by decide)
  have HK : H ⊓ K = ⊥ := eq_bot_iff.2 (le_trans (inf_le_inf_right K HL) LK.le)
  have s0 : (DihedralGroup.sr 0 : D4) ∈ H := mem_zpowers _
  have s3 : (DihedralGroup.sr 3 : D4) ∈ K := mem_zpowers _
  have jHK : H ⊔ K = ⊤ := top_D4 _ (Subgroup.mem_sup_left s0) (Subgroup.mem_sup_right s3)
  have jLK : K1 ⊔ K = ⊤ := top_D4 _ (Subgroup.mem_sup_left (HL s0)) (Subgroup.mem_sup_right s3)
  have neHL : H ≠ K1 := by
    intro h
    have : (DihedralGroup.r 2 : D4) ∈ H := h ▸ (mem_K1 _).2 (by decide)
    exact absurd ((mH _).1 this) (by decide)
  have Lt : K1 < ⊤ := by
    refine lt_top_iff_ne_top.2 fun h => ?_
    have : (DihedralGroup.sr 3 : D4) ∈ K1 := h ▸ mem_top _
    exact absurd ((mem_K1 _).1 this) (by decide)
  have e1 : H ⊔ (K ⊓ K1) = H := by rw [inf_comm, LK, sup_bot_eq]
  have e2 : (H ⊔ K) ⊓ K1 = K1 := by rw [jHK, top_inf_eq]
  have prod : ((H : Set D4) * (K : Set D4)).ncard = 4 := by
    have eH : (H : Set D4) = {1, .sr 0} := by ext x; simpa using mH x
    have eK : (K : Set D4) = {1, .sr 3} := by ext x; simpa using mK x
    have e : ({1, .sr 0} : Set D4) * {1, .sr 3} = {1, .sr 0, .sr 3, .r 3} := by
      have a : (DihedralGroup.sr 0 : D4) * .sr 3 = .r 3 := by decide
      simp only [Set.insert_eq, Set.union_mul, Set.mul_union, Set.singleton_mul_singleton,
        one_mul, mul_one, a]
      ext x
      simp only [Set.mem_union, Set.mem_singleton_iff]
      tauto
    rw [eH, eK, e, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_pair]
    · decide
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; decide
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; decide
  have bH : ⊥ < H := by
    refine bot_lt_iff_ne_bot.2 ?_
    rw [hH, Ne, zpowers_eq_bot]; decide
  have bK : ⊥ < K := by
    refine bot_lt_iff_ne_bot.2 ?_
    rw [hK, Ne, zpowers_eq_bot]; decide
  have Kt : K < ⊤ := by
    refine lt_top_iff_ne_top.2 fun h => ?_
    have : (DihedralGroup.sr 0 : D4) ∈ K := h ▸ mem_top _
    exact absurd ((mK _).1 this) (by decide)
  have nmod : ¬ IsModularLattice (Subgroup D4) := by
    intro m
    have := m.sup_inf_le_assoc_of_le K HL
    rw [e1, e2] at this
    exact neHL (le_antisymm HL this)
  refine ⟨⟨H, K, K1, rfl, by rw [rs], ?_, HL, e1, e2, neHL, bH, lt_of_le_of_ne HL neHL, Lt, bK,
    Kt, HK, LK, jHK, jLK, prod, by rw [jHK, card_top, card8]⟩, card8,
    fun G _ _ h => modular_of_card_lt_eight G h, ?_, fun h => nmod (h D4)⟩
  · ext x; simpa using mem_K1 x
  · intro G _ cG nm
    have nab : ¬ ∀ a b : G, a * b = b * a := by
      intro com
      refine nm (sup_inf_le_of_normal fun H => ⟨fun n hn g => ?_⟩)
      rwa [com g n, mul_inv_cancel_right]
    rcases Arche.Lessons.Astra.PgroupsOrderPCubed1.Eight.pair_case cG nab with h | ⟨⟨f⟩⟩
    · exact h
    refine absurd (sup_inf_le_of_normal fun H => ⟨fun n hn g => ?_⟩) nm
    have q : ∀ x y : QuaternionGroup 2, y * x * y⁻¹ = x ∨ y * x * y⁻¹ = x⁻¹ := by decide
    have : g * n * g⁻¹ = n ∨ g * n * g⁻¹ = n⁻¹ := by
      rcases q (f n) (f g) with h | h
      · left; apply f.injective; simpa using h
      · right; apply f.injective; simpa using h
    rcases this with h | h
    · rwa [h]
    · rw [h]; exact inv_mem hn

/-! ### A subposet which is a lattice need not be a sublattice -/

/-- The subset `Q` is a lattice in the order induced from `L`. -/
private def InducedLattice {L : Type*} [LE L] (Q : Set L) : Prop :=
  ∀ x ∈ Q, ∀ y ∈ Q,
    (∃ j ∈ Q, x ≤ j ∧ y ≤ j ∧ ∀ u ∈ Q, x ≤ u → y ≤ u → j ≤ u) ∧
    (∃ m ∈ Q, m ≤ x ∧ m ≤ y ∧ ∀ u ∈ Q, u ≤ x → u ≤ y → u ≤ m)

private lemma five_of_sup {L : Type*} [Lattice L] (Q : Set L) (hQ : InducedLattice Q)
    (x y : L) (hx : x ∈ Q) (hy : y ∈ Q) (h : x ⊔ y ∉ Q) :
    ∃ f : Fin 5 → L, Function.Injective f := by
  obtain ⟨⟨j, jQ, xj, yj, -⟩, ⟨m, mQ, mx, my, -⟩⟩ := hQ x hx y hy
  have nxy : ¬ x ≤ y := fun c => h (by rwa [sup_eq_right.2 c])
  have nyx : ¬ y ≤ x := fun c => h (by rwa [sup_eq_left.2 c])
  have a : m ≠ x := fun c => nxy (c ▸ my)
  have b : m ≠ y := fun c => nyx (c ▸ mx)
  have c : j ≠ x := fun c => nyx (c ▸ yj)
  have d : j ≠ y := fun c => nxy (c ▸ xj)
  have e : x ≠ y := fun c => nxy c.le
  have f : m ≠ j := fun c => a (le_antisymm mx (c ▸ xj))
  have g1 : x ⊔ y ≠ x := fun c => h (c.symm ▸ hx)
  have g2 : x ⊔ y ≠ y := fun c => h (c.symm ▸ hy)
  have g3 : x ⊔ y ≠ m := fun c => h (c.symm ▸ mQ)
  have g4 : x ⊔ y ≠ j := fun c => h (c.symm ▸ jQ)
  refine ⟨![m, x, y, j, x ⊔ y], List.nodup_ofFn.1 ?_⟩
  simp [a, b, c.symm, d.symm, e, f, g1.symm, g2.symm, g3.symm, g4.symm]

private lemma five {L : Type*} [Lattice L] (Q : Set L) (hQ : InducedLattice Q)
    (h : ¬ (SupClosed Q ∧ InfClosed Q)) : ∃ f : Fin 5 → L, Function.Injective f := by
  rcases not_and_or.1 h with h | h
  · simp only [SupClosed, not_forall] at h
    obtain ⟨x, hx, y, hy, h⟩ := h
    exact five_of_sup Q hQ x y hx hy h
  · simp only [InfClosed, not_forall] at h
    obtain ⟨x, hx, y, hy, h⟩ := h
    have d : InducedLattice (L := Lᵒᵈ) (OrderDual.ofDual ⁻¹' Q) := fun a ha b hb =>
      ⟨(hQ _ ha _ hb).2, (hQ _ ha _ hb).1⟩
    obtain ⟨f, hf⟩ := five_of_sup (L := Lᵒᵈ) _ d (OrderDual.toDual x) (OrderDual.toDual y) hx hy h
    exact ⟨fun i => OrderDual.ofDual (f i), fun i j e => hf e⟩

abbrev V4 := Multiplicative (ZMod 2 × ZMod 2)

private def va : V4 := Multiplicative.ofAdd (1, 0)
private def vb : V4 := Multiplicative.ofAdd (0, 1)

private lemma sq_V4 (x : V4) : x * x = 1 := by revert x; decide

private lemma mem_V (g x : V4) : x ∈ zpowers g ↔ x = 1 ∨ x = g := mem_inv2 g (sq_V4 g) x

private lemma top_V4 (H : Subgroup V4) (g h : V4) (hg : g ∈ H) (hh : h ∈ H) (g1 : g ≠ 1)
    (h1 : h ≠ 1) (gh : g ≠ h) : H = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have : ∀ g h x : V4, g ≠ 1 → h ≠ 1 → g ≠ h → x = 1 ∨ x = g ∨ x = h ∨ x = g * h := by decide
  rcases this g h x g1 h1 gh with rfl | rfl | rfl | rfl
  · exact one_mem _
  · exact hg
  · exact hh
  · exact mul_mem hg hh

private lemma five_subgroups (H : Subgroup V4) :
    H = ⊥ ∨ H = zpowers va ∨ H = zpowers vb ∨ H = zpowers (va * vb) ∨ H = ⊤ := by
  by_cases h : H = ⊥
  · exact Or.inl h
  obtain ⟨g, hg, g1⟩ := (bot_or_exists_ne_one H).resolve_left h
  by_cases ht : H = zpowers g
  · have : ∀ g : V4, g ≠ 1 → g = va ∨ g = vb ∨ g = va * vb := by decide
    rcases this g g1 with rfl | rfl | rfl
    · exact Or.inr (Or.inl ht)
    · exact Or.inr (Or.inr (Or.inl ht))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ht)))
  · have : ∃ k ∈ H, k ∉ zpowers g := by
      by_contra c
      push Not at c
      exact ht (le_antisymm c (zpowers_le.2 hg))
    obtain ⟨k, hk, kg⟩ := this
    rw [mem_V, not_or] at kg
    exact Or.inr (Or.inr (Or.inr (Or.inr (top_V4 H g k hg hk g1 kg.1 (Ne.symm kg.2)))))

private lemma V_pair (g h : V4) (g1 : g ≠ 1) (h1 : h ≠ 1) (gh : g ≠ h) :
    zpowers g ⊓ zpowers h = ⊥ ∧ zpowers g ⊔ zpowers h = ⊤ := by
  constructor
  · rw [eq_bot_iff]
    rintro x ⟨hx, hy⟩
    rw [mem_bot]
    rcases (mem_V _ _).1 hx with c | rfl
    · exact c
    rcases (mem_V _ _).1 hy with c | c
    · exact c
    · exact absurd c gh
  · exact top_V4 _ g h (Subgroup.mem_sup_left (mem_zpowers _)) (Subgroup.mem_sup_right (mem_zpowers _)) g1 h1 gh

private lemma four_in_five :
    let s : Set (WithTop (Bool × Bool)) :=
      {WithTop.some (false, false), WithTop.some (true, false), WithTop.some (false, true), ⊤}
    Nat.card (WithTop (Bool × Bool)) = 5 ∧ s.ncard = 4 ∧ InducedLattice s ∧ ¬ SupClosed s ∧
      ∃ x ∈ s, ∃ y ∈ s, ∃ j ∈ s, x ≤ j ∧ y ≤ j ∧ (∀ u ∈ s, x ≤ u → y ≤ u → j ≤ u) ∧
        x ⊔ y < j := by
  intro s
  let t : Finset (WithTop (Bool × Bool)) :=
    {WithTop.some (false, false), WithTop.some (true, false), WithTop.some (false, true), ⊤}
  have es : s = (t : Set _) := by simp [s, t]
  rw [es]
  let _ : DecidableRel (α := WithTop (Bool × Bool)) (· ≤ ·) := fun a b =>
    match a, b with
    | _, none => isTrue le_top
    | none, some y => isFalse (WithTop.not_top_le_coe y)
    | some x, some y => decidable_of_iff (x ≤ y) WithTop.coe_le_coe.symm
  have a : (WithTop.some (true, false) : WithTop (Bool × Bool)) ∈ t := by decide
  have b : (WithTop.some (false, true) : WithTop (Bool × Bool)) ∈ t := by decide
  refine ⟨?_, ?_, ?_, ?_, _, a, _, b, ⊤, by decide, le_top, le_top, by decide, ?_⟩
  · have : Nat.card (WithTop (Bool × Bool)) = Nat.card (Option (Bool × Bool)) := rfl
    rw [this, Nat.card_eq_fintype_card]; decide
  · rw [Set.ncard_coe_finset]; decide
  · have : ∀ x ∈ t, ∀ y ∈ t,
        (∃ j ∈ t, x ≤ j ∧ y ≤ j ∧ ∀ u ∈ t, x ≤ u → y ≤ u → j ≤ u) ∧
        (∃ m ∈ t, m ≤ x ∧ m ≤ y ∧ ∀ u ∈ t, u ≤ x → u ≤ y → u ≤ m) := by decide
    exact this
  · intro h
    have c := h (Finset.mem_coe.2 a) (Finset.mem_coe.2 b)
    rw [Finset.mem_coe] at c
    revert c
    decide
  · rw [← WithTop.coe_sup]
    exact WithTop.coe_lt_top _

/-- grp.order.false-sublattice-is-subposet-lattice.witness -/
theorem sublattice_is_subposet_lattice :
    (let Q : Set (Set V4) := Set.range ((↑) : Subgroup V4 → Set V4)
     let A := zpowers va
     let B := zpowers vb
     let C := zpowers (va * vb)
     (∀ H : Subgroup V4, H = ⊥ ∨ H = A ∨ H = B ∨ H = C ∨ H = ⊤) ∧
     [⊥, A, B, C, ⊤].Nodup ∧
     A ⊓ B = ⊥ ∧ A ⊓ C = ⊥ ∧ B ⊓ C = ⊥ ∧ A ⊔ B = ⊤ ∧ A ⊔ C = ⊤ ∧ B ⊔ C = ⊤ ∧
     InducedLattice Q ∧ (A : Set V4) ∪ B = {1, va, vb} ∧ (A : Set V4) ∪ B ∉ Q ∧
     ¬ SupClosed Q) ∧
    (let P : Finset ℕ := {1, 2, 3, 4, 12}
     P ⊆ Nat.divisors 12 ∧
     (∀ x ∈ P, ∀ y ∈ P,
       (∃ j ∈ P, x ∣ j ∧ y ∣ j ∧ ∀ u ∈ P, x ∣ u → y ∣ u → j ∣ u) ∧
       (∃ m ∈ P, m ∣ x ∧ m ∣ y ∧ ∀ u ∈ P, u ∣ x → u ∣ y → u ∣ m)) ∧
     Nat.lcm 2 3 = 6 ∧ 6 ∈ Nat.divisors 12 ∧ 6 ∉ P) ∧
    (∀ (L : Type*) [Lattice L] (Q : Set L), InducedLattice Q →
      ¬ (SupClosed Q ∧ InfClosed Q) → ∃ f : Fin 5 → L, Function.Injective f) ∧
    (let s : Set (WithTop (Bool × Bool)) :=
       {WithTop.some (false, false), WithTop.some (true, false), WithTop.some (false, true), ⊤}
     Nat.card (WithTop (Bool × Bool)) = 5 ∧ s.ncard = 4 ∧
       InducedLattice s ∧ ¬ SupClosed s) ∧
    (∃ (L : Type) (_ : Lattice L) (Q : Set L), InducedLattice Q ∧
      ∃ x ∈ Q, ∃ y ∈ Q, ∃ j ∈ Q, x ≤ j ∧ y ≤ j ∧ (∀ u ∈ Q, x ≤ u → y ≤ u → j ≤ u) ∧
        x ⊔ y < j) ∧
    (∃ (L : Type) (_ : Lattice L) (Q : Set L), InducedLattice Q ∧
      ∃ x ∈ Q, ∃ y ∈ Q, ∃ m ∈ Q, m ≤ x ∧ m ≤ y ∧ (∀ u ∈ Q, u ≤ x → u ≤ y → u ≤ m) ∧
        m < x ⊓ y) ∧
    ¬ (∀ (L : Type) [Lattice L] (Q : Set L), InducedLattice Q → SupClosed Q ∧ InfClosed Q) := by
  obtain ⟨c5, c4, ind4, ns4, joinlt⟩ := four_in_five
  have ex : ∃ Q : Set (WithTop (Bool × Bool)), Nat.card (WithTop (Bool × Bool)) = 5 ∧
      InducedLattice Q ∧ ¬ SupClosed Q := ⟨_, c5, ind4, ns4⟩
  have v1 : va ≠ 1 := by decide
  have v2 : vb ≠ 1 := by decide
  have v3 : va * vb ≠ 1 := by decide
  have n12 : va ≠ vb := by decide
  have n13 : va ≠ va * vb := by decide
  have n23 : vb ≠ va * vb := by decide
  have pAB := V_pair _ _ v1 v2 n12
  have pAC := V_pair _ _ v1 v3 n13
  have pBC := V_pair _ _ v2 v3 n23
  have union : ((zpowers va : Subgroup V4) : Set V4) ∪ (zpowers vb : Subgroup V4) = {1, va, vb} := by
    ext x
    simp only [Set.mem_union, SetLike.mem_coe, mem_V, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have notin : ((zpowers va : Subgroup V4) : Set V4) ∪ (zpowers vb : Subgroup V4) ∉
      Set.range ((↑) : Subgroup V4 → Set V4) := by
    rintro ⟨H, hH⟩
    rw [union] at hH
    have a : va ∈ H := by rw [← SetLike.mem_coe, hH]; simp
    have b : vb ∈ H := by rw [← SetLike.mem_coe, hH]; simp
    have : va * vb ∈ (H : Set V4) := mul_mem a b
    rw [hH] at this
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
    exact absurd this (by decide)
  have ind : InducedLattice (Set.range ((↑) : Subgroup V4 → Set V4)) := by
    rintro _ ⟨H, rfl⟩ _ ⟨K, rfl⟩
    refine ⟨⟨_, ⟨H ⊔ K, rfl⟩, SetLike.coe_subset_coe.2 le_sup_left,
      SetLike.coe_subset_coe.2 le_sup_right, ?_⟩,
      ⟨_, ⟨H ⊓ K, rfl⟩, SetLike.coe_subset_coe.2 inf_le_left,
      SetLike.coe_subset_coe.2 inf_le_right, ?_⟩⟩
    · rintro _ ⟨M, rfl⟩ a b
      exact SetLike.coe_subset_coe.2
        (sup_le (SetLike.coe_subset_coe.1 a) (SetLike.coe_subset_coe.1 b))
    · rintro _ ⟨M, rfl⟩ a b
      exact SetLike.coe_subset_coe.2
        (le_inf (SetLike.coe_subset_coe.1 a) (SetLike.coe_subset_coe.1 b))
  have nd : [⊥, zpowers va, zpowers vb, zpowers (va * vb), ⊤].Nodup := by
    have ne_bot : ∀ g : V4, g ≠ 1 → (⊥ : Subgroup V4) ≠ zpowers g :=
      fun g g1 h => g1 (zpowers_eq_bot.1 h.symm)
    have ne_top : ∀ g h : V4, h ≠ 1 → h ≠ g → zpowers g ≠ (⊤ : Subgroup V4) := by
      intro g h h1 hg c
      have : h ∈ zpowers g := c ▸ mem_top _
      rcases (mem_V _ _).1 this with d | d
      exacts [h1 d, hg d]
    have ne : ∀ g h : V4, g ≠ 1 → g ≠ h → zpowers g ≠ zpowers h := by
      intro g h g1 gh c
      have : g ∈ zpowers h := c ▸ mem_zpowers g
      rcases (mem_V _ _).1 this with d | d
      exacts [g1 d, gh d]
    have bt : (⊥ : Subgroup V4) ≠ ⊤ := by
      intro c
      have : va ∈ (⊥ : Subgroup V4) := c ▸ mem_top _
      exact v1 (mem_bot.1 this)
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨ne_bot _ v1, ne_bot _ v2, ne_bot _ v3, bt⟩,
      ⟨ne _ _ v1 n12, ne _ _ v1 n13, ne_top _ _ v2 n12.symm⟩,
      ⟨ne _ _ v2 n23, ne_top _ _ v1 n12⟩, ne_top _ _ v1 n13⟩
  have nsup : ¬ SupClosed (Set.range ((↑) : Subgroup V4 → Set V4)) :=
    fun h => notin (h ⟨_, rfl⟩ ⟨_, rfl⟩)
  refine ⟨⟨five_subgroups, nd, pAB.1, pAC.1, pBC.1, pAB.2, pAC.2, pBC.2, ind, union, notin, nsup⟩,
    ?_, fun L _ Q => five Q, ⟨c5, c4, ind4, ns4⟩, ⟨_, inferInstance, _, ind4, joinlt⟩, ?_,
    fun h => ?_⟩
  · intro P
    exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · -- the same example upside down: the meet in `Q` is strictly below the meet in `L`
    obtain ⟨x, hx, y, hy, j, hj, xj, yj, least, lt⟩ := joinlt
    refine ⟨(WithTop (Bool × Bool))ᵒᵈ, inferInstance, OrderDual.ofDual ⁻¹'
      ({WithTop.some (false, false), WithTop.some (true, false), WithTop.some (false, true), ⊤} :
        Set (WithTop (Bool × Bool))), ?_,
      OrderDual.toDual x, hx, OrderDual.toDual y, hy, OrderDual.toDual j, hj, xj, yj,
      fun u hu a b => least _ hu a b, lt⟩
    intro a ha b hb
    obtain ⟨⟨p, pQ, p1, p2, p3⟩, ⟨q, qQ, q1, q2, q3⟩⟩ := ind4 _ ha _ hb
    exact ⟨⟨OrderDual.toDual q, qQ, q1, q2, fun u hu c d => q3 _ hu c d⟩,
      ⟨OrderDual.toDual p, pQ, p1, p2, fun u hu c d => p3 _ hu c d⟩⟩
  · obtain ⟨Q, -, hQ, ns⟩ := ex
    exact ns (h _ Q hQ).1

/-! ### The supremum depends on the ambient poset -/

/-- grp.order.false-supremum-independent-of-ambient.witness -/
theorem supremum_independent_of_ambient :
    (let H := zpowers va
     let K := zpowers vb
     IsLUB ({(H : Set V4), (K : Set V4)} : Set (Set V4)) {1, va, vb} ∧
     ({1, va, vb} : Set V4).ncard = 3 ∧ Nat.card V4 = 4 ∧ va * vb ∉ ({1, va, vb} : Set V4) ∧
     (∀ M : Subgroup V4, Nat.card M ≠ 3) ∧
     (∀ M : Subgroup V4, H ≤ M → K ≤ M → M = ⊤) ∧
     IsLUB ({H, K} : Set (Subgroup V4)) ⊤) ∧
    (∀ (P : Type*) [PartialOrder P] (Q : Set P) (S : Set Q) (a : P) (ha : a ∈ Q),
      IsLUB (Subtype.val '' S) a → IsLUB S ⟨a, ha⟩) ∧
    ¬ (∀ (P : Type) [PartialOrder P] (Q : Set P) (S : Set Q) (a : P) (b : Q),
      IsLUB (Subtype.val '' S) a → IsLUB S b → (b : P) = a) := by
  have v1 : va ≠ 1 := by decide
  have v2 : vb ≠ 1 := by decide
  have n12 : va ≠ vb := by decide
  have card4 : Nat.card V4 = 4 := by rw [Nat.card_eq_fintype_card]; rfl
  have union : ((zpowers va : Subgroup V4) : Set V4) ∪ (zpowers vb : Subgroup V4) = {1, va, vb} := by
    ext x
    simp only [Set.mem_union, SetLike.mem_coe, mem_V, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have three : ({1, va, vb} : Set V4).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem, Set.ncard_pair n12]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨v1.symm, v2.symm⟩
  have lub : IsLUB ({((zpowers va : Subgroup V4) : Set V4), ((zpowers vb : Subgroup V4) : Set V4)}
      : Set (Set V4)) {1, va, vb} := by
    rw [← union]; exact isLUB_pair
  have only : ∀ M : Subgroup V4, zpowers va ≤ M → zpowers vb ≤ M → M = ⊤ := by
    intro M a b
    exact top_V4 M va vb (a (mem_zpowers _)) (b (mem_zpowers _)) v1 v2 n12
  have lubG : IsLUB ({zpowers va, zpowers vb} : Set (Subgroup V4)) ⊤ := by
    have j : zpowers va ⊔ zpowers vb = ⊤ := only _ le_sup_left le_sup_right
    rw [← j]; exact isLUB_pair
  refine ⟨⟨lub, three, card4, ?_, ?_, only, lubG⟩, ?_, ?_⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; decide
  · intro M h
    have := card_subgroup_dvd_card M
    rw [h, card4] at this
    omega
  · intro P _ Q S a ha h
    refine ⟨fun s hs => h.1 ⟨s, hs, rfl⟩, fun u hu => h.2 ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact hu hs
  · intro h
    let Q : Set (Set V4) := Set.range ((↑) : Subgroup V4 → Set V4)
    let h' : Q := ⟨_, zpowers va, rfl⟩
    let k' : Q := ⟨_, zpowers vb, rfl⟩
    let t : Q := ⟨_, ⊤, rfl⟩
    have e : Subtype.val '' ({h', k'} : Set Q) =
        {((zpowers va : Subgroup V4) : Set V4), ((zpowers vb : Subgroup V4) : Set V4)} := by
      rw [Set.image_pair]
    have lt : IsLUB ({h', k'} : Set Q) t := by
      refine ⟨fun s _ => ?_, fun u hu => ?_⟩
      · show (s : Set V4) ⊆ ((⊤ : Subgroup V4) : Set V4)
        intro x _; exact mem_top x
      · obtain ⟨M, hM⟩ := u.2
        have a : h' ≤ u := hu (Set.mem_insert _ _)
        have b : k' ≤ u := hu (Set.mem_insert_of_mem _ rfl)
        change (h' : Set V4) ≤ (u : Set V4) at a
        change (k' : Set V4) ≤ (u : Set V4) at b
        change ((⊤ : Subgroup V4) : Set V4) ≤ (u : Set V4)
        rw [← hM] at a b ⊢
        rw [only M (SetLike.coe_subset_coe.1 a) (SetLike.coe_subset_coe.1 b)]
    have := h (Set V4) Q {h', k'} {1, va, vb} t (e ▸ lub) lt
    change ((⊤ : Subgroup V4) : Set V4) = {1, va, vb} at this
    have m : va * vb ∈ ({1, va, vb} : Set V4) := this ▸ mem_top _
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at m
    exact absurd m (by decide)

/-! ### A total order with a least element need not be a well order -/

/-- grp.order.false-total-order-with-least-element.witness -/
theorem total_order_with_least_element :
    (∃ z : {q : ℚ // 0 ≤ q}, ∀ q, z ≤ q) ∧
    (∃ S : Set {q : ℚ // 0 ≤ q}, S = {q | 0 < q.1} ∧ S.Nonempty ∧ ∀ q ∈ S, ∃ r ∈ S, r < q) ∧
    ¬ WellFoundedLT {q : ℚ // 0 ≤ q} ∧
    ¬ (∀ (α : Type) [LinearOrder α], (∃ z : α, ∀ a, z ≤ a) → WellFoundedLT α) := by
  have z : ∃ z : {q : ℚ // 0 ≤ q}, ∀ q, z ≤ q := ⟨⟨0, le_refl 0⟩, fun q => q.2⟩
  have ne : ({q | 0 < q.1} : Set {q : ℚ // 0 ≤ q}).Nonempty :=
    ⟨⟨1, zero_le_one⟩, show (0 : ℚ) < 1 from one_pos⟩
  have no : ∀ q ∈ ({q | 0 < q.1} : Set {q : ℚ // 0 ≤ q}),
      ∃ r ∈ ({q | 0 < q.1} : Set {q : ℚ // 0 ≤ q}), r < q := by
    intro q hq
    have hq : 0 < q.1 := hq
    refine ⟨⟨q.1 / 2, (half_pos hq).le⟩, half_pos hq, ?_⟩
    exact Subtype.coe_lt_coe.1 (half_lt_self hq)
  have nwf : ¬ WellFoundedLT {q : ℚ // 0 ≤ q} := by
    intro h
    obtain ⟨m, hm, min⟩ := WellFounded.has_min h _ ne
    obtain ⟨r, hr, lt⟩ := no m hm
    exact min r hr lt
  exact ⟨z, ⟨_, rfl, ne, no⟩, nwf, fun h => nwf (h _ z)⟩

end Arche.Lessons.Sol.L2.B9

import Mathlib

/-!
Certificates for the worked solutions of the exercises on cyclic groups
(`x.grp.foundations.cyclic-groups.06` to `.16`).
-/

namespace Arche.Lessons.Sol.L1.B15

open Subgroup

/-! ### Exercise 6 -/

theorem cyc_of_gen {n : ℕ} (g : (ZMod n)ˣ) (N : ℕ)
    (h : ∀ x : (ZMod n)ˣ, ∃ k : Fin N, x = g ^ (k : ℕ)) :
    (∀ x : (ZMod n)ˣ, x ∈ zpowers g) ∧ IsCyclic (ZMod n)ˣ := by
  have h' : ∀ x : (ZMod n)ˣ, x ∈ zpowers g := by
    intro x
    obtain ⟨k, hk⟩ := h x
    rw [hk]
    exact pow_mem (mem_zpowers g) _
  exact ⟨h', ⟨g, h'⟩⟩

theorem not_cyc {n : ℕ} [NeZero n] (m : ℕ) (hm : 0 < m) (h : ∀ x : (ZMod n)ˣ, x ^ m = 1)
    (hlt : m < Nat.totient n) : ¬ IsCyclic (ZMod n)ˣ := by
  intro hc
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod n)ˣ)
  have h1 := orderOf_le_of_pow_eq_one hm (h g)
  rw [hg, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient] at h1
  omega

set_option maxRecDepth 100000 in
/-- `x.grp.foundations.cyclic-groups.06.solution`: the cyclic cases, with the named generators. -/
theorem units_cyclic_cases :
    (∀ x : (ZMod 2)ˣ, x ∈ zpowers (1 : (ZMod 2)ˣ)) ∧
    (∃ g : (ZMod 3)ˣ, (g : ZMod 3) = 2 ∧ ∀ x, x ∈ zpowers g) ∧
    (∃ g : (ZMod 4)ˣ, (g : ZMod 4) = 3 ∧ ∀ x, x ∈ zpowers g) ∧
    (∃ g : (ZMod 5)ˣ, (g : ZMod 5) = 2 ∧ ∀ x, x ∈ zpowers g) ∧
    (∃ g : (ZMod 6)ˣ, (g : ZMod 6) = 5 ∧ ∀ x, x ∈ zpowers g) ∧
    (∃ g : (ZMod 7)ˣ, (g : ZMod 7) = 3 ∧ ∀ x, x ∈ zpowers g) ∧
    (∃ g : (ZMod 9)ˣ, (g : ZMod 9) = 2 ∧ ∀ x, x ∈ zpowers g) ∧
    (∃ g : (ZMod 10)ˣ, (g : ZMod 10) = 3 ∧ ∀ x, x ∈ zpowers g) ∧
    (∃ g : (ZMod 11)ˣ, (g : ZMod 11) = 2 ∧ ∀ x, x ∈ zpowers g) ∧
    (∃ g : (ZMod 13)ˣ, (g : ZMod 13) = 2 ∧ ∀ x, x ∈ zpowers g) ∧
    (∃ g : (ZMod 14)ˣ, (g : ZMod 14) = 3 ∧ ∀ x, x ∈ zpowers g) ∧
    (∃ g : (ZMod 17)ˣ, (g : ZMod 17) = 3 ∧ ∀ x, x ∈ zpowers g) ∧
    (∃ g : (ZMod 18)ˣ, (g : ZMod 18) = 5 ∧ ∀ x, x ∈ zpowers g) ∧
    (∃ g : (ZMod 19)ˣ, (g : ZMod 19) = 2 ∧ ∀ x, x ∈ zpowers g) := by
  refine ⟨(cyc_of_gen 1 1 (by decide)).1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨ZMod.unitOfCoprime 2 (by decide), rfl, (cyc_of_gen _ 2 (by decide)).1⟩
  · exact ⟨ZMod.unitOfCoprime 3 (by decide), rfl, (cyc_of_gen _ 2 (by decide)).1⟩
  · exact ⟨ZMod.unitOfCoprime 2 (by decide), rfl, (cyc_of_gen _ 4 (by decide)).1⟩
  · exact ⟨ZMod.unitOfCoprime 5 (by decide), rfl, (cyc_of_gen _ 2 (by decide)).1⟩
  · exact ⟨ZMod.unitOfCoprime 3 (by decide), rfl, (cyc_of_gen _ 6 (by decide)).1⟩
  · exact ⟨ZMod.unitOfCoprime 2 (by decide), rfl, (cyc_of_gen _ 6 (by decide)).1⟩
  · exact ⟨ZMod.unitOfCoprime 3 (by decide), rfl, (cyc_of_gen _ 4 (by decide)).1⟩
  · exact ⟨ZMod.unitOfCoprime 2 (by decide), rfl, (cyc_of_gen _ 10 (by decide)).1⟩
  · exact ⟨ZMod.unitOfCoprime 2 (by decide), rfl, (cyc_of_gen _ 12 (by decide)).1⟩
  · exact ⟨ZMod.unitOfCoprime 3 (by decide), rfl, (cyc_of_gen _ 6 (by decide)).1⟩
  · exact ⟨ZMod.unitOfCoprime 3 (by decide), rfl, (cyc_of_gen _ 16 (by decide)).1⟩
  · exact ⟨ZMod.unitOfCoprime 5 (by decide), rfl, (cyc_of_gen _ 6 (by decide)).1⟩
  · exact ⟨ZMod.unitOfCoprime 2 (by decide), rfl, (cyc_of_gen _ 18 (by decide)).1⟩

theorem ord_two {n : ℕ} (x : (ZMod n)ˣ) (h1 : x ^ 2 = 1) (h2 : x ≠ 1) : orderOf x = 2 :=
  orderOf_eq_prime h1 h2

theorem ord_four {n : ℕ} (x : (ZMod n)ˣ) (h1 : x ^ 4 = 1) (h2 : x ^ 2 ≠ 1) : orderOf x = 4 :=
  orderOf_eq_prime_pow (p := 2) (n := 1) h2 h1

set_option maxRecDepth 100000 in
/-- `x.grp.foundations.cyclic-groups.06.solution`: the verdicts for every `2 ≤ n ≤ 20`, and the
largest order in the non-cyclic cases. -/
theorem units_cyclic_iff :
    (∀ n : ℕ, 2 ≤ n → n ≤ 20 →
      (IsCyclic (ZMod n)ˣ ↔ n ≠ 8 ∧ n ≠ 12 ∧ n ≠ 15 ∧ n ≠ 16 ∧ n ≠ 20)) ∧
    ((∀ x : (ZMod 8)ˣ, orderOf x ≤ 2) ∧ ∃ x : (ZMod 8)ˣ, orderOf x = 2) ∧
    ((∀ x : (ZMod 12)ˣ, orderOf x ≤ 2) ∧ ∃ x : (ZMod 12)ˣ, orderOf x = 2) ∧
    ((∀ x : (ZMod 15)ˣ, orderOf x ≤ 4) ∧ ∃ x : (ZMod 15)ˣ, orderOf x = 4) ∧
    ((∀ x : (ZMod 16)ˣ, orderOf x ≤ 4) ∧ ∃ x : (ZMod 16)ˣ, orderOf x = 4) ∧
    ((∀ x : (ZMod 20)ˣ, orderOf x ≤ 4) ∧ ∃ x : (ZMod 20)ˣ, orderOf x = 4) := by
  have h8 : ∀ x : (ZMod 8)ˣ, x ^ 2 = 1 := by decide
  have h12 : ∀ x : (ZMod 12)ˣ, x ^ 2 = 1 := by decide
  have h15 : ∀ x : (ZMod 15)ˣ, x ^ 4 = 1 := by decide
  have h16 : ∀ x : (ZMod 16)ˣ, x ^ 4 = 1 := by decide
  have h20 : ∀ x : (ZMod 20)ˣ, x ^ 4 = 1 := by decide
  obtain ⟨c2, c3, c4, c5, c6, c7, c9, c10, c11, c13, c14, c17, c18, c19⟩ := units_cyclic_cases
  have mk : ∀ {n : ℕ}, (∃ g : (ZMod n)ˣ, ∀ x, x ∈ zpowers g) → IsCyclic (ZMod n)ˣ :=
    fun ⟨g, hg⟩ => ⟨g, hg⟩
  have mk' : ∀ {n : ℕ} (a : ZMod n), (∃ g : (ZMod n)ˣ, (g : ZMod n) = a ∧ ∀ x, x ∈ zpowers g) →
      IsCyclic (ZMod n)ˣ := fun _ ⟨g, _, hg⟩ => ⟨g, hg⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn hn'
    interval_cases n
    · exact iff_of_true (mk ⟨1, c2⟩) (by decide)
    · exact iff_of_true (mk' _ c3) (by decide)
    · exact iff_of_true (mk' _ c4) (by decide)
    · exact iff_of_true (mk' _ c5) (by decide)
    · exact iff_of_true (mk' _ c6) (by decide)
    · exact iff_of_true (mk' _ c7) (by decide)
    · exact iff_of_false (not_cyc 2 (by norm_num) h8 (by decide)) (by decide)
    · exact iff_of_true (mk' _ c9) (by decide)
    · exact iff_of_true (mk' _ c10) (by decide)
    · exact iff_of_true (mk' _ c11) (by decide)
    · exact iff_of_false (not_cyc 2 (by norm_num) h12 (by decide)) (by decide)
    · exact iff_of_true (mk' _ c13) (by decide)
    · exact iff_of_true (mk' _ c14) (by decide)
    · exact iff_of_false (not_cyc 4 (by norm_num) h15 (by decide)) (by decide)
    · exact iff_of_false (not_cyc 4 (by norm_num) h16 (by decide)) (by decide)
    · exact iff_of_true (mk' _ c17) (by decide)
    · exact iff_of_true (mk' _ c18) (by decide)
    · exact iff_of_true (mk' _ c19) (by decide)
    · exact iff_of_false (not_cyc 4 (by norm_num) h20 (by decide)) (by decide)
  · exact ⟨fun x => orderOf_le_of_pow_eq_one (by norm_num) (h8 x),
      ZMod.unitOfCoprime 3 (by decide), ord_two _ (h8 _) (by decide)⟩
  · exact ⟨fun x => orderOf_le_of_pow_eq_one (by norm_num) (h12 x),
      ZMod.unitOfCoprime 5 (by decide), ord_two _ (h12 _) (by decide)⟩
  · exact ⟨fun x => orderOf_le_of_pow_eq_one (by norm_num) (h15 x),
      ZMod.unitOfCoprime 2 (by decide), ord_four _ (h15 _) (by decide)⟩
  · exact ⟨fun x => orderOf_le_of_pow_eq_one (by norm_num) (h16 x),
      ZMod.unitOfCoprime 3 (by decide), ord_four _ (h16 _) (by decide)⟩
  · exact ⟨fun x => orderOf_le_of_pow_eq_one (by norm_num) (h20 x),
      ZMod.unitOfCoprime 3 (by decide), ord_four _ (h20 _) (by decide)⟩

/-- `x.grp.foundations.cyclic-groups.06.solution`. -/
theorem solution06 :
    (∀ n : ℕ, 2 ≤ n → n ≤ 20 →
      (IsCyclic (ZMod n)ˣ ↔ n ≠ 8 ∧ n ≠ 12 ∧ n ≠ 15 ∧ n ≠ 16 ∧ n ≠ 20)) ∧
    ((∀ x : (ZMod 2)ˣ, x ∈ zpowers (1 : (ZMod 2)ˣ)) ∧
    (∃ g : (ZMod 3)ˣ, (g : ZMod 3) = 2 ∧ ∀ x, x ∈ zpowers g) ∧
    (∃ g : (ZMod 4)ˣ, (g : ZMod 4) = 3 ∧ ∀ x, x ∈ zpowers g) ∧
    (∃ g : (ZMod 5)ˣ, (g : ZMod 5) = 2 ∧ ∀ x, x ∈ zpowers g) ∧
    (∃ g : (ZMod 6)ˣ, (g : ZMod 6) = 5 ∧ ∀ x, x ∈ zpowers g) ∧
    (∃ g : (ZMod 7)ˣ, (g : ZMod 7) = 3 ∧ ∀ x, x ∈ zpowers g) ∧
    (∃ g : (ZMod 9)ˣ, (g : ZMod 9) = 2 ∧ ∀ x, x ∈ zpowers g) ∧
    (∃ g : (ZMod 10)ˣ, (g : ZMod 10) = 3 ∧ ∀ x, x ∈ zpowers g) ∧
    (∃ g : (ZMod 11)ˣ, (g : ZMod 11) = 2 ∧ ∀ x, x ∈ zpowers g) ∧
    (∃ g : (ZMod 13)ˣ, (g : ZMod 13) = 2 ∧ ∀ x, x ∈ zpowers g) ∧
    (∃ g : (ZMod 14)ˣ, (g : ZMod 14) = 3 ∧ ∀ x, x ∈ zpowers g) ∧
    (∃ g : (ZMod 17)ˣ, (g : ZMod 17) = 3 ∧ ∀ x, x ∈ zpowers g) ∧
    (∃ g : (ZMod 18)ˣ, (g : ZMod 18) = 5 ∧ ∀ x, x ∈ zpowers g) ∧
    (∃ g : (ZMod 19)ˣ, (g : ZMod 19) = 2 ∧ ∀ x, x ∈ zpowers g)) ∧
    (((∀ x : (ZMod 8)ˣ, orderOf x ≤ 2) ∧ ∃ x : (ZMod 8)ˣ, orderOf x = 2) ∧
    ((∀ x : (ZMod 12)ˣ, orderOf x ≤ 2) ∧ ∃ x : (ZMod 12)ˣ, orderOf x = 2) ∧
    ((∀ x : (ZMod 15)ˣ, orderOf x ≤ 4) ∧ ∃ x : (ZMod 15)ˣ, orderOf x = 4) ∧
    ((∀ x : (ZMod 16)ˣ, orderOf x ≤ 4) ∧ ∃ x : (ZMod 16)ˣ, orderOf x = 4) ∧
    ((∀ x : (ZMod 20)ˣ, orderOf x ≤ 4) ∧ ∃ x : (ZMod 20)ˣ, orderOf x = 4)) :=
  ⟨units_cyclic_iff.1, units_cyclic_cases, units_cyclic_iff.2⟩

/-! ### Exercise 7 -/

theorem zmod_gen_iff (n : ℕ) (g : ZMod n) :
    AddSubgroup.zmultiples g = ⊤ ↔ ∃ k : ZMod n, k * g = 1 := by
  constructor
  · intro h
    have h1 : (1 : ZMod n) ∈ AddSubgroup.zmultiples g := h ▸ AddSubgroup.mem_top _
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 h1
    exact ⟨(k : ZMod n), by rw [← zsmul_eq_mul]; exact hk⟩
  · rintro ⟨k, hk⟩
    refine (AddSubgroup.eq_top_iff' _).2 fun x => ?_
    obtain ⟨m, hm⟩ := ZMod.intCast_surjective (x * k)
    refine AddSubgroup.mem_zmultiples_iff.2 ⟨m, ?_⟩
    rw [zsmul_eq_mul, hm, mul_assoc, hk, mul_one]

theorem zmod_gens (n : ℕ) [NeZero n] (s : Finset (ZMod n))
    (h : ∀ g : ZMod n, (∃ k : ZMod n, k * g = 1) ↔ g ∈ s) :
    {g : ZMod n | AddSubgroup.zmultiples g = ⊤}.ncard = s.card := by
  have : {g : ZMod n | AddSubgroup.zmultiples g = ⊤} = (s : Set (ZMod n)) := by
    ext g
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, zmod_gen_iff, h]
  rw [this, Set.ncard_coe_finset]

theorem no_three {G : Type*} [Group G] : {g : G | zpowers g = ⊤}.ncard ≠ 3 := by
  intro h3
  set S := {g : G | zpowers g = ⊤} with hS
  have hfin : S.Finite := Set.finite_of_ncard_ne_zero (by omega)
  have hinv : ∀ g ∈ S, g⁻¹ ∈ S := by
    intro g hg
    simpa [hS, zpowers_inv] using hg
  by_cases hfix : ∃ g ∈ S, g⁻¹ = g
  · obtain ⟨g, hg, hgg⟩ := hfix
    have h2 : g * g = 1 := by
      nth_rewrite 1 [← hgg]; exact inv_mul_cancel g
    have hall : ∀ x : G, x = 1 ∨ x = g := by
      intro x
      have hx : x ∈ zpowers g := by
        have : zpowers g = ⊤ := hg
        rw [this]; trivial
      obtain ⟨k, hk⟩ := mem_zpowers_iff.1 hx
      have hg2 : g ^ (2 : ℤ) = 1 := by rw [zpow_two]; exact h2
      rcases Int.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
      · left
        rw [← hk, hm, show m + m = 2 * m by ring, zpow_mul, hg2, one_zpow]
      · right
        rw [← hk, hm, zpow_add, zpow_mul, hg2, one_zpow, one_mul, zpow_one]
    have hsub : S ⊆ {1, g} := by
      intro x _
      simpa using hall x
    have := Set.ncard_le_ncard hsub (Set.toFinite _)
    have h4 : ({1, g} : Set G).ncard ≤ 2 := by
      have := Set.ncard_insert_le (1 : G) {g}
      simpa using this
    omega
  · push Not at hfix
    obtain ⟨a, ha⟩ : S.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
    have : ¬ S ⊆ {a, a⁻¹} := by
      intro hsub
      have := Set.ncard_le_ncard hsub (Set.toFinite _)
      have h4 : ({a, a⁻¹} : Set G).ncard ≤ 2 := by
        have := Set.ncard_insert_le a {a⁻¹}
        simpa using this
      omega
    obtain ⟨b, hb, hb'⟩ := Set.not_subset.1 this
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hb'
    have hsub : ({a, a⁻¹, b, b⁻¹} : Set G) ⊆ S := by
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      exacts [ha, hinv _ ha, hb, hinv _ hb]
    have h4 : ({a, a⁻¹, b, b⁻¹} : Set G).ncard = 4 := by
      have n1 : a ≠ a⁻¹ := fun h => hfix a ha h.symm
      have n2 : a ≠ b := fun h => hb'.1 h.symm
      have n3 : a ≠ b⁻¹ := fun h => hb'.2 (by rw [h, inv_inv])
      have n4 : a⁻¹ ≠ b := fun h => hb'.2 h.symm
      have n5 : a⁻¹ ≠ b⁻¹ := fun h => n2 (inv_injective h)
      have n6 : b ≠ b⁻¹ := fun h => hfix b hb h.symm
      rw [Set.ncard_insert_of_notMem (by simp [n1, n2, n3]),
        Set.ncard_insert_of_notMem (by simp [n4, n5]), Set.ncard_pair n6]
    have := Set.ncard_le_ncard hsub hfin
    omega

/-- `x.grp.foundations.cyclic-groups.07.solution`. -/
theorem solution07 :
    ({g : ZMod 1 | AddSubgroup.zmultiples g = ⊤}.ncard = 1 ∧
     {g : ZMod 2 | AddSubgroup.zmultiples g = ⊤}.ncard = 1) ∧
    ({g : ℤ | AddSubgroup.zmultiples g = ⊤}.ncard = 2 ∧
     {g : ZMod 3 | AddSubgroup.zmultiples g = ⊤}.ncard = 2 ∧
     {g : ZMod 4 | AddSubgroup.zmultiples g = ⊤}.ncard = 2 ∧
     {g : ZMod 6 | AddSubgroup.zmultiples g = ⊤}.ncard = 2) ∧
    (∀ (G : Type*) [Group G] [IsCyclic G], {g : G | zpowers g = ⊤}.ncard ≠ 3) ∧
    ({g : ZMod 5 | AddSubgroup.zmultiples g = ⊤}.ncard = 4 ∧
     {g : ZMod 8 | AddSubgroup.zmultiples g = ⊤}.ncard = 4 ∧
     {g : ZMod 10 | AddSubgroup.zmultiples g = ⊤}.ncard = 4 ∧
     {g : ZMod 12 | AddSubgroup.zmultiples g = ⊤}.ncard = 4) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, fun G _ _ => no_three, ?_, ?_, ?_, ?_⟩
  · exact zmod_gens 1 {0} (by decide)
  · exact zmod_gens 2 {1} (by decide)
  · have : {g : ℤ | AddSubgroup.zmultiples g = ⊤} = {1, -1} := by
      ext g
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · intro h
        have h1 : (1 : ℤ) ∈ AddSubgroup.zmultiples g := h ▸ AddSubgroup.mem_top _
        rw [Int.mem_zmultiples_iff] at h1
        exact Int.isUnit_iff.1 (isUnit_of_dvd_one h1)
      · intro h
        refine (AddSubgroup.eq_top_iff' _).2 fun x => ?_
        rw [Int.mem_zmultiples_iff]
        rcases h with rfl | rfl <;> simp
    rw [this, Set.ncard_pair (by decide)]
  · exact zmod_gens 3 {1, 2} (by decide)
  · exact zmod_gens 4 {1, 3} (by decide)
  · exact zmod_gens 6 {1, 5} (by decide)
  · exact zmod_gens 5 {1, 2, 3, 4} (by decide)
  · exact zmod_gens 8 {1, 3, 5, 7} (by decide)
  · exact zmod_gens 10 {1, 3, 7, 9} (by decide)
  · exact zmod_gens 12 {1, 5, 7, 11} (by decide)

/-! ### Exercise 8 -/

theorem iso_count {G H : Type*} [Group G] [Group H] [IsCyclic G] [IsCyclic H]
    (hc : Nat.card G = Nat.card H) :
    Nat.card (G ≃* H) = {h : H | zpowers h = ⊤}.ncard := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  have gen : ∀ e : G ≃* H, zpowers (e g) = ⊤ := by
    intro e
    refine (eq_top_iff' _).2 fun y => ?_
    obtain ⟨k, hk⟩ := mem_zpowers_iff.1 (hg (e.symm y))
    refine mem_zpowers_iff.2 ⟨k, ?_⟩
    rw [← map_zpow, hk, e.apply_symm_apply]
  rw [← Nat.card_coe_set_eq]
  refine Nat.card_congr (Equiv.ofBijective (fun e => ⟨e g, gen e⟩) ⟨?_, ?_⟩)
  · intro e₁ e₂ h
    have h' : e₁ g = e₂ g := congrArg Subtype.val h
    ext x
    obtain ⟨k, hk⟩ := mem_zpowers_iff.1 (hg x)
    rw [← hk, map_zpow, map_zpow, h']
  · rintro ⟨h, hh⟩
    have hh' : ∀ y, y ∈ zpowers h := by
      intro y
      have : zpowers h = ⊤ := hh
      rw [this]; trivial
    have ho : orderOf g = orderOf h := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, orderOf_eq_card_of_forall_mem_zpowers hh', hc]
    refine ⟨mulEquivOfOrderOfEq hg hh' ho, Subtype.ext ?_⟩
    exact mulEquivOfOrderOfEq_apply_gen hg hh' ho

/-- `x.grp.foundations.cyclic-groups.08.solution`. -/
theorem solution08 :
    (∃ R : Subgroup (DihedralGroup 12), (R : Set (DihedralGroup 12)) = Set.range DihedralGroup.r ∧
      Nonempty (R ≃* (ZMod 13)ˣ)) ∧
    (∀ (G : Type*) [Group G], (∀ g : G, g ≠ 1 → zpowers g = ⊤) →
      Subsingleton G ∨ (Finite G ∧ (Nat.card G).Prime)) ∧
    (∀ (G H : Type*) [Group G] [Group H] (e : G ≃* H) (g : G),
      zpowers g = ⊤ → zpowers (e g) = ⊤) ∧
    (∃ e₁ e₂ : Multiplicative (ZMod 3) ≃* Multiplicative (ZMod 3), e₁ ≠ e₂) ∧
    (∀ (G H : Type*) [Group G] [Group H] [IsCyclic G] [IsCyclic H], Nat.card G = Nat.card H →
      Nat.card (G ≃* H) = {h : H | zpowers h = ⊤}.ncard ∧
      (Nat.card H = 1 ∨ Nat.card H = 2 → Nat.card (G ≃* H) = 1)) ∧
    (∃ A : GL (Fin 2) ℝ, (A : Matrix (Fin 2) (Fin 2) ℝ) = !![0, -1; 1, 0] ∧
      Nonempty (zpowers A ≃* (ZMod 5)ˣ)) := by
  have c13 : IsCyclic (ZMod 13)ˣ := units_cyclic_iff.1 13 (by norm_num) (by norm_num) |>.2
    (by norm_num)
  have c5 : IsCyclic (ZMod 5)ˣ := units_cyclic_iff.1 5 (by norm_num) (by norm_num) |>.2
    (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨zpowers (DihedralGroup.r 1), ?_, ⟨mulEquivOfCyclicCardEq ?_⟩⟩
    · ext x
      constructor
      · intro hx
        obtain ⟨k, hk⟩ := mem_zpowers_iff.1 hx
        exact ⟨k, by rw [← hk, DihedralGroup.r_one_zpow]⟩
      · rintro ⟨i, rfl⟩
        obtain ⟨k, rfl⟩ := ZMod.intCast_surjective i
        exact mem_zpowers_iff.2 ⟨k, by rw [DihedralGroup.r_one_zpow]⟩
    · rw [Nat.card_zpowers, DihedralGroup.orderOf_r_one, Nat.card_eq_fintype_card,
        ZMod.card_units_eq_totient]
      decide
  · intro G _ h
    rcases subsingleton_or_nontrivial G with hs | hn
    · exact Or.inl hs
    right
    obtain ⟨g, hg⟩ := exists_ne (1 : G)
    have : IsCyclic G := ⟨g, fun x => by
      have := h g hg
      show x ∈ zpowers g
      rw [this]; trivial⟩
    let : CommGroup G := IsCyclic.commGroup
    have : IsSimpleGroup G := by
      refine { eq_bot_or_eq_top_of_normal := fun K _ => ?_ }
      rcases K.bot_or_exists_ne_one with hK | ⟨x, hx, hx1⟩
      · exact Or.inl hK
      · right
        rw [eq_top_iff, ← h x hx1]
        exact (zpowers_le).2 hx
    have hp : (Nat.card G).Prime := IsSimpleGroup.prime_card
    exact ⟨Nat.finite_of_card_ne_zero hp.ne_zero, hp⟩
  · intro G H _ _ e g hg
    refine (eq_top_iff' _).2 fun y => ?_
    have : e.symm y ∈ zpowers g := by rw [hg]; trivial
    obtain ⟨k, hk⟩ := mem_zpowers_iff.1 this
    exact mem_zpowers_iff.2 ⟨k, by rw [← map_zpow, hk, e.apply_symm_apply]⟩
  · refine ⟨MulEquiv.refl _, MulEquiv.inv _, fun h => ?_⟩
    have := DFunLike.congr_fun h (Multiplicative.ofAdd (1 : ZMod 3))
    revert this
    decide
  · intro G H _ _ _ _ hc
    refine ⟨iso_count hc, fun h12 => ?_⟩
    rw [iso_count hc, Set.ncard_eq_one]
    rcases h12 with h1 | h2
    · have : Subsingleton H := (Nat.card_eq_one_iff_unique.1 h1).1
      refine ⟨1, Set.eq_singleton_iff_unique_mem.2 ⟨?_, fun x _ => Subsingleton.elim _ _⟩⟩
      exact (eq_top_iff' _).2 fun y => by rw [Subsingleton.elim y 1]; exact one_mem _
    · have : Finite H := Nat.finite_of_card_ne_zero (by omega)
      obtain ⟨a, b, hab, huniv⟩ := Nat.card_eq_two_iff.1 h2
      have : ∃ t : H, t ≠ 1 ∧ ∀ x : H, x = 1 ∨ x = t := by
        have hmem : ∀ x : H, x = a ∨ x = b := by
          intro x
          have : x ∈ ({a, b} : Set H) := huniv ▸ Set.mem_univ x
          simpa using this
        rcases hmem 1 with h | h
        · exact ⟨b, fun hb => hab (by rw [← h, hb]), fun x => h ▸ hmem x⟩
        · exact ⟨a, fun ha => hab (by rw [ha, h]), fun x => h ▸ (hmem x).symm⟩
      obtain ⟨t, ht, hall⟩ := this
      refine ⟨t, Set.eq_singleton_iff_unique_mem.2 ⟨?_, ?_⟩⟩
      · refine (eq_top_iff' _).2 fun y => ?_
        rcases hall y with rfl | rfl
        · exact one_mem _
        · exact mem_zpowers _
      · intro x hx
        rcases hall x with rfl | h
        · have h' : zpowers (1 : H) = ⊤ := hx
          have : t ∈ zpowers (1 : H) := by rw [h']; trivial
          rw [zpowers_one_eq_bot, mem_bot] at this
          exact absurd this ht
        · exact h
  · let A : GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, -1; 1, 0]
      (by simp [Matrix.det_fin_two])
    have hA : (A : Matrix (Fin 2) (Fin 2) ℝ) = !![0, -1; 1, 0] := rfl
    have h4 : A ^ (2 ^ 2) = 1 := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, hA]
      simp [pow_succ, Matrix.one_fin_two]
    have h2 : ¬ A ^ (2 ^ 1) = 1 := by
      intro h
      have := congrArg (fun M : GL (Fin 2) ℝ => (M : Matrix (Fin 2) (Fin 2) ℝ) 0 0) h
      rw [Units.val_pow_eq_pow_val, hA] at this
      norm_num [pow_succ, Matrix.mul_fin_two] at this
    have ho : orderOf A = 4 := orderOf_eq_prime_pow (p := 2) (n := 1) h2 h4
    refine ⟨A, hA, ⟨mulEquivOfCyclicCardEq ?_⟩⟩
    rw [Nat.card_zpowers, ho, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
    decide

/-! ### Exercise 9 -/

/-- `x.grp.foundations.cyclic-groups.09.solution`. -/
theorem solution09 :
    (∀ (G H : Type*) [Group G] [Group H] (g : G) (h : H) (n : ℕ), 0 < n →
      (∀ x : G, x ∈ zpowers g) → (∀ y : H, y ∈ zpowers h) → Nat.card G = n → Nat.card H = n →
      (∀ j k : ℤ, (g ^ j = g ^ k ↔ (n : ℤ) ∣ j - k) ∧ ((n : ℤ) ∣ j - k ↔ h ^ j = h ^ k)) ∧
      ∃ φ : G ≃* H, ∀ k : ℤ, φ (g ^ k) = h ^ k) ∧
    (∀ (G H : Type*) [Group G] [Group H] (g : G) (h : H),
      ((∀ j k : ℤ, g ^ j = g ^ k → h ^ j = h ^ k) ↔ orderOf h ∣ orderOf g) ∧
      (orderOf h ∣ orderOf g → orderOf h ≠ orderOf g →
        ∃ j k : ℤ, h ^ j = h ^ k ∧ g ^ j ≠ g ^ k)) := by
  refine ⟨?_, ?_⟩
  · intro G H _ _ g h n _ hg hh hG hH
    have og : orderOf g = n := by rw [orderOf_eq_card_of_forall_mem_zpowers hg, hG]
    have oh : orderOf h = n := by rw [orderOf_eq_card_of_forall_mem_zpowers hh, hH]
    refine ⟨fun j k => ⟨?_, ?_⟩, ?_⟩
    · rw [← og]
      exact_mod_cast (orderOf_dvd_sub_iff_zpow_eq_zpow (x := g)).symm
    · rw [← oh]
      exact_mod_cast (orderOf_dvd_sub_iff_zpow_eq_zpow (x := h))
    · have ho : orderOf g = orderOf h := by rw [og, oh]
      refine ⟨mulEquivOfOrderOfEq hg hh ho, fun k => ?_⟩
      rw [map_zpow, mulEquivOfOrderOfEq_apply_gen]
  · intro G H _ _ g h
    refine ⟨⟨fun w => ?_, fun d j k e => ?_⟩, fun d ne => ?_⟩
    · have := w (orderOf g) 0 (by rw [zpow_natCast, pow_orderOf_eq_one, zpow_zero])
      rw [zpow_natCast, zpow_zero] at this
      exact orderOf_dvd_of_pow_eq_one this
    · rw [← orderOf_dvd_sub_iff_zpow_eq_zpow] at e ⊢
      exact dvd_trans (Int.natCast_dvd_natCast.2 d) e
    · refine ⟨orderOf h, 0, by rw [zpow_natCast, pow_orderOf_eq_one, zpow_zero], fun e => ?_⟩
      rw [zpow_natCast, zpow_zero] at e
      exact ne (Nat.dvd_antisymm d (orderOf_dvd_of_pow_eq_one e))

/-! ### Exercise 10 -/

/-- `x.grp.foundations.cyclic-groups.10.solution`. The lines B, C, A, D, E are numbered
1, 2, 0, 3, 4 in the last part, which lists the orders allowed by the marking rule. -/
theorem solution10 :
    (∀ (G : Type*) [Group G] (g : G), orderOf g = 0 →
      let ε : ℤ → zpowers g := fun k => ⟨g ^ k, mem_zpowers_iff.2 ⟨k, rfl⟩⟩;
      let B : Prop := ∀ j k : ℤ, ε (j + k) = ε j * ε k;
      let C : Prop := ∀ x : zpowers g, ∃ k : ℤ, (x : G) = g ^ k ∧ x = ε k;
      let A : Prop := Function.Surjective ε;
      let D : Prop := Function.Injective ε;
      let E : Prop := ∃ e : Multiplicative ℤ ≃* zpowers g, ∀ k : ℤ, e (Multiplicative.ofAdd k) = ε k;
      -- B
      B ∧
      -- C
      C ∧
      -- A, from C
      (C → A) ∧
      -- D, from the infinite order
      D ∧
      -- E, from B, A and D
      (B → A → D → E) ∧
      (∀ n : ℕ, 1 ≤ n → g ^ n ≠ 1)) ∧
    (Function.Injective (fun k : ℤ => 2 * k) ∧ ¬ Function.Surjective (fun k : ℤ => 2 * k)) ∧
    (([0, 1, 2, 3, 4] : List (Fin 5)).permutations'.filter
        (fun l => l.getLast? = some 4 ∧ [2, 0] <:+: l)).toFinset =
      ({[1, 2, 0, 3, 4], [1, 3, 2, 0, 4], [2, 0, 1, 3, 4], [2, 0, 3, 1, 4], [3, 1, 2, 0, 4],
        [3, 2, 0, 1, 4]} : Finset (List (Fin 5))) := by
  refine ⟨fun G _ g hg => ?_, ⟨fun a b h => by simp only at h; omega, fun h => ?_⟩, by decide +kernel⟩
  swap
  · obtain ⟨a, ha⟩ := h 1
    simp only at ha
    omega
  intro ε B C A D E
  have hinj : D := by
    intro j k h
    have h' : g ^ j = g ^ k := congrArg Subtype.val h
    rw [← orderOf_dvd_sub_iff_zpow_eq_zpow, hg] at h'
    have := Int.zero_dvd.1 h'
    omega
  refine ⟨fun j k => Subtype.ext (zpow_add g j k), fun x => ?_, fun hC y => ?_, hinj,
    fun hB hA hD => ?_, fun n hn h => (orderOf_eq_zero_iff'.1 hg n hn) h⟩
  · obtain ⟨k, hk⟩ := mem_zpowers_iff.1 x.2
    exact ⟨k, hk.symm, Subtype.ext hk.symm⟩
  · obtain ⟨k, _, hk⟩ := hC y
    exact ⟨k, hk.symm⟩
  · let f : Multiplicative ℤ →* zpowers g :=
      MonoidHom.mk' (fun k => ε k.toAdd) (fun a b => hB a.toAdd b.toAdd)
    have hb : Function.Bijective f := by
      refine ⟨fun a b h => Multiplicative.toAdd.injective (hD h), fun y => ?_⟩
      obtain ⟨k, hk⟩ := hA y
      exact ⟨Multiplicative.ofAdd k, hk⟩
    exact ⟨MulEquiv.ofBijective f hb, fun k => rfl⟩

/-! ### Exercise 12 -/

theorem small_cyclic (G : Type*) [Group G] [Finite G] (h : Nat.card G ≤ 3) : IsCyclic G := by
  classical
  have := Fintype.ofFinite G
  rcases subsingleton_or_nontrivial G with hs | hn
  · infer_instance
  obtain ⟨a, ha⟩ := exists_ne (1 : G)
  refine ⟨a, fun x => ?_⟩
  show x ∈ zpowers a
  by_contra hx
  have hx1 : x ≠ 1 := fun e => hx (e ▸ one_mem _)
  have hxa : x ≠ a := fun e => hx (e ▸ mem_zpowers _)
  have huniv : ∀ y : G, y = 1 ∨ y = a ∨ y = x := by
    intro y
    by_contra hy
    push Not at hy
    have h4 : ({y, 1, a, x} : Finset G).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_pair (Ne.symm hxa)]
      · simp [Ne.symm ha, Ne.symm hx1]
      · simp [hy.1, hy.2.1, hy.2.2]
    have := Finset.card_le_univ ({y, 1, a, x} : Finset G)
    rw [← Nat.card_eq_fintype_card] at this
    omega
  have h2 : a * a ∈ zpowers a := mul_mem (mem_zpowers a) (mem_zpowers a)
  rcases huniv (a * a) with h1 | h1 | h1
  · rcases huniv (a * x) with h3 | h3 | h3
    · apply hx
      have : x = a⁻¹ := eq_inv_of_mul_eq_one_right h3
      rw [this]; exact inv_mem (mem_zpowers a)
    · exact hx1 (by simpa using h3)
    · exact ha (by simpa using h3)
  · exact ha (by simpa using h1)
  · exact hx (h1 ▸ h2)

/-- `x.grp.foundations.cyclic-groups.12.solution`. -/
theorem solution12 :
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G ≤ 3 → IsCyclic G) ∧
    (∀ (G : Type*) [Group G] (p : ℕ), p.Prime → Nat.card G = p →
      IsCyclic G ∧ ∀ g : G, g ≠ 1 → zpowers g = ⊤) := by
  refine ⟨fun G _ _ h => small_cyclic G h, fun G _ p hp h => ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  exact ⟨isCyclic_of_prime_card h, fun g hg => zpowers_eq_top_of_prime_card h hg⟩

/-! ### Exercise 13 -/

theorem two_adic_two_zpow (l : ℤ) : padicValRat 2 ((2 : ℚ) ^ l) = l := by
  have h2 : padicValRat 2 (2 : ℚ) = 1 := by exact_mod_cast padicValRat.self (p := 2) one_lt_two
  rw [padicValRat.zpow, h2, mul_one]

theorem two_adic_three : padicValRat 2 (3 : ℚ) = 0 := by
  have : padicValRat 2 ((3 : ℕ) : ℚ) = 0 := by
    rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd (by decide)]
    rfl
  exact_mod_cast this

theorem pos_not_cyclic : ¬ IsCyclic (Units.posSubgroup ℚ) := by
  intro h
  obtain ⟨c, hc⟩ := IsCyclic.exists_generator (α := Units.posSubgroup ℚ)
  have m2 : Units.mk0 (2 : ℚ) (by norm_num) ∈ Units.posSubgroup ℚ := by
    rw [Units.mem_posSubgroup]; norm_num
  have m3 : Units.mk0 (3 : ℚ) (by norm_num) ∈ Units.posSubgroup ℚ := by
    rw [Units.mem_posSubgroup]; norm_num
  obtain ⟨k, hk⟩ := mem_zpowers_iff.1 (hc ⟨_, m2⟩)
  obtain ⟨l, hl⟩ := mem_zpowers_iff.1 (hc ⟨_, m3⟩)
  set x : ℚ := ((c : ℚˣ) : ℚ) with hx
  have hk' : x ^ k = 2 := by
    have := congrArg (fun y : Units.posSubgroup ℚ => ((y : ℚˣ) : ℚ)) hk
    simpa [hx] using this
  have hl' : x ^ l = 3 := by
    have := congrArg (fun y : Units.posSubgroup ℚ => ((y : ℚˣ) : ℚ)) hl
    simpa [hx] using this
  have e : (2 : ℚ) ^ l = 3 ^ k := by
    rw [← hk', ← hl', ← zpow_mul, ← zpow_mul, mul_comm]
  have := congrArg (padicValRat 2) e
  rw [two_adic_two_zpow, padicValRat.zpow, two_adic_three, mul_zero] at this
  rw [this, zpow_zero] at hl'
  norm_num at hl'

/-- `x.grp.foundations.cyclic-groups.13.solution`. -/
theorem solution13 :
    ¬ IsAddCyclic (ℤ × ℤ) ∧ ¬ IsCyclic ℚˣ ∧ ¬ IsCyclic (Units.posSubgroup ℚ) := by
  refine ⟨?_, ?_, pos_not_cyclic⟩
  · intro h
    obtain ⟨⟨a, b⟩, hg⟩ := IsAddCyclic.exists_generator (α := ℤ × ℤ)
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (hg (1, 0))
    obtain ⟨l, hl⟩ := AddSubgroup.mem_zmultiples_iff.1 (hg (0, 1))
    simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq] at hk hl
    have hk0 : k ≠ 0 := by
      rintro rfl
      simp at hk
    have hb : b = 0 := (mul_eq_zero.1 hk.2).resolve_left hk0
    rw [hb, mul_zero] at hl
    exact zero_ne_one hl.2
  · intro h
    obtain ⟨c, hc⟩ := IsCyclic.exists_generator (α := ℚˣ)
    have : Infinite ℚˣ := by
      refine Infinite.of_injective (fun n : ℕ => Units.mk0 ((n : ℚ) + 1) (by positivity)) ?_
      intro a b h
      have := congrArg Units.val h
      simpa using this
    have ho : orderOf c = 0 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hc, Nat.card_eq_zero_of_infinite]
    obtain ⟨k, hk⟩ := mem_zpowers_iff.1 (hc (-1))
    have h2 : c ^ (k * 2) = 1 := by
      rw [zpow_mul, hk]
      norm_num
    rw [← orderOf_dvd_iff_zpow_eq_one, ho] at h2
    have h3 := Int.zero_dvd.1 h2
    have : k = 0 := by omega
    rw [this, zpow_zero] at hk
    have := congrArg Units.val hk
    norm_num at this

/-! ### Exercise 14 -/

noncomputable def rot (t : ℝ) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero
    !![Real.cos t, -Real.sin t; Real.sin t, Real.cos t]
    (by
      rw [Matrix.det_fin_two_of]
      have := Real.sin_sq_add_cos_sq t
      intro h
      nlinarith)

theorem rot_coe (t : ℝ) : (rot t : Matrix (Fin 2) (Fin 2) ℝ) =
    !![Real.cos t, -Real.sin t; Real.sin t, Real.cos t] := rfl

theorem rot_add (s t : ℝ) : rot s * rot t = rot (s + t) := by
  apply Units.ext
  rw [Units.val_mul, rot_coe, rot_coe, rot_coe, Matrix.mul_fin_two, Real.cos_add, Real.sin_add]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

theorem rot_zpow (t : ℝ) (k : ℤ) : rot t ^ k = rot (k * t) := by
  have h0 : rot 0 = 1 := by
    have := rot_add 0 0
    rw [add_zero] at this
    exact mul_eq_left.1 this
  let f : Multiplicative ℝ →* GL (Fin 2) ℝ :=
    { toFun := fun x => rot x.toAdd
      map_one' := h0
      map_mul' := fun a b => (rot_add _ _).symm }
  have := map_zpow f (Multiplicative.ofAdd t) k
  simp only [f, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul] at this
  exact this.symm

theorem rot_eq_one (s : ℝ) : rot s = 1 ↔ ∃ m : ℤ, (m : ℝ) * (2 * Real.pi) = s := by
  rw [← Real.cos_eq_one_iff]
  constructor
  · intro h
    have := congrArg (fun M : GL (Fin 2) ℝ => (M : Matrix (Fin 2) (Fin 2) ℝ) 0 0) h
    simpa [rot_coe] using this
  · intro h
    have hs : Real.sin s = 0 := by
      have := Real.sin_sq_add_cos_sq s
      rw [h] at this
      exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    apply Units.ext
    rw [rot_coe, h, hs, neg_zero, Units.val_one, Matrix.one_fin_two]

theorem rot_zpow_eq_one (t : ℝ) (k : ℤ) :
    rot t ^ k = 1 ↔ ∃ m : ℤ, (m : ℝ) = k * (t / (2 * Real.pi)) := by
  rw [rot_zpow, rot_eq_one]
  have hp : (2 * Real.pi) ≠ 0 := by positivity
  refine exists_congr fun m => ?_
  rw [← mul_div_assoc, eq_div_iff hp]

/-- `x.grp.foundations.cyclic-groups.14.solution`. -/
theorem solution14 :
    ∃ R : ℝ → GL (Fin 2) ℝ,
      (∀ t, (R t : Matrix (Fin 2) (Fin 2) ℝ) =
        !![Real.cos t, -Real.sin t; Real.sin t, Real.cos t]) ∧
      (∀ s t, R s * R t = R (s + t)) ∧
      (∀ (t : ℝ) (k : ℤ), R t ^ k = R (k * t)) ∧
      (∀ (t : ℝ) (p : ℤ) (q : ℕ), 1 ≤ q → Int.gcd p q = 1 → t / (2 * Real.pi) = p / q →
        orderOf (R t) = q ∧ Nonempty (zpowers (R t) ≃* Multiplicative (ZMod q))) ∧
      (∀ t : ℝ, Irrational (t / (2 * Real.pi)) →
        orderOf (R t) = 0 ∧ Nonempty (zpowers (R t) ≃* Multiplicative ℤ)) ∧
      (∀ t : ℝ, Finite (zpowers (R t)) ↔ ¬ Irrational (t / (2 * Real.pi))) := by
  have rat : ∀ (t : ℝ) (p : ℤ) (q : ℕ), 1 ≤ q → Int.gcd p q = 1 → t / (2 * Real.pi) = p / q →
      orderOf (rot t) = q := by
    intro t p q hq hpq ht
    have hq0 : (q : ℝ) ≠ 0 := by
      have : (0 : ℝ) < q := by exact_mod_cast hq
      exact this.ne'
    have key : ∀ k : ℤ, rot t ^ k = 1 ↔ (q : ℤ) ∣ k := by
      intro k
      rw [rot_zpow_eq_one, ht]
      constructor
      · rintro ⟨m, hm⟩
        rw [← mul_div_assoc, eq_div_iff hq0] at hm
        have hm' : m * (q : ℤ) = k * p := by exact_mod_cast hm
        have hco : IsCoprime (q : ℤ) p := (Int.isCoprime_iff_gcd_eq_one.2 hpq).symm
        exact hco.dvd_of_dvd_mul_right ⟨m, by rw [← hm', mul_comm]⟩
      · rintro ⟨d, rfl⟩
        refine ⟨d * p, ?_⟩
        push_cast
        field_simp
    refine Nat.dvd_antisymm ?_ ?_
    · apply orderOf_dvd_of_pow_eq_one
      rw [← zpow_natCast, key]
    · have h := (key (orderOf (rot t))).1 (by rw [zpow_natCast, pow_orderOf_eq_one])
      exact_mod_cast h
  have irr : ∀ t : ℝ, Irrational (t / (2 * Real.pi)) → orderOf (rot t) = 0 := by
    intro t ht
    rw [orderOf_eq_zero_iff']
    intro n hn h
    rw [← zpow_natCast, rot_zpow_eq_one] at h
    obtain ⟨m, hm⟩ := h
    have : Irrational (((n : ℤ) : ℝ) * (t / (2 * Real.pi))) :=
      ht.intCast_mul (by exact_mod_cast hn.ne')
    rw [← hm] at this
    exact Int.not_irrational m this
  refine ⟨rot, rot_coe, rot_add, rot_zpow, ?_, ?_, ?_⟩
  · intro t p q hq hpq ht
    have ho := rat t p q hq hpq ht
    refine ⟨ho, ⟨mulEquivOfCyclicCardEq ?_⟩⟩
    rw [Nat.card_zpowers, ho]
    exact (Nat.card_zmod q).symm
  · intro t ht
    have ho := irr t ht
    refine ⟨ho, ⟨mulEquivOfCyclicCardEq ?_⟩⟩
    rw [Nat.card_zpowers, ho]
    exact (Nat.card_eq_zero_of_infinite (α := Multiplicative ℤ)).symm
  · intro t
    constructor
    · intro hf ht
      have h1 : 0 < orderOf (rot t) := by
        rw [← Nat.card_zpowers]
        exact Nat.card_pos
      have := irr t ht
      omega
    · intro h
      obtain ⟨r, hr⟩ := not_not.1 h
      have ho : orderOf (rot t) = r.den := by
        refine rat t r.num r.den r.pos ?_ ?_
        · exact r.reduced
        · rw [← hr, Rat.cast_def]
      have : Nat.card (zpowers (rot t)) ≠ 0 := by
        rw [Nat.card_zpowers, ho]
        exact r.den_nz
      exact Nat.finite_of_card_ne_zero this

/-! ### Exercise 15 -/

theorem two_not_square (y : ℚ) : y ^ 2 ≠ 2 := by
  intro h
  have := congrArg (padicValRat 2) h
  rw [padicValRat.pow] at this
  have h2 : padicValRat 2 (2 : ℚ) = 1 := by exact_mod_cast padicValRat.self (p := 2) one_lt_two
  rw [h2] at this
  omega

/-- `x.grp.foundations.cyclic-groups.15.solution`. -/
theorem solution15 :
    ((∃ e : ℤ ≃+ AddSubgroup.zmultiples (2 : ℤ), ∀ k, (e k : ℤ) = 2 * k) ∧
      AddSubgroup.zmultiples (2 : ℤ) ≠ ⊤) ∧
    (∀ (G : Type*) [Group G] [Finite G] (H : Subgroup G), H ≠ ⊤ → IsEmpty (G ≃* H)) ∧
    (¬ IsCyclic (Units.posSubgroup ℚ) ∧
      ∃ S : Subgroup (Units.posSubgroup ℚ), S ≠ ⊤ ∧
        ∃ f : Units.posSubgroup ℚ ≃* S, ∀ x, (f x : Units.posSubgroup ℚ) = x ^ 2) ∧
    (¬ IsAddCyclic (ℤ × ℤ) ∧
      (AddSubgroup.zmultiples (2 : ℤ)).prod (⊤ : AddSubgroup ℤ) ≠ ⊤ ∧
      ∃ e : ℤ × ℤ ≃+ (AddSubgroup.zmultiples (2 : ℤ)).prod (⊤ : AddSubgroup ℤ),
        ∀ x, (e x : ℤ × ℤ) = (2 * x.1, x.2)) := by
  have m2 : ∀ k : ℤ, 2 * k ∈ AddSubgroup.zmultiples (2 : ℤ) := fun k => by
    rw [Int.mem_zmultiples_iff]; exact dvd_mul_right 2 k
  have ne2 : AddSubgroup.zmultiples (2 : ℤ) ≠ ⊤ := by
    intro h
    have : (1 : ℤ) ∈ AddSubgroup.zmultiples (2 : ℤ) := h ▸ AddSubgroup.mem_top _
    rw [Int.mem_zmultiples_iff] at this
    omega
  refine ⟨⟨?_, ne2⟩, ?_, ⟨pos_not_cyclic, ?_⟩, solution13.1, ?_, ?_⟩
  · let f : ℤ →+ AddSubgroup.zmultiples (2 : ℤ) :=
      (AddMonoidHom.mulLeft (2 : ℤ)).codRestrict _ m2
    have hb : Function.Bijective f := by
      refine ⟨fun a b h => ?_, fun y => ?_⟩
      · have : 2 * a = 2 * b := congrArg Subtype.val h
        omega
      · obtain ⟨d, hd⟩ := Int.mem_zmultiples_iff.1 y.2
        exact ⟨d, Subtype.ext hd.symm⟩
    exact ⟨AddEquiv.ofBijective f hb, fun k => rfl⟩
  · intro G _ _ H hH
    refine ⟨fun e => hH ?_⟩
    exact Subgroup.eq_top_of_card_eq H (Nat.card_congr e.toEquiv).symm
  · let sq : Units.posSubgroup ℚ →* Units.posSubgroup ℚ := powMonoidHom 2
    have inj : Function.Injective sq := by
      intro a b h
      have h1 : ((a : ℚˣ) : ℚ) ^ 2 = ((b : ℚˣ) : ℚ) ^ 2 := by
        have := congrArg (fun y : Units.posSubgroup ℚ => ((y : ℚˣ) : ℚ)) h
        simpa [sq] using this
      have ha : (0 : ℚ) < ((a : ℚˣ) : ℚ) := a.2
      have hb : (0 : ℚ) < ((b : ℚˣ) : ℚ) := b.2
      exact Subtype.ext (Units.ext ((pow_left_inj₀ ha.le hb.le two_ne_zero).1 h1))
    refine ⟨sq.range, ?_, MonoidHom.ofInjective inj, fun x => rfl⟩
    intro h
    have m : Units.mk0 (2 : ℚ) (by norm_num) ∈ Units.posSubgroup ℚ := by
      rw [Units.mem_posSubgroup]; norm_num
    have : (⟨_, m⟩ : Units.posSubgroup ℚ) ∈ sq.range := h ▸ Subgroup.mem_top _
    obtain ⟨y, hy⟩ := this
    have := congrArg (fun y : Units.posSubgroup ℚ => ((y : ℚˣ) : ℚ)) hy
    exact two_not_square ((y : ℚˣ) : ℚ) (by simpa [sq] using this)
  · intro h
    have : ((1, 0) : ℤ × ℤ) ∈ (AddSubgroup.zmultiples (2 : ℤ)).prod (⊤ : AddSubgroup ℤ) :=
      h ▸ AddSubgroup.mem_top _
    have h1 := (AddSubgroup.mem_prod.1 this).1
    rw [Int.mem_zmultiples_iff] at h1
    simp only at h1
    omega
  · let f : ℤ × ℤ →+ (AddSubgroup.zmultiples (2 : ℤ)).prod (⊤ : AddSubgroup ℤ) :=
      ((AddMonoidHom.mulLeft (2 : ℤ)).prodMap (AddMonoidHom.id ℤ)).codRestrict _
        (fun x => AddSubgroup.mem_prod.2 ⟨m2 x.1, AddSubgroup.mem_top _⟩)
    have hb : Function.Bijective f := by
      refine ⟨fun a b h => ?_, fun y => ?_⟩
      · have h' : (2 * a.1, a.2) = (2 * b.1, b.2) := congrArg Subtype.val h
        rw [Prod.mk.injEq] at h'
        exact Prod.ext (by omega) h'.2
      · obtain ⟨d, hd⟩ := Int.mem_zmultiples_iff.1 (AddSubgroup.mem_prod.1 y.2).1
        exact ⟨(d, y.1.2), Subtype.ext (Prod.ext hd.symm rfl)⟩
    exact ⟨AddEquiv.ofBijective f hb, fun x => rfl⟩

/-! ### Exercise 16 -/

/-- `x.grp.foundations.cyclic-groups.16.solution`. -/
theorem solution16 :
    (∃ e : Multiplicative ℝ ≃* Units.posSubgroup ℝ,
      ∀ x : ℝ, ((e (Multiplicative.ofAdd x) : ℝˣ) : ℝ) = Real.exp x) ∧
    IsEmpty (Multiplicative ℚ ≃* Units.posSubgroup ℚ) := by
  constructor
  · have mem : ∀ x : ℝ, Units.mk0 (Real.exp x) (Real.exp_ne_zero x) ∈ Units.posSubgroup ℝ := by
      intro x
      rw [Units.mem_posSubgroup]
      exact Real.exp_pos x
    let f : Multiplicative ℝ →* Units.posSubgroup ℝ :=
      { toFun := fun x => ⟨_, mem x.toAdd⟩
        map_one' := Subtype.ext (Units.ext Real.exp_zero)
        map_mul' := fun a b => Subtype.ext (Units.ext (Real.exp_add _ _)) }
    have hb : Function.Bijective f := by
      refine ⟨fun a b h => ?_, fun y => ?_⟩
      · have : Real.exp a.toAdd = Real.exp b.toAdd :=
          congrArg (fun y : Units.posSubgroup ℝ => ((y : ℝˣ) : ℝ)) h
        exact Multiplicative.toAdd.injective (Real.exp_injective this)
      · have hy : (0 : ℝ) < ((y : ℝˣ) : ℝ) := y.2
        refine ⟨Multiplicative.ofAdd (Real.log ((y : ℝˣ) : ℝ)), Subtype.ext (Units.ext ?_)⟩
        exact Real.exp_log hy
    exact ⟨MulEquiv.ofBijective f hb, fun x => rfl⟩
  · refine ⟨fun f => ?_⟩
    have m : Units.mk0 (2 : ℚ) (by norm_num) ∈ Units.posSubgroup ℚ := by
      rw [Units.mem_posSubgroup]; norm_num
    set x := f.symm ⟨_, m⟩ with hx
    set y : Multiplicative ℚ := Multiplicative.ofAdd (x.toAdd / 2) with hy
    have hxy : x = y ^ 2 := by
      apply Multiplicative.toAdd.injective
      rw [toAdd_pow, hy, toAdd_ofAdd, two_nsmul]
      ring
    have h2 : f y ^ 2 = ⟨_, m⟩ := by
      rw [← map_pow, ← hxy, hx, f.apply_symm_apply]
    have := congrArg (fun y : Units.posSubgroup ℚ => ((y : ℚˣ) : ℚ)) h2
    exact two_not_square ((f y : ℚˣ) : ℚ) (by simpa using this)

end Arche.Lessons.Sol.L1.B15

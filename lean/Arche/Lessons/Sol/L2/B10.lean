import Mathlib
import Arche.Lessons.Sol.L2.B8

/-!
Witnesses for false claims in the cluster `order`, and the solution of the first exercise on
chains and antichains.
-/

namespace Arche.Lessons.Sol.L2.B10

universe u

/-! ### No translation-invariant well-ordering -/

/-- grp.order.false-translation-invariant-well-order.witness -/
theorem translation_invariant_well_order :
    (¬ ∃ r : Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → Prop,
        IsStrictTotalOrder (Multiplicative (ZMod 2)) r ∧
        ∀ a b c, r a b → r (a * c) (b * c)) ∧
    ¬ ∀ (G : Type) [Group G], ∃ r : G → G → Prop,
        IsWellOrder G r ∧ ∀ a b c, r a b → r (a * c) (b * c) := by
  have h : ¬ ∃ r : Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → Prop,
      IsStrictTotalOrder (Multiplicative (ZMod 2)) r ∧
      ∀ a b c, r a b → r (a * c) (b * c) := by
    rintro ⟨r, hr, hi⟩
    set a : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1 with ha
    have haa : a * a = 1 := by decide
    have hne : (1 : Multiplicative (ZMod 2)) ≠ a := by decide
    rcases trichotomous_of r 1 a with h | h | h
    · have := hi _ _ a h
      rw [one_mul, haa] at this
      exact irrefl_of r _ (_root_.trans_of r h this)
    · exact hne h
    · have := hi _ _ a h
      rw [one_mul, haa] at this
      exact irrefl_of r _ (_root_.trans_of r h this)
  refine ⟨h, fun hall => ?_⟩
  obtain ⟨r, hr, hi⟩ := hall (Multiplicative (ZMod 2))
  exact h ⟨r, { }, hi⟩

/-! ### The union of two equivalence relations -/

/-- grp.order.false-union-of-equivalences.witness -/
theorem union_of_equivalences :
    (∃ r s : Fin 3 → Fin 3 → Prop, Equivalence r ∧ Equivalence s ∧
      (∀ a b, r a b ↔ a = b ∨ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) ∧
      (∀ a b, s a b ↔ a = b ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)) ∧
      (r 0 1 ∨ s 0 1) ∧ (r 1 2 ∨ s 1 2) ∧ ¬ (r 0 2 ∨ s 0 2) ∧
      ¬ Equivalence (fun a b => r a b ∨ s a b)) ∧
    (∀ (X : Type u), (∀ a b c : X, a = b ∨ b = c ∨ a = c) →
      ∀ r s : X → X → Prop, Equivalence r → Equivalence s →
        Equivalence (fun a b => r a b ∨ s a b)) ∧
    (∀ (G : Type u) [Group G] (H K : Subgroup G),
      (∀ a b : G, (a⁻¹ * b ∈ H ∨ a⁻¹ * b ∈ K) ↔ a⁻¹ * b ∈ (H : Set G) ∪ K) ∧
      (Equivalence (fun a b : G => a⁻¹ * b ∈ H ∨ a⁻¹ * b ∈ K) ↔
        ∃ L : Subgroup G, (L : Set G) = (H : Set G) ∪ K) ∧
      (Equivalence (fun a b : G => a⁻¹ * b ∈ H ∨ a⁻¹ * b ∈ K) ↔ H ≤ K ∨ K ≤ H)) := by
  refine ⟨?_, ?_, ?_⟩
  · let r : Fin 3 → Fin 3 → Prop := fun a b => a = b ∨ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)
    let s : Fin 3 → Fin 3 → Prop := fun a b => a = b ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)
    have er : Equivalence r := by
      have h1 : ∀ a, r a a := by unfold r; decide
      have h2 : ∀ a b, r a b → r b a := by unfold r; decide
      have h3 : ∀ a b c, r a b → r b c → r a c := by unfold r; decide
      exact ⟨h1, h2 _ _, h3 _ _ _⟩
    have es : Equivalence s := by
      have h1 : ∀ a, s a a := by unfold s; decide
      have h2 : ∀ a b, s a b → s b a := by unfold s; decide
      have h3 : ∀ a b c, s a b → s b c → s a c := by unfold s; decide
      exact ⟨h1, h2 _ _, h3 _ _ _⟩
    have h01 : r 0 1 ∨ s 0 1 := by unfold r s; decide
    have h12 : r 1 2 ∨ s 1 2 := by unfold r s; decide
    have h02 : ¬ (r 0 2 ∨ s 0 2) := by unfold r s; decide
    exact ⟨r, s, er, es, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, h01, h12, h02,
      fun e => h02 (e.trans h01 h12)⟩
  · intro X hX r s hr hs
    refine ⟨fun a => Or.inl (hr.refl a), ?_, ?_⟩
    · intro a b h
      exact h.imp hr.symm hs.symm
    · intro a b c hab hbc
      rcases hX a b c with rfl | rfl | rfl
      · exact hbc
      · exact hab
      · exact Or.inl (hr.refl _)
  · intro G _ H K
    have key : Equivalence (fun a b : G => a⁻¹ * b ∈ H ∨ a⁻¹ * b ∈ K) ↔ H ≤ K ∨ K ≤ H := by
      constructor
      · intro e
        by_contra hc
        rw [not_or, not_le_iff_exists_mem_notMem, not_le_iff_exists_mem_notMem] at hc
        obtain ⟨⟨h, hh, hhK⟩, k, hk, hkH⟩ := hc
        have h1 : (1 : G)⁻¹ * h ∈ H ∨ (1 : G)⁻¹ * h ∈ K := Or.inl (by simpa using hh)
        have h2 : h⁻¹ * (h * k) ∈ H ∨ h⁻¹ * (h * k) ∈ K := Or.inr (by simpa using hk)
        have h3 := e.trans h1 h2
        simp only [inv_one, one_mul] at h3
        rcases h3 with h3 | h3
        · exact hkH ((H.mul_mem_cancel_left hh).1 h3)
        · exact hhK ((K.mul_mem_cancel_right hk).1 h3)
      · intro hle
        have : ∃ L : Subgroup G, ∀ x, (x ∈ H ∨ x ∈ K) ↔ x ∈ L := by
          rcases hle with hle | hle
          · exact ⟨K, fun x => ⟨fun h => h.elim (fun h => hle h) id, Or.inr⟩⟩
          · exact ⟨H, fun x => ⟨fun h => h.elim id (fun h => hle h), Or.inl⟩⟩
        obtain ⟨L, hL⟩ := this
        simp only [hL]
        refine ⟨fun a => by simp, fun {a b} h => ?_, fun {a b c} h1 h2 => ?_⟩
        · simpa [mul_inv_rev] using L.inv_mem h
        · simpa [mul_assoc] using L.mul_mem h1 h2
    refine ⟨fun a b => Iff.rfl, key.trans ⟨?_, ?_⟩, key⟩
    · rintro (hle | hle)
      · exact ⟨K, (Set.union_eq_self_of_subset_left (show (H : Set G) ⊆ K from hle)).symm⟩
      · exact ⟨H, (Set.union_eq_self_of_subset_right (show (K : Set G) ⊆ H from hle)).symm⟩
    · rintro ⟨L, hL⟩
      by_contra hc
      rw [not_or, not_le_iff_exists_mem_notMem, not_le_iff_exists_mem_notMem] at hc
      obtain ⟨⟨h, hh, hhK⟩, k, hk, hkH⟩ := hc
      have hm : ∀ x, x ∈ L ↔ x ∈ H ∨ x ∈ K := fun x => by
        rw [← SetLike.mem_coe, hL]; rfl
      rcases (hm _).1 (L.mul_mem ((hm h).2 (Or.inl hh)) ((hm k).2 (Or.inr hk))) with h3 | h3
      · exact hkH ((H.mul_mem_cancel_left hh).1 h3)
      · exact hhK ((K.mul_mem_cancel_right hk).1 h3)

/-! ### The union of two products -/

/-- grp.order.false-union-of-products.witness -/
theorem union_of_products :
    -- the two sides, and their sizes
    ((({1} : Finset ℕ) ×ˢ {1}) ∪ (({2} : Finset ℕ) ×ˢ {2}) = {(1, 1), (2, 2)} ∧
      ((({1} : Finset ℕ) ×ˢ {1}) ∪ (({2} : Finset ℕ) ×ˢ {2})).card = 2 ∧
      ((({1} : Finset ℕ) ∪ {2}) ×ˢ (({1} : Finset ℕ) ∪ {2})).card = 4 ∧
      (1, 2) ∈ (({1} : Finset ℕ) ∪ {2}) ×ˢ (({1} : Finset ℕ) ∪ {2}) ∧
      (1, 2) ∉ (({1} : Finset ℕ) ×ˢ {1}) ∪ (({2} : Finset ℕ) ×ˢ {2})) ∧
    -- the inclusion that does hold
    (∀ (α β : Type u) (A C : Set α) (B D : Set β),
      (A ×ˢ B) ∪ (C ×ˢ D) ⊆ (A ∪ C) ×ˢ (B ∪ D)) ∧
    -- direct products of non-trivial groups
    (∀ (H K : Type u) [Group H] [Group K] [Nontrivial H] [Nontrivial K],
      ((Subgroup.prod (⊤ : Subgroup H) (⊥ : Subgroup K) : Set (H × K)) ∪
        (Subgroup.prod (⊥ : Subgroup H) (⊤ : Subgroup K) : Set (H × K))) ≠ Set.univ ∧
      Subgroup.prod (⊤ : Subgroup H) (⊥ : Subgroup K) ⊔
        Subgroup.prod (⊥ : Subgroup H) (⊤ : Subgroup K) = ⊤) ∧
    -- C_2 × C_2
    (Nat.card (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) = 4 ∧
      Set.ncard (SetLike.coe (Subgroup.prod (⊤ : Subgroup (Multiplicative (ZMod 2))) (⊥ : Subgroup (Multiplicative (ZMod 2)))) ∪
        SetLike.coe (Subgroup.prod (⊥ : Subgroup (Multiplicative (ZMod 2))) (⊤ : Subgroup (Multiplicative (ZMod 2))))) = 3) := by
  refine ⟨by decide, ?_, ?_, ?_, ?_⟩
  · intro α β A C B D
    rintro ⟨a, b⟩ (⟨ha, hb⟩ | ⟨ha, hb⟩)
    · exact ⟨Or.inl ha, Or.inl hb⟩
    · exact ⟨Or.inr ha, Or.inr hb⟩
  · intro H K _ _ _ _
    obtain ⟨h, hh⟩ := exists_ne (1 : H)
    obtain ⟨k, hk⟩ := exists_ne (1 : K)
    constructor
    · intro e
      have : (h, k) ∈ ((Subgroup.prod (⊤ : Subgroup H) (⊥ : Subgroup K) : Set (H × K)) ∪
          (Subgroup.prod (⊥ : Subgroup H) (⊤ : Subgroup K) : Set (H × K))) := e ▸ Set.mem_univ _
      rcases this with m | m
      · exact hk (Subgroup.mem_bot.1 (Subgroup.mem_prod.1 m).2)
      · exact hh (Subgroup.mem_bot.1 (Subgroup.mem_prod.1 m).1)
    · rw [eq_top_iff]
      rintro ⟨a, b⟩ -
      have h1 : (a, (1 : K)) ∈ Subgroup.prod (⊤ : Subgroup H) (⊥ : Subgroup K) :=
        Subgroup.mem_prod.2 ⟨Subgroup.mem_top _, Subgroup.one_mem _⟩
      have h2 : ((1 : H), b) ∈ Subgroup.prod (⊥ : Subgroup H) (⊤ : Subgroup K) :=
        Subgroup.mem_prod.2 ⟨Subgroup.one_mem _, Subgroup.mem_top _⟩
      simpa using Subgroup.mul_mem_sup h1 h2
  · simp [Nat.card_eq_fintype_card]
  · have : (SetLike.coe (Subgroup.prod (⊤ : Subgroup (Multiplicative (ZMod 2))) (⊥ : Subgroup (Multiplicative (ZMod 2)))) ∪
        SetLike.coe (Subgroup.prod (⊥ : Subgroup (Multiplicative (ZMod 2))) (⊤ : Subgroup (Multiplicative (ZMod 2))))) =
        ↑(Finset.univ.filter fun x : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) =>
          x.2 = 1 ∨ x.1 = 1) := by
      ext x
      simp [Subgroup.mem_prod]
    rw [this, Set.ncard_coe_finset]
    decide

/-! ### A chain of well-ordered sets -/

/-- grp.order.false-union-of-well-orders.witness -/
theorem union_of_well_orders :
    let A : ℕ → Set ℤ := fun n => Set.Icc (-(n : ℤ)) 0
    (∀ n, (A n).Finite ∧ (A n).IsWF) ∧
    (∀ m n, m ≤ n → A m ⊆ A n) ∧
    (⋃ n, A n) = Set.Iic 0 ∧
    (¬ ∃ m ∈ (⋃ n, A n), ∀ x ∈ (⋃ n, A n), m ≤ x) ∧
    ¬ (⋃ n, A n).IsWF ∧
    (∀ n, -(n : ℤ) - 1 ∈ A (n + 1) ∧ -(n : ℤ) - 1 ∉ A n ∧
      ∀ x ∈ A n, -(n : ℤ) - 1 < x) := by
  intro A
  have hU : (⋃ n, A n) = Set.Iic 0 := by
    ext x
    simp only [Set.mem_iUnion, A, Set.mem_Icc, Set.mem_Iic]
    constructor
    · rintro ⟨n, -, h⟩; exact h
    · intro h; exact ⟨(-x).toNat, by omega, h⟩
  have hno : ¬ ∃ m ∈ (⋃ n, A n), ∀ x ∈ (⋃ n, A n), m ≤ x := by
    rw [hU]
    rintro ⟨m, hm, h⟩
    have hm' : m ≤ 0 := hm
    have := h (m - 1) (show m - 1 ≤ 0 by omega)
    omega
  refine ⟨fun n => ⟨Set.finite_Icc _ _, (Set.finite_Icc _ _).isWF⟩, ?_, hU, hno, ?_, ?_⟩
  · intro m n h
    exact Set.Icc_subset_Icc (by omega) le_rfl
  · intro hwf
    have hne : (⋃ n, A n).Nonempty := ⟨0, by rw [hU]; exact le_rfl (α := ℤ)⟩
    exact hno ⟨hwf.min hne, hwf.min_mem hne, fun x hx => not_lt.1 (hwf.not_lt_min hne hx)⟩
  · intro n
    simp only [A, Set.mem_Icc]
    refine ⟨by push_cast; omega, by omega, fun x hx => by omega⟩

/-! ### One maximal element and no greatest element -/

open Arche.Lessons.Sol.L2.B8 in
/-- grp.order.false-unique-maximal-is-greatest.witness -/
theorem unique_maximal_not_greatest :
    -- the integers with one extra incomparable point
    (IsMax (Sum.inr () : ℤ ⊕ Unit) ∧ (∀ x : ℤ ⊕ Unit, IsMax x → x = Sum.inr ()) ∧
      ¬ (Sum.inl 0 : ℤ ⊕ Unit) ≤ Sum.inr () ∧ (¬ ∃ g : ℤ ⊕ Unit, IsTop g) ∧
      Infinite (ℤ ⊕ Unit)) ∧
    -- finite posets satisfy the claim
    (∀ (P : Type u) [PartialOrder P] [Finite P], (∃! m : P, IsMax m) → ∃ g : P, IsTop g) ∧
    -- the proper subgroups of Q × C_2
    (IsCoatom (AddSubgroup.prod (⊤ : AddSubgroup ℚ) (⊥ : AddSubgroup (ZMod 2))) ∧
      (∀ L : AddSubgroup (ℚ × ZMod 2), IsCoatom L →
        L = AddSubgroup.prod (⊤ : AddSubgroup ℚ) (⊥ : AddSubgroup (ZMod 2))) ∧
      AddSubgroup.prod (⊥ : AddSubgroup ℚ) (⊤ : AddSubgroup (ZMod 2)) ≠ ⊤ ∧
      ¬ AddSubgroup.prod (⊥ : AddSubgroup ℚ) (⊤ : AddSubgroup (ZMod 2)) ≤
        AddSubgroup.prod (⊤ : AddSubgroup ℚ) (⊥ : AddSubgroup (ZMod 2))) ∧
    -- where the argument fails
    ((∀ A : AddSubgroup ℚ, ¬ IsCoatom A) ∧ ¬ AddGroup.FG (ℚ × ZMod 2)) := by
  have hmax : IsMax (Sum.inr () : ℤ ⊕ Unit) := by
    rintro (x | x) h
    · exact absurd h Sum.not_inr_le_inl
    · exact le_rfl
  have huni : ∀ x : ℤ ⊕ Unit, IsMax x → x = Sum.inr () := by
    rintro (n | ⟨⟩) h
    · have := h (show (Sum.inl n : ℤ ⊕ Unit) ≤ Sum.inl (n + 1) from
        Sum.inl_le_inl_iff.2 (by omega))
      rw [Sum.inl_le_inl_iff] at this
      omega
    · rfl
  have h0 : ¬ (Sum.inl 0 : ℤ ⊕ Unit) ≤ Sum.inr () := Sum.not_inl_le_inr
  have Z := one_maximal_subgroup_infinite
  have huq := Z.1
  have hB := Z.2.2.2.2.2.2
  have hQ : AddSubgroup.prod (⊤ : AddSubgroup ℚ) (⊥ : AddSubgroup (ZMod 2)) = Qzero := rfl
  have hco : IsCoatom (AddSubgroup.prod (⊤ : AddSubgroup ℚ) (⊥ : AddSubgroup (ZMod 2))) :=
    (huq _).2 hQ
  have honly : ∀ L : AddSubgroup (ℚ × ZMod 2), IsCoatom L →
      L = AddSubgroup.prod (⊤ : AddSubgroup ℚ) (⊥ : AddSubgroup (ZMod 2)) :=
    fun L hL => ((huq L).1 hL).trans hQ.symm
  refine ⟨⟨hmax, huni, h0, ?_, inferInstance⟩, ?_,
    ⟨hco, honly, hB.1, by rw [hQ]; exact hB.2.1⟩, ?_, ?_⟩
  · rintro ⟨g, hg⟩
    have := huni g (fun b _ => hg b)
    subst this
    exact h0 (hg _)
  · intro P _ _ ⟨m, _, hu⟩
    refine ⟨m, fun x => ?_⟩
    obtain ⟨y, hxy, hy⟩ := Set.Finite.exists_le_maximal (s := Set.univ) Set.finite_univ
      (Set.mem_univ x)
    have : IsMax y := fun z hz => hy.2 (Set.mem_univ z) hz
    exact hu y this ▸ hxy
  · intro A hA
    have : IsCoatom (AddSubgroup.prod A (⊤ : AddSubgroup (ZMod 2))) := by
      refine ⟨fun h => hA.1 ?_, fun L hL => ?_⟩
      · rw [eq_top_iff]
        intro q _
        have : ((q, 0) : ℚ × ZMod 2) ∈ AddSubgroup.prod A (⊤ : AddSubgroup (ZMod 2)) :=
          h ▸ AddSubgroup.mem_top _
        exact (AddSubgroup.mem_prod.1 this).1
      · have h2 : ∀ c : ZMod 2, ((0, c) : ℚ × ZMod 2) ∈ L := fun c =>
          hL.le (AddSubgroup.mem_prod.2 ⟨A.zero_mem, AddSubgroup.mem_top _⟩)
        let B : AddSubgroup ℚ := L.comap (AddMonoidHom.inl ℚ (ZMod 2))
        have hAB : A < B := by
          refine lt_of_le_of_ne (fun a ha => ?_) (fun e => ?_)
          · exact hL.le (AddSubgroup.mem_prod.2 ⟨ha, AddSubgroup.mem_top _⟩)
          · obtain ⟨⟨q, c⟩, hx, hn⟩ := exists_mem_notMem_of_lt hL
            apply hn
            refine AddSubgroup.mem_prod.2 ⟨?_, AddSubgroup.mem_top _⟩
            rw [e]
            show ((q, 0) : ℚ × ZMod 2) ∈ L
            have := L.sub_mem hx (h2 c)
            simpa using this
        have hBt := hA.2 B hAB
        rw [eq_top_iff]
        rintro ⟨q, c⟩ -
        have h1 : ((q, 0) : ℚ × ZMod 2) ∈ L :=
          show q ∈ B from hBt ▸ AddSubgroup.mem_top _
        simpa using L.add_mem h1 (h2 c)
    have e := honly _ this
    have m : ((0, 1) : ℚ × ZMod 2) ∈ AddSubgroup.prod A (⊤ : AddSubgroup (ZMod 2)) :=
      AddSubgroup.mem_prod.2 ⟨A.zero_mem, AddSubgroup.mem_top _⟩
    rw [e] at m
    exact one_ne_zero (AddSubgroup.mem_bot.1 (AddSubgroup.mem_prod.1 m).2)
  · intro hfg
    have : Module.Finite ℤ (ℚ × ZMod 2) := Module.Finite.iff_addGroup_fg.2 hfg
    have : IsCoatomic (AddSubgroup (ℚ × ZMod 2)) :=
      (AddSubgroup.toIntSubmodule (M := ℚ × ZMod 2)).isCoatomic_iff.2 inferInstance
    rcases this.eq_top_or_exists_le_coatom
        (AddSubgroup.prod (⊥ : AddSubgroup ℚ) (⊤ : AddSubgroup (ZMod 2))) with h | ⟨N, hN, hle⟩
    · exact hB.1 h
    · rw [honly N hN, hQ] at hle
      exact hB.2.1 hle

/-! ### Well defined does not give injective -/

/-- grp.order.false-well-defined-so-injective.witness -/
theorem well_defined_not_injective :
    (∀ x x' : ℤ, (x : ZMod 4) = (x' : ZMod 4) →
      ((2 * x : ℤ) : ZMod 4) = ((2 * x' : ℤ) : ZMod 4)) ∧
    ∃ f : ZMod 4 → ZMod 4, (∀ x : ℤ, f x = ((2 * x : ℤ) : ZMod 4)) ∧
      f 0 = 0 ∧ f 2 = 0 ∧ (0 : ZMod 4) ≠ 2 ∧ ¬ Function.Injective f := by
  refine ⟨fun x x' h => by push_cast; rw [h], fun y => 2 * y, fun x => by push_cast; rfl,
    by decide, by decide, by decide, fun h => ?_⟩
  have : (0 : ZMod 4) = 2 := h (by decide)
  exact absurd this (by decide)

/-! ### Sequences are not enough for Zorn's lemma -/

/-- grp.order.false-zorn-with-sequences.witness -/
theorem zorn_with_sequences :
    let P := {A : Set ℝ // A.Countable}
    Nonempty P ∧
    (∀ x : ℕ → P, Monotone x → ∃ b : P, ∀ n, x n ≤ b) ∧
    (∀ A : P, ∃ r : ℝ, r ∉ A.1 ∧ ∃ B : P, B.1 = insert r A.1 ∧ A < B) ∧
    (¬ ∃ m : P, IsMax m) ∧
    (∃ c : Set P, IsChain (· ≤ ·) c ∧ ¬ BddAbove c ∧ ¬ (⋃ A ∈ c, (A : P).1).Countable) ∧
    (∀ c : Set P, IsChain (· ≤ ·) c → ¬ BddAbove c →
      ¬ (⋃ A ∈ c, (A : P).1).Countable ∧ ¬ c.Countable) := by
  intro P
  have hbig : ∀ A : P, ∃ r : ℝ, r ∉ A.1 ∧ ∃ B : P, B.1 = insert r A.1 ∧ A < B := by
    intro A
    have : ∃ r : ℝ, r ∉ A.1 := by
      by_contra h
      push Not at h
      exact Cardinal.not_countable_real (A.2.mono fun r _ => h r)
    obtain ⟨r, hr⟩ := this
    refine ⟨r, hr, ⟨insert r A.1, A.2.insert r⟩, rfl, ?_⟩
    exact Set.ssubset_insert hr
  have hmax : ¬ ∃ m : P, IsMax m := by
    rintro ⟨m, hm⟩
    obtain ⟨_, _, B, _, h⟩ := hbig m
    exact hm.not_lt h
  have hchain : ∃ c : Set P, IsChain (· ≤ ·) c ∧ ¬ BddAbove c := by
    by_contra h
    push Not at h
    exact hmax (zorn_le h)
  have unb : ∀ c : Set P, ¬ BddAbove c → ¬ (⋃ A ∈ c, (A : P).1).Countable := by
    intro c hb h
    exact hb ⟨⟨_, h⟩, fun A hA => Set.subset_biUnion_of_mem (u := fun A : P => A.1) hA⟩
  have all : ∀ c : Set P, IsChain (· ≤ ·) c → ¬ BddAbove c →
      ¬ (⋃ A ∈ c, (A : P).1).Countable ∧ ¬ c.Countable := fun c _ hb =>
    ⟨unb c hb, fun h => unb c hb (h.biUnion fun A _ => A.2)⟩
  refine ⟨⟨⟨∅, Set.countable_empty⟩⟩, fun x _ => ?_, hbig, hmax, ?_, all⟩
  · refine ⟨⟨⋃ n, (x n).1, Set.countable_iUnion fun n => (x n).2⟩, fun n => ?_⟩
    exact Set.subset_iUnion (fun n => (x n).1) n
  · obtain ⟨c, hc, hb⟩ := hchain
    exact ⟨c, hc, hb, unb c hb⟩

/-! ### Chains and antichains among the divisors of 12 and of 30 -/

/-- Pairwise comparable under divisibility. -/
def Chain (s : Finset ℕ) : Prop := ∀ a ∈ s, ∀ b ∈ s, a ∣ b ∨ b ∣ a

/-- No two distinct elements comparable under divisibility. -/
def Antichain (s : Finset ℕ) : Prop := ∀ a ∈ s, ∀ b ∈ s, a ∣ b → a = b

instance : DecidablePred Chain := fun s => by unfold Chain; infer_instance

instance : DecidablePred Antichain := fun s => by unfold Antichain; infer_instance

/-- A chain of divisors of `n` contained in no larger chain of divisors of `n`. -/
def MaxChain (n : ℕ) (s : Finset ℕ) : Prop :=
  s ⊆ n.divisors ∧ Chain s ∧ ∀ t ⊆ n.divisors, Chain t → s ⊆ t → s = t

lemma maxChain_iff (n : ℕ) (s : Finset ℕ) :
    MaxChain n s ↔ s ∈ n.divisors.powerset.filter
      (fun s => Chain s ∧ ∀ x ∈ n.divisors, Chain (insert x s) → x ∈ s) := by
  rw [Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨hs, hc, hm⟩
    refine ⟨hs, hc, fun x hx hcx => ?_⟩
    have := hm (insert x s) (Finset.insert_subset hx hs) hcx (Finset.subset_insert _ _)
    rw [this]; exact Finset.mem_insert_self _ _
  · rintro ⟨hs, hc, hm⟩
    refine ⟨hs, hc, fun t ht hct hst => Finset.Subset.antisymm hst fun x hx => ?_⟩
    refine hm x (ht hx) fun a ha b hb => hct a ?_ b ?_
    · exact Finset.insert_subset hx hst ha
    · exact Finset.insert_subset hx hst hb

/-- x.grp.order.chains-and-antichains.01.solution -/
theorem chains_of_divisors :
    -- divisors of 12: maximal chains
    (∀ s, MaxChain 12 s ↔ s ∈ ({{1, 2, 4, 12}, {1, 2, 6, 12}, {1, 3, 6, 12}} :
      Finset (Finset ℕ))) ∧
    -- height 3: the longest chains have 4 elements
    ((Nat.divisors 12).powerset.filter Chain).sup Finset.card = 3 + 1 ∧
    -- width 2
    ((Nat.divisors 12).powerset.filter Antichain).sup Finset.card = 2 ∧
    (Nat.divisors 12).powerset.filter (fun s => Antichain s ∧ s.card = 2) =
      {{2, 3}, {3, 4}, {4, 6}} ∧
    -- divisors of 30: maximal chains
    (∀ s, MaxChain 30 s ↔ s ∈ ({{1, 2, 6, 30}, {1, 2, 10, 30}, {1, 3, 6, 30},
      {1, 3, 15, 30}, {1, 5, 10, 30}, {1, 5, 15, 30}} : Finset (Finset ℕ))) ∧
    ({{1, 2, 6, 30}, {1, 2, 10, 30}, {1, 3, 6, 30}, {1, 3, 15, 30}, {1, 5, 10, 30},
      {1, 5, 15, 30}} : Finset (Finset ℕ)).card = 6 ∧
    ((Nat.divisors 30).powerset.filter Chain).sup Finset.card = 3 + 1 ∧
    ((Nat.divisors 30).powerset.filter Antichain).sup Finset.card = 3 ∧
    (Nat.divisors 30).powerset.filter (fun s => Antichain s ∧ s.card = 3) =
      {{2, 3, 5}, {6, 10, 15}} := by
  have h12 : (Nat.divisors 12).powerset.filter
      (fun s => Chain s ∧ ∀ x ∈ Nat.divisors 12, Chain (insert x s) → x ∈ s) =
      {{1, 2, 4, 12}, {1, 2, 6, 12}, {1, 3, 6, 12}} := by decide +kernel
  have h30 : (Nat.divisors 30).powerset.filter
      (fun s => Chain s ∧ ∀ x ∈ Nat.divisors 30, Chain (insert x s) → x ∈ s) =
      {{1, 2, 6, 30}, {1, 2, 10, 30}, {1, 3, 6, 30}, {1, 3, 15, 30}, {1, 5, 10, 30},
        {1, 5, 15, 30}} := by decide +kernel
  refine ⟨fun s => by rw [maxChain_iff, h12], by decide +kernel, by decide +kernel,
    by decide +kernel, fun s => by rw [maxChain_iff, h30], by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

end Arche.Lessons.Sol.L2.B10

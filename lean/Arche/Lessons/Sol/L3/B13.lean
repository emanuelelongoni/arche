import Mathlib

/-!
Certificates for worked solutions of exercises on group actions: orbit counting and the
orbit-stabiliser theorem.
-/

namespace Arche.Lessons.Sol.L3.B13

open scoped Pointwise LinearAlgebra.Projectivization

/-! ### A transitive action with at least two points has a derangement -/

theorem sum_fixed_of_transitive {G X : Type*} [Group G] [Fintype G] [MulAction G X] [Finite X]
    [MulAction.IsPretransitive G X] [Nonempty X] :
    ∑ g : G, Nat.card (MulAction.fixedBy X g) = Nat.card G := by
  classical
  have := Fintype.ofFinite X
  have : Fintype (Quotient (MulAction.orbitRel G X)) := Fintype.ofFinite _
  have h := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G X
  have h1 : Fintype.card (Quotient (MulAction.orbitRel G X)) = 1 := by
    rw [Fintype.card_eq_one_iff]
    obtain ⟨x⟩ := ‹Nonempty X›
    refine ⟨Quotient.mk'' x, fun q => ?_⟩
    induction q using Quotient.inductionOn with
    | h y => exact Quotient.sound (MulAction.exists_smul_eq G x y)
  rw [h1, one_mul] at h
  rw [Nat.card_eq_fintype_card, ← h]
  exact Finset.sum_congr rfl fun g _ => Nat.card_eq_fintype_card

/-- `x.grp.actions.orbit-stabiliser.07.solution`. -/
theorem derangement_of_transitive (G X : Type*) [Group G] [Finite G] [MulAction G X]
    [MulAction.IsPretransitive G X] [Nontrivial X] :
    ∃ g : G, ∀ x : X, g • x ≠ x := by
  classical
  have := Fintype.ofFinite G
  have : Finite X := by
    obtain ⟨x, _, _⟩ := exists_pair_ne X
    exact Finite.of_surjective (fun g : G => g • x) (MulAction.surjective_smul G x)
  by_contra hcon
  push Not at hcon
  have h := sum_fixed_of_transitive (G := G) (X := X)
  have hX : 1 < Nat.card X := Finite.one_lt_card
  have hone : Nat.card (MulAction.fixedBy X (1 : G)) = Nat.card X := by
    rw [MulAction.fixedBy_one_eq_univ, Nat.card_univ]
  have hlt : ∑ _g : G, 1 < ∑ g : G, Nat.card (MulAction.fixedBy X g) := by
    apply Finset.sum_lt_sum
    · intro g _
      obtain ⟨x, hx⟩ := hcon g
      have : Nonempty (MulAction.fixedBy X g) := ⟨⟨x, hx⟩⟩
      exact Nat.card_pos
    · exact ⟨1, Finset.mem_univ _, by rw [hone]; exact hX⟩
  rw [h, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ,
    Nat.card_eq_fintype_card] at hlt
  exact lt_irrefl _ hlt

/-! ### Exactly one fewer derangement than points -/

theorem card_derangements (G X : Type*) [Group G] [Finite G] [MulAction G X] [Finite X]
    [MulAction.IsPretransitive G X] (hn : 2 ≤ Nat.card X)
    (hfix : ∀ g : G, g ≠ 1 → ∀ x y : X, g • x = x → g • y = y → x = y) :
    Nat.card {g : G // ∀ x : X, g • x ≠ x} = Nat.card X - 1 := by
  classical
  have := Fintype.ofFinite G
  have : Nonempty X := (Nat.card_pos_iff.1 (by omega : 0 < Nat.card X)).1
  have h := sum_fixed_of_transitive (G := G) (X := X)
  have hone : Nat.card (MulAction.fixedBy X (1 : G)) = Nat.card X := by
    rw [MulAction.fixedBy_one_eq_univ, Nat.card_univ]
  have hterm : ∀ g ∈ Finset.univ.erase (1 : G), Nat.card (MulAction.fixedBy X g)
      = if (∀ x : X, g • x ≠ x) then 0 else 1 := by
    intro g hg
    have hg1 : g ≠ 1 := (Finset.mem_erase.1 hg).1
    split_ifs with hd
    · have : IsEmpty (MulAction.fixedBy X g) := ⟨fun x => hd x.1 x.2⟩
      exact Nat.card_of_isEmpty
    · push Not at hd
      obtain ⟨x, hx⟩ := hd
      rw [Nat.card_eq_one_iff_unique]
      exact ⟨⟨fun a b => Subtype.ext (hfix g hg1 _ _ a.2 b.2)⟩, ⟨⟨x, hx⟩⟩⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : G)), Finset.sum_congr rfl hterm,
    hone] at h
  have hD : Nat.card {g : G // ∀ x : X, g • x ≠ x}
      = ((Finset.univ.erase (1 : G)).filter fun g => ∀ x : X, g • x ≠ x).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    refine ⟨fun hg => ⟨?_, hg⟩, fun hg => hg.2⟩
    rintro rfl
    obtain ⟨x⟩ := ‹Nonempty X›
    exact hg x (one_smul _ _)
  have hsum : ∑ g ∈ Finset.univ.erase (1 : G), (if (∀ x : X, g • x ≠ x) then 0 else 1)
      = ((Finset.univ.erase (1 : G)).filter fun g => ¬ ∀ x : X, g • x ≠ x).card := by
    rw [Finset.card_filter]
    exact Finset.sum_congr rfl fun g _ => by split_ifs <;> rfl
  have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.univ.erase (1 : G))
    (fun g => ∀ x : X, g • x ≠ x)
  have hcard : (Finset.univ.erase (1 : G)).card + 1 = Nat.card G := by
    rw [Finset.card_erase_add_one (Finset.mem_univ _), Finset.card_univ, Nat.card_eq_fintype_card]
  rw [hsum] at h
  omega

/-- The maps `x ↦ a x + b` with `a ≠ 0` on the field with five elements. -/
def aff : Subgroup (Equiv.Perm (ZMod 5)) where
  carrier := {s | ∃ a b : ZMod 5, a ≠ 0 ∧ ∀ x, s x = a * x + b}
  one_mem' := ⟨1, 0, by decide, fun x => by simp⟩
  mul_mem' := by
    rintro s t ⟨a, b, ha, hs⟩ ⟨c, d, hc, ht⟩
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    refine ⟨a * c, a * d + b, mul_ne_zero ha hc, fun x => ?_⟩
    rw [Equiv.Perm.mul_apply, hs, ht]; ring
  inv_mem' := by
    rintro s ⟨a, b, ha, hs⟩
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    refine ⟨a⁻¹, -(a⁻¹ * b), inv_ne_zero ha, fun x => ?_⟩
    apply s.injective
    rw [show s (s⁻¹ x) = x from s.apply_symm_apply x, hs (a⁻¹ * x + -(a⁻¹ * b))]
    rw [mul_add, mul_neg, mul_inv_cancel_left₀ ha, mul_inv_cancel_left₀ ha]
    ring

theorem aff_fix : ∀ a b : ZMod 5, a ≠ 0 → ¬ (a = 1 ∧ b = 0) →
    ∀ x y : ZMod 5, a * x + b = x → a * y + b = y → x = y := by decide

theorem aff_der : ∀ a b : ZMod 5, a ≠ 0 →
    ((∀ x : ZMod 5, a * x + b ≠ x) ↔ (a = 1 ∧ b ≠ 0)) := by decide

theorem a4_cases : ∀ g : alternatingGroup (Fin 4), g = 1 ∨
    ((g : Equiv.Perm (Fin 4)).cycleType = {3} ∧
      (Finset.univ.filter fun x => (g : Equiv.Perm (Fin 4)) x = x).card = 1) ∨
    ((g : Equiv.Perm (Fin 4)).cycleType = {2, 2} ∧
      ∀ x, (g : Equiv.Perm (Fin 4)) x ≠ x) := by decide

theorem a4_trans : ∀ x y : Fin 4, ∃ g : alternatingGroup (Fin 4),
    (g : Equiv.Perm (Fin 4)) x = y := by decide

theorem a4_fix : ∀ g : alternatingGroup (Fin 4), g ≠ 1 → ∀ x y : Fin 4,
    (g : Equiv.Perm (Fin 4)) x = x → (g : Equiv.Perm (Fin 4)) y = y → x = y := by decide

theorem aff_one : ∀ a b : ZMod 5, a ≠ 0 → a ≠ 1 →
    (Finset.univ.filter fun x : ZMod 5 => a * x + b = x).card = 1 := by decide

/-- `x.grp.actions.orbit-counting.15.solution`. -/
theorem fewDerangements :
    (∀ (G X : Type*) [Group G] [Finite G] [MulAction G X] [Finite X]
      [MulAction.IsPretransitive G X], 2 ≤ Nat.card X →
      (∀ g : G, g ≠ 1 → ∀ x y : X, g • x = x → g • y = y → x = y) →
      Nat.card {g : G // ∀ x : X, g • x ≠ x} = Nat.card X - 1) ∧
    -- A_4 on four points
    (MulAction.IsPretransitive (alternatingGroup (Fin 4)) (Fin 4) ∧
      (∀ g : alternatingGroup (Fin 4), g ≠ 1 → ∀ x y : Fin 4, g • x = x → g • y = y → x = y) ∧
      (∀ g : alternatingGroup (Fin 4), (∀ x : Fin 4, g • x ≠ x) ↔
        (g : Equiv.Perm (Fin 4)).cycleType = {2, 2}) ∧
      (∀ g : alternatingGroup (Fin 4), g = 1 ∨
        ((g : Equiv.Perm (Fin 4)).cycleType = {3} ∧
          (Finset.univ.filter fun x => (g : Equiv.Perm (Fin 4)) x = x).card = 1) ∨
        ((g : Equiv.Perm (Fin 4)).cycleType = {2, 2} ∧
          ∀ x, (g : Equiv.Perm (Fin 4)) x ≠ x)) ∧
      Nat.card {g : alternatingGroup (Fin 4) // ∀ x : Fin 4, g • x ≠ x} = 3) ∧
    -- the maps x ↦ a x + b on F_5
    (MulAction.IsPretransitive aff (ZMod 5) ∧
      (∀ g : aff, g ≠ 1 → ∀ x y : ZMod 5, g • x = x → g • y = y → x = y) ∧
      (∀ g : aff, (∀ x : ZMod 5, g • x ≠ x) ↔
        ∃ b : ZMod 5, b ≠ 0 ∧ ∀ x, (g : Equiv.Perm (ZMod 5)) x = x + b) ∧
      (∀ (g : aff) (a b : ZMod 5), a ≠ 0 → a ≠ 1 →
        (∀ x, (g : Equiv.Perm (ZMod 5)) x = a * x + b) →
        Nat.card {x : ZMod 5 // g • x = x} = 1) ∧
      Nat.card {g : aff // ∀ x : ZMod 5, g • x ≠ x} = 4) := by
  refine ⟨fun G X _ _ _ _ _ hn hfix => card_derangements G X hn hfix, ?_, ?_⟩
  · have ht : MulAction.IsPretransitive (alternatingGroup (Fin 4)) (Fin 4) :=
      ⟨fun x y => a4_trans x y⟩
    have hf : ∀ g : alternatingGroup (Fin 4), g ≠ 1 → ∀ x y : Fin 4,
        g • x = x → g • y = y → x = y := fun g hg x y => a4_fix g hg x y
    refine ⟨ht, hf, fun g => ?_, a4_cases, ?_⟩
    · rcases a4_cases g with rfl | ⟨h3, h1⟩ | ⟨h2, hd⟩
      · refine ⟨fun h => absurd (one_smul _ (0 : Fin 4)) (h 0), fun h => ?_⟩
        rw [OneMemClass.coe_one, Equiv.Perm.cycleType_one] at h
        exact absurd h.symm (by decide)
      · refine ⟨fun h => ?_, fun h => ?_⟩
        · obtain ⟨x, hx⟩ := Finset.card_pos.1 (by rw [h1]; exact one_pos)
          exact absurd (Finset.mem_filter.1 hx).2 (h x)
        · rw [h3] at h
          exact absurd h (by decide)
      · exact ⟨fun _ => h2, fun _ x => hd x⟩
    · rw [card_derangements _ _ (by simp) hf]; simp
  · have ht : MulAction.IsPretransitive aff (ZMod 5) := by
      refine ⟨fun x y => ⟨⟨Equiv.addRight (y - x), 1, y - x, by decide, fun z => by simp⟩, ?_⟩⟩
      change x + (y - x) = y
      ring
    have hf : ∀ g : aff, g ≠ 1 → ∀ x y : ZMod 5, g • x = x → g • y = y → x = y := by
      rintro ⟨s, a, b, ha, hs⟩ hg x y hx hy
      change s x = x at hx
      change s y = y at hy
      rw [hs] at hx hy
      refine aff_fix a b ha (fun ⟨h1, h0⟩ => hg ?_) x y hx hy
      apply Subtype.ext
      apply Equiv.ext
      intro z
      simp [hs, h1, h0]
    have h1 : ∀ (g : aff) (a b : ZMod 5), a ≠ 0 → a ≠ 1 →
        (∀ x, (g : Equiv.Perm (ZMod 5)) x = a * x + b) →
        Nat.card {x : ZMod 5 // g • x = x} = 1 := by
      intro g a b ha ha1 hg
      have e : ∀ x : ZMod 5, g • x = x ↔ a * x + b = x := fun x => by
        change (g : Equiv.Perm (ZMod 5)) x = x ↔ _
        rw [hg]
      rw [Nat.card_congr (Equiv.subtypeEquivRight e), Nat.card_eq_fintype_card,
        Fintype.card_subtype]
      exact aff_one a b ha ha1
    refine ⟨ht, hf, ?_, h1, ?_⟩
    · rintro ⟨s, a, b, ha, hs⟩
      change (∀ x, s x ≠ x) ↔ ∃ b : ZMod 5, b ≠ 0 ∧ ∀ x, s x = x + b
      simp only [hs]
      rw [aff_der a b ha]
      constructor
      · rintro ⟨rfl, hb⟩
        exact ⟨b, hb, fun x => by rw [one_mul]⟩
      · rintro ⟨c, hc, h⟩
        have h0 := h 0
        have h1 := h 1
        simp only [mul_zero, zero_add, mul_one] at h0 h1
        subst h0
        exact ⟨add_right_cancel h1, hc⟩
    · rw [card_derangements _ _ (by simp) hf]; simp

/-! ### The symmetries of a hexagon -/

/-- The dihedral group of order 12 acting on the vertices `0, …, 5` of a hexagon. -/
instance hexAction : MulAction (DihedralGroup 6) (ZMod 6) where
  smul g x := match g with
    | .r i => x - i
    | .sr i => i - x
  one_smul x := by
    change x - 0 = x
    exact sub_zero x
  mul_smul g h x := by
    rcases g with i | i <;> rcases h with j | j
    · change x - (i + j) = x - j - i
      ring
    · change (j - i) - x = (j - x) - i
      ring
    · change (i + j) - x = i - (x - j)
      ring
    · change x - (j - i) = i - (j - x)
      ring

theorem orbit_eq_image {G X : Type*} [Group G] [Fintype G] [MulAction G X] [DecidableEq X]
    (x : X) : Nat.card (MulAction.orbit G x) = (Finset.univ.image fun g : G => g • x).card := by
  have : MulAction.orbit G x = ↑(Finset.univ.image fun g : G => g • x) := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; rfl
  rw [this, Nat.card_coe_set_eq, Set.ncard_coe_finset]

/-- `x.grp.actions.orbit-stabiliser.02.solution`. -/
theorem hexagon :
    -- the group and its action
    (Nat.card (DihedralGroup 6) = 12 ∧ FaithfulSMul (DihedralGroup 6) (ZMod 6) ∧
      (∀ i x : ZMod 6, DihedralGroup.r i • x = x - i) ∧
      (∀ i x : ZMod 6, DihedralGroup.sr i • x = i - x) ∧
      -- reflections through two vertices (even) and through two midpoints (odd)
      (∀ i : ZMod 6, (Finset.univ.filter fun x : ZMod 6 => DihedralGroup.sr i • x = x).card
        = if i ∈ ({0, 2, 4} : Finset (ZMod 6)) then 2 else 0)) ∧
    -- (a) vertices
    (Nat.card (MulAction.orbit (DihedralGroup 6) (0 : ZMod 6)) = 6 ∧
      ∀ g : DihedralGroup 6, g • (0 : ZMod 6) = 0 ↔ g = .r 0 ∨ g = .sr 0) ∧
    -- (b) long diagonals
    (Nat.card (MulAction.orbit (DihedralGroup 6) ({0, 3} : Finset (ZMod 6))) = 3 ∧
      ∀ g : DihedralGroup 6, g • ({0, 3} : Finset (ZMod 6)) = {0, 3} ↔
        g = .r 0 ∨ g = .r 3 ∨ g = .sr 0 ∨ g = .sr 3) ∧
    -- (c) the two triangles
    (Nat.card (MulAction.orbit (DihedralGroup 6) ({0, 2, 4} : Finset (ZMod 6))) = 2 ∧
      DihedralGroup.r (1 : ZMod 6) • ({0, 2, 4} : Finset (ZMod 6)) = {1, 3, 5} ∧
      DihedralGroup.r (1 : ZMod 6) • ({1, 3, 5} : Finset (ZMod 6)) = {0, 2, 4} ∧
      (∀ g : DihedralGroup 6, g • ({0, 2, 4} : Finset (ZMod 6)) = {0, 2, 4} ↔
        g = .r 0 ∨ g = .r 2 ∨ g = .r 4 ∨ g = .sr 0 ∨ g = .sr 2 ∨ g = .sr 4) ∧
      -- each of those reflections fixes one corner of the triangle and swaps the other two
      ∀ i ∈ ({0, 2, 4} : Finset (ZMod 6)), (({0, 2, 4} : Finset (ZMod 6)).filter
        fun x => DihedralGroup.sr i • x = x).card = 1) := by
  refine ⟨⟨?_, ⟨fun {g h} e => ?_⟩, fun _ _ => rfl, fun _ _ => rfl, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [DihedralGroup.nat_card]
  · have key : ∀ g h : DihedralGroup 6, (∀ x : ZMod 6, g • x = h • x) → g = h := by decide
    exact key g h e
  · decide
  · rw [orbit_eq_image]; decide
  · decide
  · rw [orbit_eq_image]; decide
  · decide
  · rw [orbit_eq_image]; decide
  · decide
  · decide
  · decide
  · decide

/-! ### Restricting to a subgroup -/

/-- `x.grp.actions.orbit-stabiliser.05.solution`. -/
theorem restriction_false :
    (let H := Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1);
      (H : Set (Equiv.Perm (Fin 3))) = {1, Equiv.swap 0 1} ∧
      Nat.card (MulAction.orbit (Equiv.Perm (Fin 3)) (0 : Fin 3)) = 3 ∧
      MulAction.orbit H (0 : Fin 3) = {0, 1} ∧
      Nat.card (MulAction.orbit H (0 : Fin 3)) = 2 ∧
      MulAction.orbit H (2 : Fin 3) = {2}) ∧
    (¬ ∀ (G X : Type) [Group G] [Finite G] [MulAction G X] (H : Subgroup G) (x : X),
      Nat.card (MulAction.orbit H x) ∣ Nat.card (MulAction.orbit G x)) ∧
    -- what is true
    (∀ (G X : Type*) [Group G] [Finite G] [MulAction G X] (H : Subgroup G) (x : X),
      MulAction.orbit H x ⊆ MulAction.orbit G x ∧
      Nat.card (MulAction.orbit H x) ∣ Nat.card H ∧
      Nat.card (MulAction.orbit G x) ∣ Nat.card G ∧
      MulAction.orbit G x = ⋃ y ∈ MulAction.orbit G x, MulAction.orbit H y) := by
  have hcard : ∀ s : Equiv.Perm (Fin 3), s ∈ Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1) ↔
      s = 1 ∨ s = Equiv.swap 0 1 := by
    intro s
    constructor
    · rintro ⟨k, rfl⟩
      have h2 : Equiv.swap (0 : Fin 3) 1 ^ (2 : ℤ) = 1 := by
        rw [zpow_two, Equiv.swap_mul_self]
      change Equiv.swap (0 : Fin 3) 1 ^ k = 1 ∨ Equiv.swap (0 : Fin 3) 1 ^ k = Equiv.swap 0 1
      rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
      · left; rw [zpow_mul, h2, one_zpow]
      · right; rw [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one]
    · rintro (rfl | rfl)
      · exact one_mem _
      · exact Subgroup.mem_zpowers _
  have horb : ∀ x y : Fin 3, y ∈ MulAction.orbit (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)) x
      ↔ y = x ∨ y = Equiv.swap 0 1 x := by
    intro x y
    constructor
    · rintro ⟨⟨s, hs⟩, rfl⟩
      change s x = x ∨ s x = _
      rcases (hcard s).1 hs with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact MulAction.mem_orbit_self _
      · exact ⟨⟨_, Subgroup.mem_zpowers _⟩, rfl⟩
  have h3 : Nat.card (MulAction.orbit (Equiv.Perm (Fin 3)) (0 : Fin 3)) = 3 := by
    rw [orbit_eq_image]; decide
  have h2 : MulAction.orbit (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)) (0 : Fin 3) = {0, 1} := by
    ext y
    rw [horb, Equiv.swap_apply_left]
    rfl
  have h2c : Nat.card (MulAction.orbit (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)) (0 : Fin 3))
      = 2 := by
    rw [h2, Nat.card_coe_set_eq]
    exact Set.ncard_pair (by decide)
  refine ⟨⟨?_, h3, h2, h2c, ?_⟩, ?_, ?_⟩
  · ext s; exact hcard s
  · ext y
    rw [horb, Set.mem_singleton_iff, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide), or_self]
  · intro h
    have := h (Equiv.Perm (Fin 3)) (Fin 3) (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)) 0
    rw [h2c, h3] at this
    exact absurd this (by decide)
  · intro G X _ _ _ H x
    have dvd : ∀ (K : Type _) [Group K] [MulAction K X], Nat.card (MulAction.orbit K x)
        ∣ Nat.card K := by
      intro K _ _
      rw [Nat.card_congr (MulAction.orbitEquivQuotientStabilizer K x)]
      exact Subgroup.card_quotient_dvd_card _
    refine ⟨?_, dvd H, dvd G, ?_⟩
    · rintro _ ⟨h, rfl⟩
      exact ⟨(h : G), rfl⟩
    · apply Set.Subset.antisymm
      · intro y hy
        exact Set.mem_biUnion hy (MulAction.mem_orbit_self y)
      · refine Set.iUnion₂_subset fun y hy => ?_
        rintro _ ⟨h, rfl⟩
        exact MulAction.mem_orbit_of_mem_orbit (h : G) hy

/-! ### Three orbits of sizes 1, 2, 3 -/

theorem orbit_zpowers_eq (g : Equiv.Perm (Fin 6)) (h6 : orderOf g = 6) (x : Fin 6) :
    MulAction.orbit (Subgroup.zpowers g) x
      = ↑(Finset.univ.image fun k : Fin 6 => (g ^ (k : ℕ)) x) := by
  ext y
  simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
  constructor
  · rintro ⟨⟨s, hs⟩, rfl⟩
    rw [mem_zpowers_iff_mem_range_orderOf, h6] at hs
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hs
    exact ⟨⟨k, Finset.mem_range.1 hk⟩, rfl⟩
  · rintro ⟨k, rfl⟩
    exact ⟨⟨g ^ (k : ℕ), Subgroup.npow_mem_zpowers _ _⟩, rfl⟩

/-- `x.grp.actions.orbit-stabiliser.06.solution`. -/
theorem threeOrbits :
    -- no smaller group will do
    (∀ (G X : Type*) [Group G] [Finite G] [MulAction G X] (y z : X),
      Nat.card (MulAction.orbit G y) = 2 → Nat.card (MulAction.orbit G z) = 3 →
      2 ∣ Nat.card G ∧ 3 ∣ Nat.card G ∧ 6 ∣ Nat.card G ∧ 6 ≤ Nat.card G) ∧
    -- the cyclic example
    (let g : Equiv.Perm (Fin 6) := Equiv.swap 0 1 * (Equiv.swap 2 3 * Equiv.swap 3 4);
      orderOf g = 6 ∧ Nat.card (Subgroup.zpowers g) = 6 ∧
      MulAction.orbit (Subgroup.zpowers g) (0 : Fin 6) = {0, 1} ∧
      MulAction.orbit (Subgroup.zpowers g) (2 : Fin 6) = {2, 3, 4} ∧
      MulAction.orbit (Subgroup.zpowers g) (5 : Fin 6) = {5}) ∧
    -- the example with S_3
    (let X := Fin 3 ⊕ (Equiv.Perm (Fin 3) ⧸ alternatingGroup (Fin 3)) ⊕ Unit;
      let a : X := .inl 0;
      let b : X := .inr (.inl (QuotientGroup.mk 1));
      let c : X := .inr (.inr ());
      Nat.card (Equiv.Perm (Fin 3)) = 6 ∧
      Nat.card (MulAction.orbit (Equiv.Perm (Fin 3)) a) = 3 ∧
      Nat.card (MulAction.orbit (Equiv.Perm (Fin 3)) b) = 2 ∧
      Nat.card (MulAction.orbit (Equiv.Perm (Fin 3)) c) = 1 ∧
      (∀ x : X, x ∈ MulAction.orbit (Equiv.Perm (Fin 3)) a ∨
        x ∈ MulAction.orbit (Equiv.Perm (Fin 3)) b ∨
        x ∈ MulAction.orbit (Equiv.Perm (Fin 3)) c) ∧
      a ∉ MulAction.orbit (Equiv.Perm (Fin 3)) b ∧
      a ∉ MulAction.orbit (Equiv.Perm (Fin 3)) c ∧
      b ∉ MulAction.orbit (Equiv.Perm (Fin 3)) c) := by
  refine ⟨?_, ?_, ?_⟩
  · intro G X _ _ _ y z hy hz
    have dvd : ∀ x : X, Nat.card (MulAction.orbit G x) ∣ Nat.card G := by
      intro x
      rw [Nat.card_congr (MulAction.orbitEquivQuotientStabilizer G x)]
      exact Subgroup.card_quotient_dvd_card _
    have h2 := dvd y
    have h3 := dvd z
    rw [hy] at h2
    rw [hz] at h3
    have h6 : 6 ∣ Nat.card G := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 3) h2 h3
    exact ⟨h2, h3, h6, Nat.le_of_dvd Nat.card_pos h6⟩
  · intro g
    have h6 : orderOf g = 6 := by
      rw [orderOf_eq_iff (by norm_num)]
      refine ⟨by decide, fun m hm h0 => ?_⟩
      interval_cases m <;> decide
    refine ⟨h6, by rw [Nat.card_zpowers, h6], ?_, ?_, ?_⟩
    all_goals
      rw [orbit_zpowers_eq g h6]
      have : ∀ (s : Finset (Fin 6)) (t : Set (Fin 6)), (∀ y, y ∈ s ↔ y ∈ t) → (s : Set (Fin 6)) = t :=
        fun s t h => Set.ext h
      apply this
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      decide
  · intro X a b c
    have orbA : ∀ x : X, x ∈ MulAction.orbit (Equiv.Perm (Fin 3)) a ↔ ∃ i : Fin 3, x = .inl i := by
      intro x
      constructor
      · rintro ⟨s, rfl⟩
        exact ⟨s 0, rfl⟩
      · rintro ⟨i, rfl⟩
        exact ⟨Equiv.swap 0 i, congrArg Sum.inl (Equiv.swap_apply_left 0 i)⟩
    have orbB : ∀ x : X, x ∈ MulAction.orbit (Equiv.Perm (Fin 3)) b ↔
        ∃ q : Equiv.Perm (Fin 3) ⧸ alternatingGroup (Fin 3), x = .inr (.inl q) := by
      intro x
      constructor
      · rintro ⟨s, rfl⟩
        exact ⟨s • QuotientGroup.mk 1, rfl⟩
      · rintro ⟨q, rfl⟩
        obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective q
        refine ⟨s, ?_⟩
        change Sum.inr (Sum.inl (QuotientGroup.mk (s * 1))) = _
        rw [mul_one]
    have orbC : MulAction.orbit (Equiv.Perm (Fin 3)) c = {c} := by
      ext x
      constructor
      · rintro ⟨s, rfl⟩
        rfl
      · rintro rfl
        exact MulAction.mem_orbit_self _
    refine ⟨by rw [Nat.card_perm]; simp [Nat.factorial], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have : MulAction.orbit (Equiv.Perm (Fin 3)) a = Set.range (Sum.inl : Fin 3 → X) := by
        ext x
        rw [orbA]
        exact ⟨fun ⟨i, h⟩ => ⟨i, h.symm⟩, fun ⟨i, h⟩ => ⟨i, h.symm⟩⟩
      rw [this, Nat.card_range_of_injective Sum.inl_injective]
      simp
    · have : MulAction.orbit (Equiv.Perm (Fin 3)) b = Set.range
          (fun q : Equiv.Perm (Fin 3) ⧸ alternatingGroup (Fin 3) => (Sum.inr (Sum.inl q) : X)) := by
        ext x
        rw [orbB]
        exact ⟨fun ⟨i, h⟩ => ⟨i, h.symm⟩, fun ⟨i, h⟩ => ⟨i, h.symm⟩⟩
      rw [this, Nat.card_range_of_injective
        (fun p q h => Sum.inl_injective (Sum.inr_injective h))]
      change (alternatingGroup (Fin 3)).index = 2
      exact alternatingGroup.index_eq_two
    · rw [orbC]; simp
    · rintro (i | q | u)
      · exact Or.inl ((orbA _).2 ⟨i, rfl⟩)
      · exact Or.inr (Or.inl ((orbB _).2 ⟨q, rfl⟩))
      · exact Or.inr (Or.inr (by rw [orbC]; rfl))
    · rw [orbB]; rintro ⟨q, h⟩; exact Sum.inl_ne_inr h
    · rw [orbC]; intro h; exact Sum.inl_ne_inr h
    · rw [orbC]; intro h; exact Sum.inl_ne_inr (Sum.inr_injective h)

/-! ### The cosets `hK` and the size of `HK` -/

/-- `x.grp.actions.orbit-stabiliser.08.solution`. -/
theorem cosetsAndProduct :
    (∀ (G : Type*) [Group G] (H K : Subgroup G) [Finite H] [Finite K],
      (Set.range fun h : H => (h : G) • (K : Set G)).ncard = (K.subgroupOf H).index ∧
      ((H : Set G) * (K : Set G)).ncard * Nat.card (H ⊓ K : Subgroup G)
        = Nat.card H * Nat.card K) ∧
    -- HK need not be a subgroup
    (¬ ∃ S : Subgroup (Equiv.Perm (Fin 3)), (S : Set (Equiv.Perm (Fin 3)))
      = (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1) : Set (Equiv.Perm (Fin 3)))
        * (Subgroup.zpowers (Equiv.swap (1 : Fin 3) 2) : Set (Equiv.Perm (Fin 3)))) := by
  constructor
  · intro G _ H K _ _
    -- the orbit of the coset K under H
    let O : Set (G ⧸ K) := MulAction.orbit H ((1 : G) : G ⧸ K)
    have hstab : MulAction.stabilizer H ((1 : G) : G ⧸ K) = K.subgroupOf H := by
      ext h
      rw [MulAction.mem_stabilizer_iff, Subgroup.mem_subgroupOf]
      change (((h : G) * 1 : G) : G ⧸ K) = ((1 : G) : G ⧸ K) ↔ (h : G) ∈ K
      rw [mul_one, QuotientGroup.eq, mul_one, inv_mem_iff]
    have hO : Nat.card O = (K.subgroupOf H).index := by
      rw [← hstab]
      exact Nat.card_congr (MulAction.orbitEquivQuotientStabilizer H _)
    have hmem : ∀ q : G ⧸ K, q ∈ O ↔ ∃ h : H, ((h : G) : G ⧸ K) = q := by
      intro q
      constructor
      · rintro ⟨h, rfl⟩
        refine ⟨h, ?_⟩
        change _ = (((h : G) * 1 : G) : G ⧸ K)
        rw [mul_one]
      · rintro ⟨h, rfl⟩
        refine ⟨h, ?_⟩
        change (((h : G) * 1 : G) : G ⧸ K) = _
        rw [mul_one]
    have hsets : (Set.range fun h : H => (h : G) • (K : Set G)).ncard = Nat.card O := by
      let f : G ⧸ K → Set G := Quotient.lift (fun g : G => g • (K : Set G)) fun a b hab => by
        rw [leftCoset_eq_iff]
        exact QuotientGroup.leftRel_apply.1 hab
      have hf : Function.Injective f := by
        intro p q h
        induction p using QuotientGroup.induction_on with
        | H a =>
          induction q using QuotientGroup.induction_on with
          | H b => exact QuotientGroup.eq.2 ((leftCoset_eq_iff K).1 h)
      have : (Set.range fun h : H => (h : G) • (K : Set G)) = f '' O := by
        ext s
        constructor
        · rintro ⟨h, rfl⟩
          exact ⟨_, (hmem _).2 ⟨h, rfl⟩, rfl⟩
        · rintro ⟨q, hq, rfl⟩
          obtain ⟨h, rfl⟩ := (hmem q).1 hq
          exact ⟨h, rfl⟩
      rw [this, Set.ncard_image_of_injective _ hf, Nat.card_coe_set_eq]
    refine ⟨hsets.trans hO, ?_⟩
    have hHK : (H : Set G) * (K : Set G) = QuotientGroup.mk ⁻¹' O := by
      ext g
      rw [Set.mem_preimage, hmem, Set.mem_mul]
      constructor
      · rintro ⟨h, hh, k, hk, rfl⟩
        exact ⟨⟨h, hh⟩, QuotientGroup.eq.2 (by simpa using hk)⟩
      · rintro ⟨⟨h, hh⟩, e⟩
        exact ⟨h, hh, h⁻¹ * g, QuotientGroup.eq.1 e, by group⟩
    have hcount : ((H : Set G) * (K : Set G)).ncard = Nat.card K * (K.subgroupOf H).index := by
      rw [hHK, ← Nat.card_coe_set_eq,
        Nat.card_congr (QuotientGroup.preimageMkEquivSubgroupProdSet K O), Nat.card_prod, hO]
    have hinf : Nat.card (H ⊓ K : Subgroup G) = Nat.card (K.subgroupOf H) := by
      rw [← Subgroup.inf_subgroupOf_left K H]
      exact (Nat.card_congr (Subgroup.subgroupOfEquivOfLe
        (inf_le_left : H ⊓ K ≤ H)).toEquiv).symm
    rw [hcount, hinf, ← Subgroup.card_mul_index (K.subgroupOf H)]
    ring
  · rintro ⟨S, hS⟩
    have inv2 : ∀ (s x : Equiv.Perm (Fin 3)), s * s = 1 → x ∈ Subgroup.zpowers s →
        x = 1 ∨ x = s := by
      rintro s x hs ⟨k, rfl⟩
      have h2 : s ^ (2 : ℤ) = 1 := by rw [zpow_two, hs]
      change s ^ k = 1 ∨ s ^ k = s
      rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
      · left; rw [zpow_mul, h2, one_zpow]
      · right; rw [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one]
    have ha : Equiv.swap (0 : Fin 3) 1 ∈ S := by
      rw [← SetLike.mem_coe, hS]
      exact ⟨_, Subgroup.mem_zpowers _, 1, one_mem _, mul_one _⟩
    have hb : Equiv.swap (1 : Fin 3) 2 ∈ S := by
      rw [← SetLike.mem_coe, hS]
      exact ⟨1, one_mem _, _, Subgroup.mem_zpowers _, one_mul _⟩
    have hab := mul_mem hb ha
    rw [← SetLike.mem_coe, hS] at hab
    obtain ⟨h, hh, k, hk, e⟩ := hab
    rcases inv2 _ _ (Equiv.swap_mul_self _ _) hh with rfl | rfl <;>
      rcases inv2 _ _ (Equiv.swap_mul_self _ _) hk with rfl | rfl <;>
      exact absurd e (by decide)

/-! ### Avoiding every conjugate -/

/-- `x.grp.actions.orbit-stabiliser.09.solution`. -/
theorem avoidsConjugates (G : Type*) [Group G] [Finite G] (H : Subgroup G) (hH : H ≠ ⊤) :
    ∃ x : G, ∀ g : G, x ∉ (fun h => g * h * g⁻¹) '' (H : Set G) := by
  have : Nontrivial (G ⧸ H) := by
    rw [← Finite.one_lt_card_iff_nontrivial]
    exact Subgroup.one_lt_index_of_ne_top hH
  obtain ⟨x, hx⟩ := derangement_of_transitive G (G ⧸ H)
  refine ⟨x, fun g ⟨h, hh, e⟩ => hx (g : G ⧸ H) ?_⟩
  change ((x * g : G) : G ⧸ H) = (g : G ⧸ H)
  rw [QuotientGroup.eq]
  have : (x * g)⁻¹ * g = h⁻¹ := by
    rw [← e]; group
  rw [this]
  exact inv_mem hh

/-! ### `GL₂(F_p)` acting on vectors, lines and pairs of lines -/

section Lines
set_option linter.unusedSectionVars false

variable {K V : Type*} [Field K] [Finite K] [AddCommGroup V] [Module K V]

local notation "GLV" => LinearMap.GeneralLinearGroup K V

theorem exists_gl_pair (hV : Module.finrank K V = 2) {u v u' v' : V}
    (h : LinearIndependent K ![u, v]) (h' : LinearIndependent K ![u', v']) :
    ∃ g : GLV, g • u = u' ∧ g • v = v' := by
  have hc : Fintype.card (Fin 2) = Module.finrank K V := by rw [hV, Fintype.card_fin]
  let b := basisOfLinearIndependentOfCardEqFinrank h hc
  let b' := basisOfLinearIndependentOfCardEqFinrank h' hc
  let e : V ≃ₗ[K] V := b.equiv b' (Equiv.refl _)
  have he : ∀ i, e (![u, v] i) = ![u', v'] i := by
    intro i
    have := b.equiv_apply i b' (Equiv.refl _)
    simpa only [b, b', coe_basisOfLinearIndependentOfCardEqFinrank, Equiv.refl_apply] using this
  refine ⟨LinearMap.GeneralLinearGroup.ofLinearEquiv e, ?_, ?_⟩
  · exact he 0
  · exact he 1

theorem indep_of_lines {L M : ℙ K V} (h : L ≠ M) : LinearIndependent K ![L.rep, M.rep] := by
  have := Projectivization.independent_iff.1 ((Projectivization.independent_pair_iff_ne L M).2 h)
  have e : Projectivization.rep ∘ ![L, M] = ![L.rep, M.rep] := by
    funext i; fin_cases i <;> rfl
  rwa [e] at this

theorem smul_line_eq {g : GLV} {L : ℙ K V} {v : V} (hv : v ≠ 0) (h : g • L.rep = v) :
    g • L = Projectivization.mk K v hv := by
  conv_lhs => rw [← L.mk_rep]
  rw [Projectivization.smul_mk]
  simp only [h]

theorem exists_gl_lines (hV : Module.finrank K V = 2) {L M L' M' : ℙ K V}
    (h : L ≠ M) (h' : L' ≠ M') : ∃ g : GLV, g • L = L' ∧ g • M = M' := by
  obtain ⟨g, h1, h2⟩ := exists_gl_pair hV (indep_of_lines h) (indep_of_lines h')
  refine ⟨g, ?_, ?_⟩
  · rw [smul_line_eq L'.rep_ne_zero h1, L'.mk_rep]
  · rw [smul_line_eq M'.rep_ne_zero h2, M'.mk_rep]

theorem card_lines (hV : Module.finrank K V = 2) : Nat.card (ℙ K V) = Nat.card K + 1 :=
  Projectivization.card_of_finrank_two K V hV

theorem exists_two_lines (hV : Module.finrank K V = 2) : ∃ L M : ℙ K V, L ≠ M := by
  have : Module.Finite K V := Module.finite_of_finrank_eq_succ hV
  have : Finite V := Module.finite_of_finite K
  have h1 : 1 < Nat.card K := Finite.one_lt_card
  have : 1 < Nat.card (ℙ K V) := by rw [card_lines hV]; omega
  have : Nontrivial (ℙ K V) := Finite.one_lt_card_iff_nontrivial.1 this
  exact exists_pair_ne _

theorem lines_transitive (hV : Module.finrank K V = 2) (L L' : ℙ K V) :
    ∃ g : GLV, g • L = L' := by
  obtain ⟨P, Q, hPQ⟩ := exists_two_lines hV
  have other : ∀ L : ℙ K V, ∃ M, L ≠ M := by
    intro L
    by_cases h : L = P
    · exact ⟨Q, h ▸ hPQ⟩
    · exact ⟨P, h⟩
  obtain ⟨M, hM⟩ := other L
  obtain ⟨M', hM'⟩ := other L'
  obtain ⟨g, hg, -⟩ := exists_gl_lines hV hM hM'
  exact ⟨g, hg⟩

theorem vectors_transitive (hV : Module.finrank K V = 2) {v w : V} (hv : v ≠ 0) (hw : w ≠ 0) :
    ∃ g : GLV, g • v = w := by
  have other : ∀ v : V, v ≠ 0 → ∃ u, LinearIndependent K ![v, u] := by
    intro v hv
    obtain ⟨u, hu⟩ := exists_linearIndependent_pair_of_one_lt_finrank (R := K) (M := V)
      (by omega : 1 < Module.finrank K V) hv
    exact ⟨u, hu⟩
  obtain ⟨u, hu⟩ := other v hv
  obtain ⟨u', hu'⟩ := other w hw
  obtain ⟨g, hg, -⟩ := exists_gl_pair hV hu hu'
  exact ⟨g, hg⟩

theorem card_orbits_two {G X : Type*} [Group G] [MulAction G X] (a b : X)
    (hab : a ∉ MulAction.orbit G b)
    (h : ∀ x : X, x ∈ MulAction.orbit G a ∨ x ∈ MulAction.orbit G b) :
    Nat.card (MulAction.orbitRel.Quotient G X) = 2 := by
  rw [Nat.card_eq_two_iff]
  refine ⟨Quotient.mk'' a, Quotient.mk'' b, fun e => hab (Quotient.exact' e), ?_⟩
  rw [Set.eq_univ_iff_forall]
  intro q
  induction q using Quotient.inductionOn with
  | h x =>
    rcases h x with hx | hx
    · exact Or.inl (Quotient.sound' hx)
    · exact Or.inr (Quotient.sound' hx)

theorem orbits_vectors (hV : Module.finrank K V = 2) :
    Nat.card (MulAction.orbitRel.Quotient GLV V) = 2 := by
  have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ hV
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have h0 : ∀ g : GLV, g • (0 : V) = 0 := fun g => smul_zero g
  refine card_orbits_two 0 v (fun ⟨g, hg⟩ => hv ?_) fun x => ?_
  · exact (smul_eq_zero_iff_eq g).1 hg
  · by_cases hx : x = 0
    · exact Or.inl (hx ▸ MulAction.mem_orbit_self _)
    · exact Or.inr (vectors_transitive hV hv hx)

theorem orbits_lines (hV : Module.finrank K V = 2) :
    Nat.card (MulAction.orbitRel.Quotient GLV (ℙ K V)) = 1 := by
  obtain ⟨P, -, -⟩ := exists_two_lines hV
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun p q => ?_⟩, ⟨Quotient.mk'' P⟩⟩
  induction p using Quotient.inductionOn with
  | h a =>
    induction q using Quotient.inductionOn with
    | h b => exact Quotient.sound' (lines_transitive hV b a)

theorem orbits_pairs (hV : Module.finrank K V = 2) :
    Nat.card (MulAction.orbitRel.Quotient GLV (ℙ K V × ℙ K V)) = 2 := by
  obtain ⟨P, Q, hPQ⟩ := exists_two_lines hV
  refine card_orbits_two (P, P) (P, Q) (fun ⟨g, hg⟩ => hPQ ?_) fun x => ?_
  · have h1 : g • P = P := congrArg Prod.fst hg
    have h2 : g • Q = P := congrArg Prod.snd hg
    exact MulAction.injective g (h1.trans h2.symm)
  · obtain ⟨A, B⟩ := x
    by_cases h : A = B
    · subst h
      obtain ⟨g, hg⟩ := lines_transitive hV P A
      exact Or.inl ⟨g, Prod.ext hg hg⟩
    · obtain ⟨g, h1, h2⟩ := exists_gl_lines hV hPQ h
      exact Or.inr ⟨g, Prod.ext h1 h2⟩

theorem burnside {G X : Type*} [Group G] [Fintype G] [MulAction G X] [Finite X] {n : ℕ}
    (h : Nat.card (MulAction.orbitRel.Quotient G X) = n) :
    ∑ g : G, Nat.card (MulAction.fixedBy X g) = n * Nat.card G := by
  classical
  have := Fintype.ofFinite X
  have : Fintype (Quotient (MulAction.orbitRel G X)) := Fintype.ofFinite _
  have b := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G X
  have e : Fintype.card (Quotient (MulAction.orbitRel G X)) = n := by
    rw [← Nat.card_eq_fintype_card]; exact h
  rw [e] at b
  rw [Nat.card_eq_fintype_card, ← b]
  exact Finset.sum_congr rfl fun g _ => Nat.card_eq_fintype_card

/-- A scalar element of the general linear group. -/
def IsScalar (g : GLV) : Prop := ∃ c : K, ∀ v : V, g • v = c • v

theorem card_scalar (hV : Module.finrank K V = 2) :
    Nat.card {g : GLV // IsScalar g} = Nat.card K - 1 := by
  have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ hV
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let f : Kˣ → {g : GLV // IsScalar g} := fun c =>
    ⟨LinearMap.GeneralLinearGroup.ofLinearEquiv (LinearEquiv.smulOfUnit c), (c : K),
      fun _ => rfl⟩
  have hf : Function.Bijective f := by
    constructor
    · intro c d h
      have : (c : K) • v = (d : K) • v :=
        congrArg (fun g : {g : GLV // IsScalar g} => g.1 • v) h
      exact Units.ext (smul_left_injective K hv this)
    · rintro ⟨g, c, hc⟩
      have hc0 : c ≠ 0 := by
        rintro rfl
        have := hc v
        rw [zero_smul, smul_eq_zero_iff_eq] at this
        exact hv this
      refine ⟨Units.mk0 c hc0, Subtype.ext (Units.ext (LinearMap.ext fun x => ?_))⟩
      exact (hc x).symm
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_units]

theorem scalar_fixes {g : GLV} (hg : IsScalar g) (L : ℙ K V) : g • L = L := by
  obtain ⟨c, hc⟩ := hg
  have h0 : g • L.rep ≠ 0 := (smul_ne_zero_iff_ne g).2 L.rep_ne_zero
  rw [smul_line_eq h0 rfl]
  conv_rhs => rw [← L.mk_rep]
  exact (Projectivization.mk_eq_mk_iff' K _ _ h0 L.rep_ne_zero).2 ⟨c, (hc _).symm⟩

theorem eigen_of_fixed {g : GLV} {L : ℙ K V} (h : g • L = L) :
    ∃ c : K, g • L.rep = c • L.rep := by
  have h0 : g • L.rep ≠ 0 := (smul_ne_zero_iff_ne g).2 L.rep_ne_zero
  rw [smul_line_eq h0 rfl] at h
  conv_rhs at h => rw [← L.mk_rep]
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' K _ _ h0 L.rep_ne_zero).1 h
  exact ⟨c, hc.symm⟩

theorem scalar_of_three (hV : Module.finrank K V = 2) {g : GLV} {A B C : ℙ K V}
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C)
    (hA : g • A = A) (hB : g • B = B) (hC : g • C = C) : IsScalar g := by
  have : Module.Finite K V := Module.finite_of_finrank_eq_succ hV
  have hc : Fintype.card (Fin 2) = Module.finrank K V := by rw [hV, Fintype.card_fin]
  have hi := indep_of_lines hAB
  let b := basisOfLinearIndependentOfCardEqFinrank hi hc
  have hb0 : b 0 = A.rep := by
    simp only [b, coe_basisOfLinearIndependentOfCardEqFinrank]; rfl
  have hb1 : b 1 = B.rep := by
    simp only [b, coe_basisOfLinearIndependentOfCardEqFinrank]; rfl
  obtain ⟨l, hl⟩ := eigen_of_fixed hA
  obtain ⟨m, hm⟩ := eigen_of_fixed hB
  obtain ⟨n, hn⟩ := eigen_of_fixed hC
  have hw : C.rep = b.repr C.rep 0 • A.rep + b.repr C.rep 1 • B.rep := by
    conv_lhs => rw [← b.sum_repr C.rep]
    rw [Fin.sum_univ_two, hb0, hb1]
  set x := b.repr C.rep 0 with hx
  set y := b.repr C.rep 1 with hy
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, zero_smul, zero_add] at hw
    apply hBC
    rw [← B.mk_rep, ← C.mk_rep]
    exact ((Projectivization.mk_eq_mk_iff' K _ _ C.rep_ne_zero B.rep_ne_zero).2 ⟨y, hw.symm⟩).symm
  have hy0 : y ≠ 0 := by
    intro h
    rw [h, zero_smul, add_zero] at hw
    apply hAC
    rw [← A.mk_rep, ← C.mk_rep]
    exact ((Projectivization.mk_eq_mk_iff' K _ _ C.rep_ne_zero A.rep_ne_zero).2 ⟨x, hw.symm⟩).symm
  have key : (x * l - n * x) • A.rep + (y * m - n * y) • B.rep = 0 := by
    have e1 : g • C.rep = (x * l) • A.rep + (y * m) • B.rep := by
      conv_lhs => rw [hw]
      rw [smul_add, smul_comm g x, smul_comm g y, hl, hm, smul_smul, smul_smul]
    have e2 : g • C.rep = (n * x) • A.rep + (n * y) • B.rep := by
      rw [hn]
      conv_lhs => rw [hw]
      rw [smul_add, smul_smul, smul_smul]
    rw [sub_smul, sub_smul, sub_add_sub_comm, ← e1, ← e2, sub_self]
  obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 hi _ _ key
  have hln : l = n := by
    have : x * (l - n) = 0 := by rw [← h1]; ring
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hx0)
  have hmn : m = n := by
    have : y * (m - n) = 0 := by rw [← h2]; ring
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hy0)
  refine ⟨n, fun v => ?_⟩
  have : (g : V →ₗ[K] V) = n • (LinearMap.id : V →ₗ[K] V) := by
    refine b.ext fun i => ?_
    fin_cases i
    · change g • b 0 = n • b 0
      rw [hb0, hl, hln]
    · change g • b 1 = n • b 1
      rw [hb1, hm, hmn]
  exact LinearMap.congr_fun this v

/-- The number of lines that `g` carries to themselves. -/
noncomputable def ell (g : GLV) : ℕ := Nat.card (MulAction.fixedBy (ℙ K V) g)

theorem ell_scalar (hV : Module.finrank K V = 2) {g : GLV} (hg : IsScalar g) :
    ell g = Nat.card K + 1 := by
  have : MulAction.fixedBy (ℙ K V) g = Set.univ :=
    Set.eq_univ_of_forall fun L => scalar_fixes hg L
  rw [ell, this, Nat.card_univ, card_lines hV]

theorem ell_le (hV : Module.finrank K V = 2) {g : GLV} (hg : ¬ IsScalar g) : ell g ≤ 2 := by
  have : Module.Finite K V := Module.finite_of_finrank_eq_succ hV
  have : Finite V := Module.finite_of_finite K
  by_contra h
  rw [not_le, ell, Nat.card_coe_set_eq, Set.two_lt_ncard (Set.toFinite _)] at h
  obtain ⟨A, hA, B, hB, C, hC, hAB, hAC, hBC⟩ := h
  exact hg (scalar_of_three hV hAB hAC hBC hA hB hC)

theorem sums (hV : Module.finrank K V = 2) [Fintype GLV] :
    ∑ g : GLV, Nat.card (MulAction.fixedBy V g) = 2 * Nat.card GLV ∧
    ∑ g : GLV, ell g = Nat.card GLV ∧
    ∑ g : GLV, ell g ^ 2 = 2 * Nat.card GLV := by
  have : Module.Finite K V := Module.finite_of_finrank_eq_succ hV
  have : Finite V := Module.finite_of_finite K
  refine ⟨burnside (orbits_vectors hV), ?_, ?_⟩
  · have := burnside (orbits_lines hV)
    rwa [one_mul] at this
  · rw [← burnside (orbits_pairs hV)]
    refine Finset.sum_congr rfl fun g _ => ?_
    have e : MulAction.fixedBy (ℙ K V × ℙ K V) g
        = MulAction.fixedBy (ℙ K V) g ×ˢ MulAction.fixedBy (ℙ K V) g := by
      ext x
      exact Prod.ext_iff
    rw [e, Nat.card_congr (Equiv.Set.prod _ _), Nat.card_prod, ← pow_two]
    rfl

theorem counts (hV : Module.finrank K V = 2) {q : ℕ} (hq : Nat.card K = q)
    (hG : (Nat.card GLV : ℤ) = ((q : ℤ) ^ 2 - 1) * ((q : ℤ) ^ 2 - q)) :
    (Nat.card {g : GLV // ell g = 0} : ℤ) * 2 = (q : ℤ) ^ 2 * ((q : ℤ) - 1) ^ 2 ∧
    (Nat.card {g : GLV // ¬ IsScalar g ∧ ell g = 1} : ℤ) = ((q : ℤ) ^ 2 - 1) * ((q : ℤ) - 1) ∧
    (Nat.card {g : GLV // ¬ IsScalar g ∧ ell g = 2} : ℤ) * 2
      = (q : ℤ) * ((q : ℤ) ^ 2 - 1) * ((q : ℤ) - 2) := by
  classical
  have : Module.Finite K V := Module.finite_of_finrank_eq_succ hV
  have : Finite V := Module.finite_of_finite K
  have : Finite (V →ₗ[K] V) := Finite.of_injective (fun f => (f : V → V)) DFunLike.coe_injective
  have : Fintype GLV := Fintype.ofFinite _
  have hq2 : 1 < q := hq ▸ Finite.one_lt_card
  obtain ⟨-, s1, s2⟩ := sums hV
  set T := Finset.univ.filter fun g : GLV => ¬ IsScalar g with hT
  set S := Finset.univ.filter fun g : GLV => IsScalar g with hS
  have hScard : S.card = q - 1 := by
    rw [hS, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card, card_scalar hV, hq]
  have hsplit : ∀ f : GLV → ℕ, ∑ g, f g = ∑ g ∈ S, f g + ∑ g ∈ T, f g := fun f =>
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun g : GLV => IsScalar g) f).symm
  have hSsum : ∀ n : ℕ, ∑ g ∈ S, ell g ^ n = (q - 1) * (q + 1) ^ n := by
    intro n
    rw [← hScard, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun g hg => ?_
    rw [ell_scalar hV (Finset.mem_filter.1 hg).2, hq]
  let N : ℕ → ℕ := fun i => (T.filter fun g => ell g = i).card
  have hT3 : ∀ f : ℕ → ℕ, ∑ g ∈ T, f (ell g) = N 0 * f 0 + N 1 * f 1 + N 2 * f 2 := by
    intro f
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range 3) (g := fun g => ell g)
      (fun g hg => Finset.mem_range.2 (Nat.lt_succ_of_le (ell_le hV (Finset.mem_filter.1 hg).2)))]
    have : ∀ i, ∑ g ∈ T with ell g = i, f (ell g) = N i * f i := by
      intro i
      rw [Finset.sum_congr rfl (g := fun _ => f i)
        (fun g hg => by rw [(Finset.mem_filter.1 hg).2]), Finset.sum_const, smul_eq_mul]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (this 0) (this 1)) (this 2)
  have e0 : S.card + T.card = Nat.card GLV := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    exact Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun g : GLV => IsScalar g)
  have t0 : T.card = N 0 + N 1 + N 2 := by
    rw [Finset.card_eq_sum_ones, hT3 (fun _ => 1)]
    simp
  have t1 : (q - 1) * (q + 1) + (N 1 + 2 * N 2) = Nat.card GLV := by
    rw [← s1, hsplit]
    have a := hSsum 1
    simp only [pow_one] at a
    rw [a, hT3 (fun n => n)]
    ring
  have t2 : (q - 1) * (q + 1) ^ 2 + (N 1 + 4 * N 2) = 2 * Nat.card GLV := by
    rw [← s2, hsplit, hSsum 2, hT3 (fun n => n ^ 2)]
    ring
  have hfil : ∀ i, Nat.card {g : GLV // ¬ IsScalar g ∧ ell g = i} = N i := by
    intro i
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp only [N, hT, Finset.filter_filter]
  have h0 : Nat.card {g : GLV // ell g = 0} = N 0 := by
    rw [← hfil 0]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun g => ⟨fun h => ⟨fun hs => ?_, h⟩, fun h => h.2⟩)
    rw [ell_scalar hV hs] at h
    omega
  have hq1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
  have z0 := congrArg (Nat.cast : ℕ → ℤ) e0
  have z00 := congrArg (Nat.cast : ℕ → ℤ) t0
  have z1 := congrArg (Nat.cast : ℕ → ℤ) t1
  have z2 := congrArg (Nat.cast : ℕ → ℤ) t2
  rw [hScard] at z0
  push_cast [hq1] at z0 z00 z1 z2
  rw [h0, hfil 1, hfil 2]
  have a2 : (N 2 : ℤ) * 2 = (q : ℤ) * ((q : ℤ) ^ 2 - 1) * ((q : ℤ) - 2) := by
    linear_combination z2 - z1 + hG
  have a1 : (N 1 : ℤ) = ((q : ℤ) ^ 2 - 1) * ((q : ℤ) - 1) := by
    linear_combination z1 - a2 + hG
  refine ⟨?_, a1, a2⟩
  linear_combination (-2 : ℤ) * z00 + 2 * z0 - 2 * a1 - a2 + 2 * hG

end Lines

/-- `GL₂(F_p)` as a group of linear maps of column vectors. -/
noncomputable abbrev act {p : ℕ} (g : GL (Fin 2) (ZMod p)) :
    LinearMap.GeneralLinearGroup (ZMod p) (Fin 2 → ZMod p) :=
  Matrix.GeneralLinearGroup.toLin g

theorem act_smul {p : ℕ} (g : GL (Fin 2) (ZMod p)) (v : Fin 2 → ZMod p) :
    act g • v = (g : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v := rfl

theorem two_order_three :
    (Finset.univ.filter fun g : GL (Fin 2) (ZMod 2) => g ^ 3 = 1 ∧ g ≠ 1).card = 2 := by
  decide

theorem two_nofix : ∀ g : GL (Fin 2) (ZMod 2), g ^ 3 = 1 → g ≠ 1 → ∀ v : Fin 2 → ZMod 2, v ≠ 0 →
    (g : Matrix (Fin 2) (Fin 2) (ZMod 2)).mulVec v ≠ v := by decide

theorem two_one : ∀ c : ZMod 2, c ≠ 0 → c = 1 := by decide

/-- `x.grp.actions.orbit-counting.13.solution`. -/
theorem linesOfGL2 :
    (∀ (p : ℕ) [Fact p.Prime],
      let G := LinearMap.GeneralLinearGroup (ZMod p) (Fin 2 → ZMod p)
      let V := Fin 2 → ZMod p
      let P := ℙ (ZMod p) (Fin 2 → ZMod p)
      -- the matrices are these linear maps, acting on column vectors
      (Function.Bijective (act (p := p)) ∧
        ∀ (g : GL (Fin 2) (ZMod p)) (v : V),
          act g • v = (g : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v) ∧
      -- background
      ((Nat.card (GL (Fin 2) (ZMod p)) : ℤ) = ((p : ℤ) ^ 2 - 1) * ((p : ℤ) ^ 2 - p) ∧
        (∀ v w : V, v ≠ 0 → w ≠ 0 → ∃ g : G, g • v = w) ∧ Nat.card P = p + 1) ∧
      -- (a)
      (Nat.card (MulAction.orbitRel.Quotient G V) = 2 ∧
        Nat.card (MulAction.orbitRel.Quotient G P) = 1 ∧
        Nat.card (MulAction.orbitRel.Quotient G (P × P)) = 2) ∧
      -- (b)
      (∀ [Fintype (GL (Fin 2) (ZMod p))],
        ∑ g : GL (Fin 2) (ZMod p), Nat.card (MulAction.fixedBy V (act g))
          = 2 * Nat.card (GL (Fin 2) (ZMod p)) ∧
        ∑ g : GL (Fin 2) (ZMod p), Nat.card (MulAction.fixedBy P (act g))
          = Nat.card (GL (Fin 2) (ZMod p)) ∧
        ∑ g : GL (Fin 2) (ZMod p), Nat.card (MulAction.fixedBy P (act g)) ^ 2
          = 2 * Nat.card (GL (Fin 2) (ZMod p))) ∧
      -- (c)
      ((∀ g : G, ¬ IsScalar g → Nat.card (MulAction.fixedBy P g) ≤ 2) ∧
        Nat.card {g : G // IsScalar g} = p - 1 ∧
        (∀ g : G, IsScalar g → Nat.card (MulAction.fixedBy P g) = p + 1) ∧
        (Nat.card {g : GL (Fin 2) (ZMod p) // Nat.card (MulAction.fixedBy P (act g)) = 0} : ℤ) * 2
          = (p : ℤ) ^ 2 * ((p : ℤ) - 1) ^ 2 ∧
        (Nat.card {g : G // ¬ IsScalar g ∧ Nat.card (MulAction.fixedBy P g) = 1} : ℤ)
          = ((p : ℤ) ^ 2 - 1) * ((p : ℤ) - 1) ∧
        (Nat.card {g : G // ¬ IsScalar g ∧ Nat.card (MulAction.fixedBy P g) = 2} : ℤ) * 2
          = (p : ℤ) * ((p : ℤ) ^ 2 - 1) * ((p : ℤ) - 2))) ∧
    -- p = 2
    (Function.Bijective (MulAction.toPermHom
        (LinearMap.GeneralLinearGroup (ZMod 2) (Fin 2 → ZMod 2)) (ℙ (ZMod 2) (Fin 2 → ZMod 2))) ∧
      Nat.card {g : GL (Fin 2) (ZMod 2) // orderOf g = 3} = 2 ∧
      ∀ g : GL (Fin 2) (ZMod 2), orderOf g = 3 →
        Nat.card (MulAction.fixedBy (ℙ (ZMod 2) (Fin 2 → ZMod 2)) (act g)) = 0) ∧
    -- p = 3
    (Nat.card (GL (Fin 2) (ZMod 3)) = 48 ∧
      Nat.card {g : GL (Fin 2) (ZMod 3) //
        Nat.card (MulAction.fixedBy (ℙ (ZMod 3) (Fin 2 → ZMod 3)) (act g)) = 0} = 18) := by
  have main : ∀ (p : ℕ) [Fact p.Prime],
      Module.finrank (ZMod p) (Fin 2 → ZMod p) = 2 ∧ Nat.card (ZMod p) = p ∧
      (Nat.card (GL (Fin 2) (ZMod p)) : ℤ) = ((p : ℤ) ^ 2 - 1) * ((p : ℤ) ^ 2 - p) ∧
      Nat.card (LinearMap.GeneralLinearGroup (ZMod p) (Fin 2 → ZMod p))
        = Nat.card (GL (Fin 2) (ZMod p)) := by
    intro p _
    have hp : p.Prime := Fact.out
    refine ⟨by simp, Nat.card_zmod p, ?_,
      (Nat.card_congr Matrix.GeneralLinearGroup.toLin.toEquiv).symm⟩
    have h1 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ hp.pos
    have h2 : p ≤ p ^ 2 := Nat.le_self_pow two_ne_zero p
    rw [Matrix.card_GL_field, Fin.prod_univ_two, ZMod.card]
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one]
    push_cast [h1, h2]
    ring
  have n0 : ∀ (p : ℕ) [Fact p.Prime],
      (Nat.card {g : GL (Fin 2) (ZMod p) //
        Nat.card (MulAction.fixedBy (ℙ (ZMod p) (Fin 2 → ZMod p)) (act g)) = 0} : ℤ) * 2
        = (p : ℤ) ^ 2 * ((p : ℤ) - 1) ^ 2 := by
    intro p _
    obtain ⟨hV, hK, hG, hGG⟩ := main p
    have h := (counts hV hK (by rw [hGG]; exact hG)).1
    have e : Nat.card {g : GL (Fin 2) (ZMod p) //
          Nat.card (MulAction.fixedBy (ℙ (ZMod p) (Fin 2 → ZMod p)) (act g)) = 0}
        = Nat.card {g : LinearMap.GeneralLinearGroup (ZMod p) (Fin 2 → ZMod p) // ell g = 0} :=
      Nat.card_congr (Matrix.GeneralLinearGroup.toLin.toEquiv.subtypeEquiv fun _ => Iff.rfl)
    rw [e]
    exact h
  refine ⟨?_, ?_, ?_⟩
  · intro p _ G V P
    obtain ⟨hV, hK, hG, hGG⟩ := main p
    have c := counts hV hK (by rw [hGG]; exact hG)
    refine ⟨⟨Matrix.GeneralLinearGroup.toLin.bijective, act_smul⟩,
      ⟨hG, fun v w hv hw => vectors_transitive hV hv hw, by rw [card_lines hV, hK]⟩,
      ⟨orbits_vectors hV, orbits_lines hV, orbits_pairs hV⟩, ?_,
      fun g hg => ell_le hV hg, by rw [card_scalar hV, hK],
      fun g hg => (ell_scalar hV hg).trans (by rw [hK]), n0 p, c.2.1, c.2.2⟩
    intro _
    have : Fintype (LinearMap.GeneralLinearGroup (ZMod p) (Fin 2 → ZMod p)) :=
      Fintype.ofEquiv _ Matrix.GeneralLinearGroup.toLin.toEquiv
    have s := sums (K := ZMod p) (V := Fin 2 → ZMod p) hV
    rw [hGG] at s
    have tr : ∀ f : LinearMap.GeneralLinearGroup (ZMod p) (Fin 2 → ZMod p) → ℕ,
        ∑ g : GL (Fin 2) (ZMod p), f (act g) = ∑ h, f h := fun f =>
      Equiv.sum_comp Matrix.GeneralLinearGroup.toLin.toEquiv f
    exact ⟨(tr fun h => Nat.card (MulAction.fixedBy V h)).trans s.1,
      (tr fun h => ell h).trans s.2.1, (tr fun h => ell h ^ 2).trans s.2.2⟩
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨hV, hK, hG, hGG⟩ := main 2
    have hord : ∀ g : GL (Fin 2) (ZMod 2), orderOf g = 3 ↔ g ^ 3 = 1 ∧ g ≠ 1 := by
      intro g
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      exact orderOf_eq_prime_iff
    have fixv : ∀ (h : LinearMap.GeneralLinearGroup (ZMod 2) (Fin 2 → ZMod 2))
        (L : ℙ (ZMod 2) (Fin 2 → ZMod 2)), h • L = L → h • L.rep = L.rep := by
      intro h L e
      obtain ⟨c, hc⟩ := eigen_of_fixed e
      have c0 : c ≠ 0 := by
        rintro rfl
        rw [zero_smul, smul_eq_zero_iff_eq] at hc
        exact L.rep_ne_zero hc
      rw [hc, two_one c c0, one_smul]
    refine ⟨?_, ?_, ?_⟩
    · have : Finite (ℙ (ZMod 2) (Fin 2 → ZMod 2)) := Finite.of_surjective
        (fun v : {v : Fin 2 → ZMod 2 // v ≠ 0} => Projectivization.mk (ZMod 2) v.1 v.2)
        fun L => ⟨⟨L.rep, L.rep_ne_zero⟩, L.mk_rep⟩
      have hinj : Function.Injective (MulAction.toPermHom
          (LinearMap.GeneralLinearGroup (ZMod 2) (Fin 2 → ZMod 2))
          (ℙ (ZMod 2) (Fin 2 → ZMod 2))) := by
        rw [injective_iff_map_eq_one]
        intro h hh
        have all : ∀ v : Fin 2 → ZMod 2, h • v = v := by
          intro v
          by_cases hv : v = 0
          · rw [hv, smul_zero]
          · have e : h • Projectivization.mk (ZMod 2) v hv = Projectivization.mk (ZMod 2) v hv :=
              Equiv.congr_fun hh (Projectivization.mk (ZMod 2) v hv)
            have := fixv h _ e
            obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep (ZMod 2) v hv
            have a1 : (a : ZMod 2) = 1 := two_one _ a.ne_zero
            rw [Units.smul_def, a1, one_smul] at ha
            rwa [← ha] at this
        exact Units.ext (LinearMap.ext all)
      have : Fintype (ℙ (ZMod 2) (Fin 2 → ZMod 2)) := Fintype.ofFinite _
      have : Finite (Equiv.Perm (ℙ (ZMod 2) (Fin 2 → ZMod 2))) := inferInstance
      have hc : Nat.card (LinearMap.GeneralLinearGroup (ZMod 2) (Fin 2 → ZMod 2))
          = Nat.card (Equiv.Perm (ℙ (ZMod 2) (Fin 2 → ZMod 2))) := by
        rw [hGG, Nat.card_perm, card_lines hV, hK]
        have : (Nat.card (GL (Fin 2) (ZMod 2)) : ℤ) = 6 := by rw [hG]; norm_num
        exact_mod_cast this
      exact hinj.bijective_of_nat_card_le hc.ge
    · rw [Nat.card_congr (Equiv.subtypeEquivRight hord), Nat.card_eq_fintype_card,
        Fintype.card_subtype]
      exact two_order_three
    · intro g hg
      obtain ⟨h3, h1⟩ := (hord g).1 hg
      have : IsEmpty (MulAction.fixedBy (ℙ (ZMod 2) (Fin 2 → ZMod 2)) (act g)) :=
        ⟨fun L => two_nofix g h3 h1 L.1.rep L.1.rep_ne_zero (fixv (act g) L.1 L.2)⟩
      exact Nat.card_of_isEmpty
  · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    obtain ⟨-, -, hG, -⟩ := main 3
    refine ⟨?_, ?_⟩
    · have : (Nat.card (GL (Fin 2) (ZMod 3)) : ℤ) = 48 := by rw [hG]; norm_num
      exact_mod_cast this
    · have h := n0 3
      have e : ((3 : ℕ) : ℤ) ^ 2 * (((3 : ℕ) : ℤ) - 1) ^ 2 = 36 := by norm_num
      rw [e] at h
      omega

end Arche.Lessons.Sol.L3.B13

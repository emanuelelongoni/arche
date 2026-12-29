import Mathlib

/-!
Worked solutions of the lattice exercises in the cluster `order`
(x.grp.order.lattice.01 to 08).
-/

namespace Arche.Lessons.Sol.L2.B18

open Subgroup DihedralGroup

/-! ### Helpers -/

section Helpers

variable {G : Type*} [Group G]

def ofF (F : Finset G) (h1 : (1 : G) ∈ F) (hm : ∀ a ∈ F, ∀ b ∈ F, a * b ∈ F)
    (hi : ∀ a ∈ F, a⁻¹ ∈ F) : Subgroup G where
  carrier := F
  one_mem' := h1
  mul_mem' ha hb := hm _ ha _ hb
  inv_mem' ha := hi _ ha

lemma zpowers_sup_top (a b : G)
    (h : ∀ g : G, g = 1 ∨ g = a ∨ g = b ∨ g = a * b ∨ g = b * a ∨ g = a * b * a) :
    zpowers a ⊔ zpowers b = ⊤ := by
  rw [eq_top_iff]
  intro g _
  have ha : a ∈ zpowers a ⊔ zpowers b := Subgroup.mem_sup_left (mem_zpowers a)
  have hb : b ∈ zpowers a ⊔ zpowers b := Subgroup.mem_sup_right (mem_zpowers b)
  rcases h g with rfl | rfl | rfl | rfl | rfl | rfl
  · exact one_mem _
  · exact ha
  · exact hb
  · exact mul_mem ha hb
  · exact mul_mem hb ha
  · exact mul_mem (mul_mem ha hb) ha

lemma mem_zpowers_two {a : G} (ha : a * a = 1) (g : G) : g ∈ zpowers a ↔ g = 1 ∨ g = a := by
  constructor
  · rintro ⟨k, rfl⟩
    have h2 : a ^ (2 : ℤ) = 1 := by rw [zpow_two, ha]
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · left
      change a ^ (m + m) = 1
      rw [← two_mul, zpow_mul, h2, one_zpow]
    · right
      change a ^ (2 * m + 1) = a
      rw [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one]
  · rintro (rfl | rfl)
    · exact one_mem _
    · exact mem_zpowers _

lemma zpowers_inf_bot {a b : G} (ha : a * a = 1) (hb : b * b = 1) (hab : a ≠ b) :
    zpowers a ⊓ zpowers b = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  rw [mem_inf, mem_zpowers_two ha, mem_zpowers_two hb] at hg
  rw [mem_bot]
  rcases hg with ⟨h | h, h' | h'⟩
  · exact h
  · exact h
  · exact h'
  · exact absurd (h.symm.trans h') hab

end Helpers

/-! ### The group of the square -/

abbrev D4 := DihedralGroup 4

lemma top_of_gens (H : Subgroup D4) (hr : r 1 ∈ H) (hs : sr 0 ∈ H) : H = ⊤ := by
  rw [eq_top_iff]
  intro g _
  have key : ∀ g : D4, ∃ i : Fin 4, g = (r 1) ^ (i : ℕ) ∨ g = (r 1) ^ (i : ℕ) * sr 0 := by decide
  obtain ⟨i, rfl | rfl⟩ := key g
  · exact pow_mem hr _
  · exact mul_mem (pow_mem hr _) hs

def K1 : Subgroup D4 :=
  ofF {1, r 2, sr 0, sr 2} (by decide) (by decide) (by decide)

def K2 : Subgroup D4 :=
  ofF {1, r 2, sr 3, sr 1} (by decide) (by decide) (by decide)

lemma mem_K1 (g : D4) : g ∈ K1 ↔ g ∈ ({1, r 2, sr 0, sr 2} : Finset D4) := Iff.rfl
lemma mem_K2 (g : D4) : g ∈ K2 ↔ g ∈ ({1, r 2, sr 3, sr 1} : Finset D4) := Iff.rfl

lemma K1_eq : Subgroup.closure {sr 0, r 2} = K1 := by
  apply le_antisymm
  · rw [Subgroup.closure_le]
    rintro x (rfl | rfl)
    · change _ ∈ K1; rw [mem_K1]; decide
    · change _ ∈ K1; rw [mem_K1]; decide
  · intro x hx
    have a : sr 0 ∈ Subgroup.closure ({sr 0, r 2} : Set D4) := subset_closure (Set.mem_insert _ _)
    have b : r 2 ∈ Subgroup.closure ({sr 0, r 2} : Set D4) :=
      subset_closure (Set.mem_insert_of_mem _ rfl)
    rw [mem_K1] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact one_mem _
    · exact b
    · exact a
    · have e : (sr 2 : D4) = sr 0 * r 2 := by decide
      rw [e]; exact mul_mem a b

lemma K2_eq : Subgroup.closure {sr 3, r 2} = K2 := by
  apply le_antisymm
  · rw [Subgroup.closure_le]
    rintro x (rfl | rfl)
    · change _ ∈ K2; rw [mem_K2]; decide
    · change _ ∈ K2; rw [mem_K2]; decide
  · intro x hx
    have a : sr 3 ∈ Subgroup.closure ({sr 3, r 2} : Set D4) := subset_closure (Set.mem_insert _ _)
    have b : r 2 ∈ Subgroup.closure ({sr 3, r 2} : Set D4) :=
      subset_closure (Set.mem_insert_of_mem _ rfl)
    rw [mem_K2] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact one_mem _
    · exact b
    · exact a
    · have e : (sr 1 : D4) = sr 3 * r 2 := by decide
      rw [e]; exact mul_mem a b

lemma sr_sq (i : ZMod 4) : (sr i : D4) * sr i = 1 := by
  rw [sr_mul_sr, sub_self]; rfl

lemma r2_sq : (r 2 : D4) * r 2 = 1 := by decide

lemma join_s_rs : zpowers (sr 0 : D4) ⊔ zpowers (sr 3) = ⊤ := by
  have a : (sr 0 : D4) ∈ zpowers (sr 0 : D4) ⊔ zpowers (sr 3) := Subgroup.mem_sup_left (mem_zpowers _)
  have b : (sr 3 : D4) ∈ zpowers (sr 0 : D4) ⊔ zpowers (sr 3) := Subgroup.mem_sup_right (mem_zpowers _)
  refine top_of_gens _ ?_ a
  have e : (r 1 : D4) = sr 3 * sr 0 := by decide
  rw [e]; exact mul_mem b a

/-- The ten subgroups of `D4`. -/
lemma card_subgroups_D4 : Nat.card (Subgroup D4) = 10 := by
  classical
  let P : Finset D4 → Prop := fun F => (1 : D4) ∈ F ∧ ∀ a ∈ F, ∀ b ∈ F, a * b ∈ F
  have hinv : ∀ F : Finset D4, P F → ∀ a ∈ F, a⁻¹ ∈ F := by
    intro F hF a ha
    have pw : ∀ n : ℕ, a ^ n ∈ F := by
      intro n
      induction n with
      | zero => simpa using hF.1
      | succ n ih => rw [pow_succ]; exact hF.2 _ ih _ ha
    have e : ∀ a : D4, a⁻¹ = a ^ 3 := by decide
    rw [e]; exact pw 3
  let E : Subgroup D4 ≃ {F : Finset D4 // P F} :=
    { toFun := fun H => ⟨Finset.univ.filter (· ∈ H), by
        refine ⟨by simp [one_mem], fun a ha b hb => ?_⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb ⊢
        exact mul_mem ha hb⟩
      invFun := fun F => ofF F.1 F.2.1 F.2.2 (hinv F.1 F.2)
      left_inv := fun H => by
        ext g
        change g ∈ Finset.univ.filter (· ∈ H) ↔ g ∈ H
        simp
      right_inv := fun F => by
        apply Subtype.ext
        ext g
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rfl }
  rw [Nat.card_congr E, Nat.card_eq_fintype_card]
  change Fintype.card {F : Finset D4 // (1 : D4) ∈ F ∧ ∀ a ∈ F, ∀ b ∈ F, a * b ∈ F} = 10
  decide +kernel

def tenList : List (Subgroup D4) :=
  [⊥, zpowers (r 2), zpowers (sr 0), zpowers (sr 3), zpowers (sr 2), zpowers (sr 1),
   zpowers (r 1), K1, K2, ⊤]

def tenFin : List (Finset D4) :=
  [{1}, {1, r 2}, {1, sr 0}, {1, sr 3}, {1, sr 2}, {1, sr 1},
   {1, r 1, r 2, r 3}, {1, r 2, sr 0, sr 2}, {1, r 2, sr 3, sr 1}, Finset.univ]

lemma mem_two {a : D4} (ha : a * a = 1) (g : D4) : g ∈ zpowers a ↔ g ∈ ({1, a} : Finset D4) := by
  rw [mem_zpowers_two ha]; simp

lemma mem_rot (g : D4) : g ∈ zpowers (r 1 : D4) ↔ g ∈ ({1, r 1, r 2, r 3} : Finset D4) := by
  constructor
  · intro h
    have : zpowers (r 1 : D4) ≤ ofF {1, r 1, r 2, r 3} (by decide) (by decide) (by decide) := by
      rw [zpowers_le]
      change (r 1 : D4) ∈ ({1, r 1, r 2, r 3} : Finset D4)
      decide
    exact this h
  · intro h
    have a := mem_zpowers (r 1 : D4)
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact one_mem _
    · exact a
    · have e : (r 2 : D4) = r 1 ^ 2 := by decide
      rw [e]; exact pow_mem a 2
    · have e : (r 3 : D4) = r 1 ^ 3 := by decide
      rw [e]; exact pow_mem a 3

lemma tenList_nodup : tenList.Nodup := by
  classical
  let f : Subgroup D4 → Finset D4 := fun H => Finset.univ.filter (· ∈ H)
  have e : ∀ (H : Subgroup D4) (F : Finset D4), (∀ g, g ∈ H ↔ g ∈ F) → f H = F := by
    intro H F h
    ext g
    simp [f, h]
  have m : tenList.map f = tenFin := by
    simp only [tenList, tenFin, List.map_cons, List.map_nil, List.cons.injEq, and_true]
    exact ⟨e _ _ (by simp), e _ _ (mem_two r2_sq), e _ _ (mem_two (sr_sq _)),
      e _ _ (mem_two (sr_sq _)), e _ _ (mem_two (sr_sq _)), e _ _ (mem_two (sr_sq _)),
      e _ _ mem_rot, e _ _ mem_K1, e _ _ mem_K2, e _ _ (by simp)⟩
  have h : tenFin.Nodup := by decide
  rw [← m] at h
  exact h.of_map _

lemma all_subgroups (H : Subgroup D4) : H ∈ tenList := by
  classical
  have : Finite (Subgroup D4) := Finite.of_injective _ SetLike.coe_injective
  have : Fintype (Subgroup D4) := Fintype.ofFinite _
  have hc : tenList.toFinset.card = Fintype.card (Subgroup D4) := by
    rw [List.toFinset_card_of_nodup tenList_nodup, ← Nat.card_eq_fintype_card, card_subgroups_D4]
    rfl
  have := Finset.eq_univ_of_card _ hc
  rw [← List.mem_toFinset, this]
  exact Finset.mem_univ _

/-- x.grp.order.lattice.01.solution -/
theorem lattice01 :
    ((zpowers (sr 0 : D4) ⊓ zpowers (sr 3) = ⊥ ∧ zpowers (sr 0 : D4) ⊔ zpowers (sr 3) = ⊤) ∧
    (zpowers (sr 0 : D4) ⊓ zpowers (sr 2) = ⊥ ∧
      zpowers (sr 0 : D4) ⊔ zpowers (sr 2) = Subgroup.closure {sr 0, r 2}) ∧
    (zpowers (r 1 : D4) ⊓ Subgroup.closure {sr 0, r 2} = zpowers (r 2) ∧
      zpowers (r 1 : D4) ⊔ Subgroup.closure {sr 0, r 2} = ⊤) ∧
    (Subgroup.closure {sr 0, r 2} ⊓ Subgroup.closure {(sr 3 : D4), r 2} = zpowers (r 2) ∧
      Subgroup.closure {sr 0, r 2} ⊔ Subgroup.closure {(sr 3 : D4), r 2} = ⊤) ∧
    (zpowers (sr 0 : D4) ⊓ zpowers (r 2) = ⊥ ∧
      zpowers (sr 0 : D4) ⊔ zpowers (r 2) = Subgroup.closure {sr 0, r 2}) ∧
    (zpowers (sr 0 : D4) ⊓ zpowers (r 1) = ⊥ ∧ zpowers (sr 0 : D4) ⊔ zpowers (r 1) = ⊤)) ∧
    ((zpowers (sr 0 : D4) : Set D4) ∪ (zpowers (sr 2 : D4) : Set D4) = {1, sr 0, sr 2} ∧
      ((zpowers (sr 0 : D4) : Set D4) ∪ (zpowers (sr 2 : D4) : Set D4)) ≠
        ((zpowers (sr 0 : D4) ⊔ zpowers (sr 2) : Subgroup D4) : Set D4)) ∧
    (((Subgroup.closure {(sr 0 : D4), r 2} : Subgroup D4) : Set D4) = {1, r 2, sr 0, sr 2} ∧
      ((Subgroup.closure {(sr 3 : D4), r 2} : Subgroup D4) : Set D4) = {1, r 2, sr 3, sr 1} ∧
      (r 1 * sr 0 : D4) = sr 3 ∧ (r 2 * sr 0 : D4) = sr 2 ∧ (r 3 * sr 0 : D4) = sr 1) ∧
    (Nat.card (Subgroup D4) = 10 ∧
      (∀ H : Subgroup D4, H ∈ [⊥, zpowers (r 2), zpowers (sr 0), zpowers (sr 3), zpowers (sr 2),
        zpowers (sr 1), zpowers (r 1), Subgroup.closure {sr 0, r 2}, Subgroup.closure {sr 3, r 2}, ⊤]) ∧
      (orderOf (r 2 : D4) = 2 ∧ (∀ i : ZMod 4, orderOf (sr i : D4) = 2) ∧
        Nat.card (zpowers (r 1 : D4)) = 4 ∧ Nat.card (Subgroup.closure {(sr 0 : D4), r 2}) = 4 ∧
        Nat.card (Subgroup.closure {(sr 3 : D4), r 2}) = 4)) := by
  have m2 : ∀ a : D4, a * a = 1 → ∀ g, (g ∈ zpowers a ↔ g = 1 ∨ g = a) :=
    fun a ha g => mem_zpowers_two ha g
  have mr := mem_rot
  have s_not_r : zpowers (sr 0 : D4) ⊓ zpowers (r 1) = ⊥ := by
    rw [eq_bot_iff]
    intro g hg
    rw [mem_inf, m2 _ (sr_sq _), mr] at hg
    rw [mem_bot]
    rcases hg with ⟨h | h, h'⟩
    · exact h
    · rw [h] at h'; exact absurd h' (by decide)
  have j2 : zpowers (sr 0 : D4) ⊔ zpowers (sr 2) = K1 := by
    apply le_antisymm
    · apply sup_le <;> rw [zpowers_le, mem_K1] <;> decide
    · rw [← K1_eq, Subgroup.closure_le]
      have a : (sr 0 : D4) ∈ zpowers (sr 0 : D4) ⊔ zpowers (sr 2) := Subgroup.mem_sup_left (mem_zpowers _)
      have b : (sr 2 : D4) ∈ zpowers (sr 0 : D4) ⊔ zpowers (sr 2) := Subgroup.mem_sup_right (mem_zpowers _)
      rintro x (rfl | rfl)
      · exact a
      · have e : (r 2 : D4) = sr 2 * sr 0 := by decide
        rw [e]; exact mul_mem b a
  have j5 : zpowers (sr 0 : D4) ⊔ zpowers (r 2) = K1 := by
    apply le_antisymm
    · apply sup_le <;> rw [zpowers_le, mem_K1] <;> decide
    · rw [← K1_eq, Subgroup.closure_le]
      rintro x (rfl | rfl)
      · exact Subgroup.mem_sup_left (mem_zpowers _)
      · exact Subgroup.mem_sup_right (mem_zpowers _)
  have rr : (r 1 : D4) ∈ zpowers (r 1 : D4) := mem_zpowers _
  have s1 : (sr 0 : D4) ∈ K1 := by rw [mem_K1]; decide
  have s2 : (sr 3 : D4) ∈ K2 := by rw [mem_K2]; decide
  have i3 : zpowers (r 1 : D4) ⊓ K1 = zpowers (r 2) := by
    ext g
    rw [mem_inf, mr, mem_K1, m2 _ r2_sq]
    revert g; decide
  have i4 : K1 ⊓ K2 = zpowers (r 2) := by
    ext g
    rw [mem_inf, mem_K1, mem_K2, m2 _ r2_sq]
    revert g; decide
  have un : (zpowers (sr 0 : D4) : Set D4) ∪ (zpowers (sr 2 : D4) : Set D4) = {1, sr 0, sr 2} := by
    ext g
    simp only [Set.mem_union, SetLike.mem_coe, m2 _ (sr_sq _), Set.mem_insert_iff,
      Set.mem_singleton_iff]
    tauto
  have c1 : orderOf (r 2 : D4) = 2 := orderOf_eq_prime (by decide) (by decide)
  have cK : ∀ (F : Finset D4) (K : Subgroup D4), (∀ g, g ∈ K ↔ g ∈ F) → Nat.card K = F.card := by
    intro F K h
    rw [← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight h)
  rw [K1_eq, K2_eq]
  refine ⟨⟨⟨zpowers_inf_bot (sr_sq _) (sr_sq _) (by decide), join_s_rs⟩,
    ⟨zpowers_inf_bot (sr_sq _) (sr_sq _) (by decide), j2⟩,
    ⟨i3, top_of_gens _ (Subgroup.mem_sup_left rr) (Subgroup.mem_sup_right s1)⟩,
    ⟨i4, ?_⟩,
    ⟨zpowers_inf_bot (sr_sq _) r2_sq (by decide), j5⟩,
    ⟨s_not_r, top_of_gens _ (Subgroup.mem_sup_right rr) (Subgroup.mem_sup_left (mem_zpowers _))⟩⟩,
    ⟨un, ?_⟩, ⟨?_, ?_, by decide, by decide, by decide⟩,
    card_subgroups_D4, all_subgroups, c1, fun i => orderOf_sr i, ?_, ?_, ?_⟩
  · have a : (sr 0 : D4) ∈ K1 ⊔ K2 := Subgroup.mem_sup_left s1
    have b : (sr 3 : D4) ∈ K1 ⊔ K2 := Subgroup.mem_sup_right s2
    refine top_of_gens _ ?_ a
    have e : (r 1 : D4) = sr 3 * sr 0 := by decide
    rw [e]; exact mul_mem b a
  · rw [un, j2]
    intro h
    have : (r 2 : D4) ∈ ({1, sr 0, sr 2} : Set D4) := by
      rw [h, SetLike.mem_coe, mem_K1]; decide
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
    revert this; decide
  · ext g
    rw [SetLike.mem_coe, mem_K1]
    simp
  · ext g
    rw [SetLike.mem_coe, mem_K2]
    simp
  · rw [Nat.card_zpowers, orderOf_r_one]
  · rw [cK _ _ mem_K1]; decide
  · rw [cK _ _ mem_K2]; decide

/-! ### Divisibility -/

/-- The natural numbers ordered by divisibility. -/
structure DN where
  n : ℕ

instance : PartialOrder DN where
  le a b := a.n ∣ b.n
  le_refl a := dvd_refl a.n
  le_trans _ _ _ h h' := dvd_trans h h'
  le_antisymm := by
    rintro ⟨a⟩ ⟨b⟩ h h'
    exact congrArg DN.mk (Nat.dvd_antisymm h h')

lemma dn_le (a b : DN) : a ≤ b ↔ a.n ∣ b.n := Iff.rfl

lemma dn_inf (S : Set DN) : ∃ m, IsGLB S m := by
  classical
  by_cases h : ∀ s ∈ S, s.n = 0
  · refine ⟨⟨0⟩, fun s hs => ?_, fun t _ => dvd_zero t.n⟩
    rw [dn_le, h s hs]
  · push Not at h
    obtain ⟨s0, hs0, h0⟩ := h
    let F : Finset ℕ := s0.n.divisors.filter (fun d => ∀ s ∈ S, d ∣ s.n)
    refine ⟨DN.mk (Finset.lcm F (fun d : ℕ => d)), fun s hs => ?_, fun t ht => ?_⟩
    · change Finset.lcm F (fun d : ℕ => d) ∣ s.n
      refine Finset.lcm_dvd (α := ℕ) fun d hd => ?_
      simp only [F, Finset.mem_filter] at hd
      exact hd.2 s hs
    · have : t.n ∈ F := Finset.mem_filter.2
        ⟨Nat.mem_divisors.2 ⟨ht hs0, h0⟩, fun s hs => ht hs⟩
      exact Finset.dvd_lcm (f := fun d : ℕ => d) this

lemma sup_of_inf {P : Type*} [PartialOrder P] (h : ∀ T : Set P, ∃ m, IsGLB T m) (S : Set P) :
    ∃ m, IsLUB S m := by
  obtain ⟨m, hm⟩ := h (upperBounds S)
  exact ⟨m, isGLB_upperBounds.1 hm⟩

lemma dn_gcd (a b : DN) : IsGLB {a, b} (⟨Nat.gcd a.n b.n⟩ : DN) := by
  constructor
  · rintro x (rfl | rfl)
    · exact Nat.gcd_dvd_left _ _
    · exact Nat.gcd_dvd_right _ _
  · intro t ht
    exact Nat.dvd_gcd (ht (Set.mem_insert _ _)) (ht (Set.mem_insert_of_mem _ rfl))

lemma dn_lcm (a b : DN) : IsLUB {a, b} (⟨Nat.lcm a.n b.n⟩ : DN) := by
  constructor
  · rintro x (rfl | rfl)
    · exact Nat.dvd_lcm_left _ _
    · exact Nat.dvd_lcm_right _ _
  · intro t ht
    exact Nat.lcm_dvd (ht (Set.mem_insert _ _)) (ht (Set.mem_insert_of_mem _ rfl))

abbrev Pos := {x : DN // 0 < x.n}

lemma pos_no_sup (S : Set Pos) (h : ∀ u : ℕ, 0 < u → ∃ s ∈ S, ¬ s.1.n ∣ u) :
    (¬ ∃ u : Pos, u ∈ upperBounds S) ∧ ¬ ∃ m, IsLUB S m := by
  have : ¬ ∃ u : Pos, u ∈ upperBounds S := by
    rintro ⟨u, hu⟩
    obtain ⟨s, hs, hn⟩ := h u.1.n u.2
    exact hn (hu hs)
  exact ⟨this, fun ⟨m, hm⟩ => this ⟨m, hm.1⟩⟩

lemma inf_in_sub {S : Set Pos} {m : Pos} (h : IsGLB (Subtype.val '' S) m.1) : IsGLB S m :=
  ⟨fun _ hs => h.1 ⟨_, hs, rfl⟩, fun _ ht => h.2 (by rintro _ ⟨s, hs, rfl⟩; exact ht hs)⟩

/-- x.grp.order.lattice.02.solution -/
theorem lattice02 :
    (∀ a b : DN, (∃ m, IsGLB {a, b} m) ∧ ∃ m, IsLUB {a, b} m) ∧
    (∀ S : Set DN, (∃ m, IsGLB S m) ∧ ∃ m, IsLUB S m) ∧
    (∀ a b : Pos, ∃ m j : Pos, m.1.n = Nat.gcd a.1.n b.1.n ∧ j.1.n = Nat.lcm a.1.n b.1.n ∧
      IsGLB {a, b} m ∧ IsLUB {a, b} j ∧ IsGLB {a.1, b.1} m.1 ∧ IsLUB {a.1, b.1} j.1) ∧
    (¬ ∀ S : Set Pos, ∃ m, IsLUB S m) ∧
    ((¬ ∃ u : Pos, u ∈ upperBounds (Set.univ : Set Pos)) ∧
      (¬ ∃ m, IsLUB (Set.univ : Set Pos) m) ∧
      ¬ ∃ m, IsLUB {p : Pos | p.1.n.Prime} m) ∧
    ((∀ a : DN, a ≤ ⟨0⟩) ∧ (∀ a : DN, (⟨0⟩ : DN) ≤ a → a = ⟨0⟩) ∧
      (∀ S : Set DN, S.Infinite → IsLUB S ⟨0⟩)) := by
  have hu : (¬ ∃ u : Pos, u ∈ upperBounds (Set.univ : Set Pos)) ∧
      ¬ ∃ m, IsLUB (Set.univ : Set Pos) m := by
    apply pos_no_sup
    intro u hu
    refine ⟨⟨⟨u + 1⟩, Nat.succ_pos _⟩, Set.mem_univ _, fun h => ?_⟩
    have := Nat.le_of_dvd hu h
    exact absurd this (by change ¬ (u + 1 ≤ u); omega)
  have hp : ¬ ∃ m, IsLUB {p : Pos | p.1.n.Prime} m := by
    refine (pos_no_sup _ fun u hu => ?_).2
    obtain ⟨p, hp, hpr⟩ := Nat.exists_infinite_primes (u + 1)
    refine ⟨⟨⟨p⟩, hpr.pos⟩, hpr, fun h => ?_⟩
    have : p ≤ u := Nat.le_of_dvd hu h
    omega
  refine ⟨fun a b => ⟨⟨_, dn_gcd a b⟩, ⟨_, dn_lcm a b⟩⟩,
    fun S => ⟨dn_inf S, sup_of_inf dn_inf S⟩, ?_, fun h => hu.2 (h _), ⟨hu.1, hu.2, hp⟩,
    fun a => dvd_zero a.n, ?_, ?_⟩
  · intro a b
    refine ⟨⟨⟨Nat.gcd a.1.n b.1.n⟩, Nat.gcd_pos_of_pos_left _ a.2⟩,
      ⟨⟨Nat.lcm a.1.n b.1.n⟩, Nat.lcm_pos a.2 b.2⟩, rfl, rfl, ?_, ?_, dn_gcd _ _, dn_lcm _ _⟩
    · apply inf_in_sub
      rw [Set.image_pair]
      exact dn_gcd _ _
    · constructor
      · rintro x (rfl | rfl)
        · exact Nat.dvd_lcm_left _ _
        · exact Nat.dvd_lcm_right _ _
      · intro t ht
        exact Nat.lcm_dvd (ht (Set.mem_insert _ _)) (ht (Set.mem_insert_of_mem _ rfl))
  · rintro ⟨a⟩ h
    exact congrArg DN.mk (Nat.eq_zero_of_zero_dvd h)
  · intro S hS
    refine ⟨fun s _ => dvd_zero s.n, fun t ht => ?_⟩
    rcases Nat.eq_zero_or_pos t.n with h | h
    · rw [dn_le, h]
    · exfalso
      apply hS
      have : Set.Finite (DN.n ⁻¹' (Set.Iic t.n)) :=
        (Set.finite_Iic t.n).preimage (by
          intro x _ y _ e
          cases x; cases y; exact congrArg DN.mk e)
      exact this.subset fun s hs => Nat.le_of_dvd h (ht hs)

/-! ### Supremum of the whole poset -/

abbrev D12 := {x : DN // x.n ∣ 12}
abbrev F5 := {x : DN // x.n ∈ ({1, 2, 3, 4, 9} : Finset ℕ)}

lemma univ_and_empty {P : Type*} [PartialOrder P] (top bot : P) (ht : ∀ x, x ≤ top)
    (hb : ∀ x, bot ≤ x) :
    IsLUB (Set.univ : Set P) top ∧ IsGLB (Set.univ : Set P) bot ∧
    IsLUB (∅ : Set P) bot ∧ IsGLB (∅ : Set P) top :=
  ⟨⟨fun x _ => ht x, fun _ h => h (Set.mem_univ _)⟩,
   ⟨fun x _ => hb x, fun _ h => h (Set.mem_univ _)⟩,
   isLUB_empty_iff.2 hb, isGLB_empty_iff.2 ht⟩

lemma whole (P : Type*) [PartialOrder P] : (∀ u : P, IsLUB Set.univ u ↔ ∀ x, x ≤ u) ∧
    (∀ l : P, IsGLB Set.univ l ↔ ∀ x, l ≤ x) ∧
    (∀ u : P, IsLUB Set.univ u ↔ IsGLB ∅ u) ∧
    (∀ l : P, IsGLB Set.univ l ↔ IsLUB ∅ l) := by
  have h1 : ∀ u : P, IsLUB Set.univ u ↔ ∀ x, x ≤ u := fun u =>
    ⟨fun h x => h.1 (Set.mem_univ x), fun h => ⟨fun x _ => h x, fun _ k => k (Set.mem_univ _)⟩⟩
  have h2 : ∀ l : P, IsGLB Set.univ l ↔ ∀ x, l ≤ x := fun l =>
    ⟨fun h x => h.1 (Set.mem_univ x), fun h => ⟨fun x _ => h x, fun _ k => k (Set.mem_univ _)⟩⟩
  exact ⟨h1, h2, fun u => (h1 u).trans isGLB_empty_iff.symm,
    fun l => (h2 l).trans isLUB_empty_iff.symm⟩

/-- x.grp.order.lattice.03.solution -/
theorem lattice03 :
    (∀ (P : Type*) [PartialOrder P], (∀ u : P, IsLUB Set.univ u ↔ ∀ x, x ≤ u) ∧
      (∀ l : P, IsGLB Set.univ l ↔ ∀ x, l ≤ x) ∧
      (∀ u : P, IsLUB Set.univ u ↔ IsGLB ∅ u) ∧
      (∀ l : P, IsGLB Set.univ l ↔ IsLUB ∅ l)) ∧
    (∃ t b : D12, t.1.n = 12 ∧ b.1.n = 1 ∧ IsLUB Set.univ t ∧ IsGLB Set.univ b ∧
      IsLUB ∅ b ∧ IsGLB ∅ t) ∧
    (IsLUB (Set.univ : Set (Subgroup (Equiv.Perm (Fin 3)))) ⊤ ∧
      IsGLB (Set.univ : Set (Subgroup (Equiv.Perm (Fin 3)))) ⊥ ∧
      IsLUB (∅ : Set (Subgroup (Equiv.Perm (Fin 3)))) ⊥ ∧
      IsGLB (∅ : Set (Subgroup (Equiv.Perm (Fin 3)))) ⊤) ∧
    (∃ b : F5, b.1.n = 1 ∧ IsGLB Set.univ b ∧ IsLUB ∅ b ∧
      (¬ ∃ t : F5, IsLUB Set.univ t) ∧ ¬ ∃ t : F5, IsGLB ∅ t) ∧
    ((¬ ∃ t : ℤ, IsLUB Set.univ t) ∧ (¬ ∃ b : ℤ, IsGLB Set.univ b) ∧
      (¬ ∃ b : ℤ, IsLUB ∅ b) ∧ ¬ ∃ t : ℤ, IsGLB ∅ t) ∧
    (IsLUB (Set.univ : Set DN) ⟨0⟩ ∧ IsGLB (Set.univ : Set DN) ⟨1⟩ ∧
      IsLUB (∅ : Set DN) ⟨1⟩ ∧ IsGLB (∅ : Set DN) ⟨0⟩) := by
  refine ⟨fun P _ => whole P, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨⟨12⟩, dvd_refl _⟩, ⟨⟨1⟩, one_dvd _⟩, rfl, rfl, ?_⟩
    exact univ_and_empty _ _ (fun x : D12 => x.2) (fun x : D12 => one_dvd x.1.n)
  · exact univ_and_empty _ _ (fun _ => le_top) (fun _ => bot_le)
  · have hb : ∀ x : F5, (⟨⟨1⟩, by decide⟩ : F5) ≤ x := fun x => one_dvd x.1.n
    have nt : ¬ ∃ t : F5, ∀ x : F5, x ≤ t := by
      rintro ⟨⟨⟨t⟩, ht⟩, h⟩
      have h4 : 4 ∣ t := h ⟨⟨4⟩, by decide⟩
      have h9 : 9 ∣ t := h ⟨⟨9⟩, by decide⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      omega
    refine ⟨⟨⟨1⟩, by decide⟩, rfl, ((whole F5).2.1 _).2 hb, isLUB_empty_iff.2 hb, ?_, ?_⟩
    · rintro ⟨t, h⟩; exact nt ⟨t, ((whole F5).1 t).1 h⟩
    · rintro ⟨t, h⟩; exact nt ⟨t, isGLB_empty_iff.1 h⟩
  · have nt : ¬ ∃ t : ℤ, ∀ x, x ≤ t := by
      rintro ⟨t, h⟩
      have := h (t + 1); omega
    have nb : ¬ ∃ b : ℤ, ∀ x, b ≤ x := by
      rintro ⟨b, h⟩
      have := h (b - 1); omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro ⟨t, h⟩; exact nt ⟨t, ((whole ℤ).1 t).1 h⟩
    · rintro ⟨b, h⟩; exact nb ⟨b, ((whole ℤ).2.1 b).1 h⟩
    · rintro ⟨b, h⟩; exact nb ⟨b, isLUB_empty_iff.1 h⟩
    · rintro ⟨t, h⟩; exact nt ⟨t, isGLB_empty_iff.1 h⟩
  · exact univ_and_empty _ _ (fun x : DN => dvd_zero x.n) (fun x : DN => one_dvd x.n)

/-! ### Seven elements -/

/-- `0, 1, 2` are `x, y, z`; `3, 4, 5` are `w_xy, w_xz, w_yz`; `6` is `T`. -/
structure Sev where
  i : Fin 7
deriving DecidableEq

instance : Fintype Sev :=
  Fintype.ofEquiv (Fin 7) ⟨Sev.mk, Sev.i, fun _ => rfl, fun _ => rfl⟩

def sevLe (a b : Fin 7) : Prop :=
  a = b ∨ (a, b) ∈ ([(0, 3), (1, 3), (0, 4), (2, 4), (1, 5), (2, 5), (0, 6), (1, 6), (2, 6)] :
    List (Fin 7 × Fin 7))

instance : DecidableRel sevLe := fun a b => by unfold sevLe; infer_instance

instance : PartialOrder Sev where
  le a b := sevLe a.i b.i
  le_refl a := Or.inl rfl
  le_trans a b c := by
    have : ∀ a b c : Fin 7, sevLe a b → sevLe b c → sevLe a c := by decide
    exact this a.i b.i c.i
  le_antisymm a b h h' := by
    have : ∀ a b : Fin 7, sevLe a b → sevLe b a → a = b := by decide
    cases a; cases b
    exact congrArg Sev.mk (this _ _ h h')

instance : DecidableLE Sev := fun a b => inferInstanceAs (Decidable (sevLe a.i b.i))
instance : DecidableLT Sev := fun a b => decidable_of_iff _ (lt_iff_le_not_ge (a := a) (b := b)).symm

def HasProp {P : Type*} [PartialOrder P] (x y z : P) : Prop :=
  (¬ x ≤ y ∧ ¬ y ≤ x ∧ ¬ x ≤ z ∧ ¬ z ≤ x ∧ ¬ y ≤ z ∧ ¬ z ≤ y) ∧
  (¬ ∃ m, IsLUB {x, y} m) ∧ (¬ ∃ m, IsLUB {x, z} m) ∧ (¬ ∃ m, IsLUB {y, z} m) ∧
  ∃ T, IsLUB {x, y, z} T

lemma pair_ub {P : Type*} [PartialOrder P] (a b w : P) :
    w ∈ upperBounds ({a, b} : Set P) ↔ a ≤ w ∧ b ≤ w := by
  simp [mem_upperBounds]

lemma sev_no_sup (a b w : Sev) (h : a ≤ w ∧ b ≤ w)
    (h' : ∀ m : Sev, a ≤ m → b ≤ m → ∃ u : Sev, a ≤ u ∧ b ≤ u ∧ ¬ m ≤ u) :
    ¬ ∃ m, IsLUB ({a, b} : Set Sev) m := by
  rintro ⟨m, hm⟩
  obtain ⟨ha, hb⟩ := (pair_ub _ _ _).1 hm.1
  obtain ⟨u, hau, hbu, hu⟩ := h' m ha hb
  exact hu (hm.2 ((pair_ub _ _ _).2 ⟨hau, hbu⟩))

lemma seven_min {P : Type*} [PartialOrder P] (x y z : P) (h : HasProp x y z) :
    ∃ f : Fin 7 → P, Function.Injective f := by
  obtain ⟨⟨xy, yx, xz, zx, yz, zy⟩, nxy, nxz, nyz, T, hT⟩ := h
  have xT : x ≤ T := hT.1 (by simp)
  have yT : y ≤ T := hT.1 (by simp)
  have zT : z ≤ T := hT.1 (by simp)
  have least : ∀ w, x ≤ w → y ≤ w → z ≤ w → T ≤ w := by
    intro w a b c
    apply hT.2
    rintro v (rfl | rfl | rfl) <;> assumption
  have get : ∀ a b : P, a ≤ T → b ≤ T → (¬ ∃ m, IsLUB {a, b} m) →
      ∃ w, a ≤ w ∧ b ≤ w ∧ ¬ T ≤ w := by
    intro a b ha hb hn
    by_contra hc
    push Not at hc
    refine hn ⟨T, (pair_ub _ _ _).2 ⟨ha, hb⟩, fun w hw => ?_⟩
    obtain ⟨h1, h2⟩ := (pair_ub _ _ _).1 hw
    exact hc w h1 h2
  obtain ⟨u, xu, yu, Tu⟩ := get x y xT yT nxy
  obtain ⟨v, xv, zv, Tv⟩ := get x z xT zT nxz
  obtain ⟨w, yw, zw, Tw⟩ := get y z yT zT nyz
  have zu : ¬ z ≤ u := fun h => Tu (least u xu yu h)
  have yv : ¬ y ≤ v := fun h => Tv (least v xv h zv)
  have xw : ¬ x ≤ w := fun h => Tw (least w h yw zw)
  refine ⟨![x, y, z, u, v, w, T], ?_⟩
  have ne : ∀ {a b c : P}, c ≤ a → ¬ c ≤ b → a ≠ b := fun h n e => n (e ▸ h)
  rw [← List.nodup_ofFn]
  simp only [List.ofFn_succ, List.ofFn_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
    List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    not_false_eq_true, and_true]
  refine ⟨⟨ne le_rfl xy, ne le_rfl xz, (ne yu yx).symm, (ne zv zx).symm, ne le_rfl xw,
      (ne yT yx).symm⟩,
    ⟨ne le_rfl yz, (ne xu xy).symm, ne le_rfl yv, (ne zw zy).symm, (ne xT xy).symm⟩,
    ⟨(ne xu xz).symm, (ne xv xz).symm, (ne yw yz).symm, (ne xT xz).symm⟩,
    ⟨ne yu yv, ne xu xw, (ne zT zu).symm⟩, ⟨ne xv xw, (ne yT yv).symm⟩, (ne xT xw).symm⟩

/-- x.grp.order.lattice.04.solution -/
theorem lattice04 :
    (∃ x y z w1 w2 w3 T : Sev, HasProp x y z ∧ Fintype.card Sev = 7 ∧ IsLUB {x, y, z} T ∧
      upperBounds {x, y} = {w1, T} ∧ upperBounds {x, z} = {w2, T} ∧
      upperBounds {y, z} = {w3, T} ∧ upperBounds {x, y, z} = {T} ∧
      (¬ w1 ≤ T ∧ ¬ T ≤ w1 ∧ ¬ w2 ≤ T ∧ ¬ T ≤ w2 ∧ ¬ w3 ≤ T ∧ ¬ T ≤ w3) ∧
      (∀ a b : Sev, a ⋖ b ↔ (a, b) ∈
        [(x, w1), (y, w1), (x, w2), (z, w2), (y, w3), (z, w3), (x, T), (y, T), (z, T)])) ∧
    (∀ (P : Type*) [PartialOrder P] (x y z : P), HasProp x y z →
      ∃ f : Fin 7 → P, Function.Injective f) := by
  refine ⟨?_, fun P _ x y z h => seven_min x y z h⟩
  have key : ∀ (a b w T : Sev), (∀ u : Sev, (a ≤ u ∧ b ≤ u) ↔ (u = w ∨ u = T)) →
      upperBounds {a, b} = {w, T} := by
    intro a b w T h
    ext u
    rw [pair_ub, h]
    simp
  have u3 : upperBounds ({⟨0⟩, ⟨1⟩, ⟨2⟩} : Set Sev) = {⟨6⟩} := by
    ext u
    have : ∀ u : Sev, ((⟨0⟩ : Sev) ≤ u ∧ (⟨1⟩ : Sev) ≤ u ∧ (⟨2⟩ : Sev) ≤ u) ↔ u = ⟨6⟩ := by
      decide
    simp only [mem_upperBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq]
    exact this u
  have lub : IsLUB ({⟨0⟩, ⟨1⟩, ⟨2⟩} : Set Sev) ⟨6⟩ := by
    rw [IsLUB, u3]; exact isLeast_singleton
  refine ⟨⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩, ⟨5⟩, ⟨6⟩, ?_, by decide, lub,
    key _ _ _ _ (by decide), key _ _ _ _ (by decide), key _ _ _ _ (by decide), u3,
    by decide, ?_⟩
  · refine ⟨by decide, sev_no_sup _ _ ⟨3⟩ (by decide) (by decide),
      sev_no_sup _ _ ⟨4⟩ (by decide) (by decide),
      sev_no_sup _ _ ⟨5⟩ (by decide) (by decide), _, lub⟩
  · unfold CovBy
    decide

/-! ### Two operations without absorption -/

lemma ci_order {L : Type*} (o : L → L → L) (hc : ∀ x y, o x y = o y x)
    (ha : ∀ x y z, o (o x y) z = o x (o y z)) (hi : ∀ x, o x x = x) :
    IsPartialOrder L (fun x y => o x y = x) ∧ IsPartialOrder L (fun x y => o x y = y) := by
  have t1 : ∀ x y z, o x y = x → o y z = y → o x z = x := by
    intro x y z h h'
    calc o x z = o (o x y) z := by rw [h]
      _ = o x (o y z) := ha _ _ _
      _ = x := by rw [h', h]
  have t2 : ∀ x y z, o x y = y → o y z = z → o x z = z := by
    intro x y z h h'
    calc o x z = o x (o y z) := by rw [h']
      _ = o (o x y) z := (ha _ _ _).symm
      _ = z := by rw [h, h']
  exact ⟨{ refl := hi
           trans := t1
           antisymm := fun x y h h' => by rw [← h, hc, h'] },
         { refl := hi
           trans := t2
           antisymm := fun x y h h' => by rw [← h, hc, h'] }⟩

/-- x.grp.order.lattice.05.solution -/
theorem lattice05 :
    (∃ m j : Fin 2 → Fin 2 → Fin 2, (∀ x y, m x y = min x y) ∧ (∀ x y, j x y = min x y) ∧
      (∀ x y, m x y = m y x) ∧ (∀ x y, j x y = j y x) ∧
      (∀ x y z, m (m x y) z = m x (m y z)) ∧ (∀ x y z, j (j x y) z = j x (j y z)) ∧
      (∀ x, m x x = x) ∧ (∀ x, j x x = x) ∧
      m 1 (j 1 0) = 0 ∧ ¬ (∀ x y, m x (j x y) = x) ∧
      (∀ x y, m x y = x ↔ x ≤ y) ∧ (∀ x y, j x y = y ↔ y ≤ x)) ∧
    (∀ (L : Type*) (o : L → L → L), (∀ x y, o x y = o y x) →
      (∀ x y z, o (o x y) z = o x (o y z)) → (∀ x, o x x = x) →
      IsPartialOrder L (fun x y => o x y = x) ∧ IsPartialOrder L (fun x y => o x y = y)) ∧
    (∀ (L : Type*) [Lattice L] (x y : L), x ⊓ y = x ↔ x ⊔ y = y) := by
  refine ⟨⟨fun x y => min x y, fun x y => min x y, fun _ _ => rfl, fun _ _ => rfl,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide⟩, fun L o => ci_order o, fun L _ x y => ?_⟩
  rw [inf_eq_left, sup_eq_right]

/-! ### Distributivity and modularity -/

/-- In a bounded lattice with no chain of four elements the modular law holds. -/
lemma modular_of_no_chain {L : Type*} [Lattice L] [BoundedOrder L] (x y z : L) (hxz : x ≤ z)
    (hne : x ⊔ (y ⊓ z) ≠ (x ⊔ y) ⊓ z) :
    ⊥ < x ∧ x < z ∧ z < ⊤ ∧ y ≠ ⊥ ∧ y ≠ x ∧ y ≠ z ∧ y ≠ ⊤ := by
  refine ⟨bot_lt_iff_ne_bot.2 ?_, lt_of_le_of_ne hxz ?_, lt_top_iff_ne_top.2 ?_,
    ?_, ?_, ?_, ?_⟩
  · rintro rfl; exact hne (by simp)
  · rintro rfl
    exact hne (by rw [inf_comm y, sup_inf_self, inf_comm, inf_sup_self])
  · rintro rfl; exact hne (by simp)
  · rintro rfl; exact hne (by simp [hxz])
  · rintro rfl
    exact hne (by simp [hxz])
  · rintro rfl
    exact hne (by simp [hxz])
  · rintro rfl; exact hne (by simp [hxz])

lemma sub_modular {G : Type*} [Group G] [Finite G] (h : Nat.card G = 4 ∨ Nat.card G = 6)
    (x y z : Subgroup G) (hxz : x ≤ z) : x ⊔ (y ⊓ z) = (x ⊔ y) ⊓ z := by
  by_contra hne
  obtain ⟨h1, h2, h3, -⟩ := modular_of_no_chain x y z hxz hne
  have lt : ∀ A B : Subgroup G, A < B → Nat.card A < Nat.card B ∧ Nat.card A ∣ Nat.card B := by
    intro A B hAB
    refine ⟨?_, card_dvd_of_le hAB.le⟩
    refine lt_of_le_of_ne (card_le_of_le hAB.le) fun e => hAB.ne ?_
    exact eq_of_le_of_card_ge hAB.le e.ge
  have a := lt _ _ h1
  have b := lt _ _ h2
  have c := lt _ _ h3
  rw [card_bot] at a
  rw [card_top] at c
  have num : ∀ n, n = 4 ∨ n = 6 → ∀ q ∈ Finset.range 7, ∀ p ∈ Finset.range 7,
      1 < p → p < q → p ∣ q → q < n → q ∣ n → False := by
    rintro n (rfl | rfl) <;> decide
  have : Nat.card z < 7 := by omega
  exact num _ h (Nat.card z) (Finset.mem_range.2 this) (Nat.card x)
    (Finset.mem_range.2 (by omega)) a.1 b.1 b.2 c.1 c.2

abbrev V4 := Multiplicative (ZMod 2 × ZMod 2)
def va : V4 := Multiplicative.ofAdd (1, 0)
def vb : V4 := Multiplicative.ofAdd (0, 1)

abbrev S3 := Equiv.Perm (Fin 3)

lemma nondistrib {G : Type*} [Group G] (a b c : G) (ha : a * a = 1) (hb : b * b = 1)
    (hc : c * c = 1) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ha1 : a ≠ 1)
    (jab : zpowers a ⊔ zpowers b = ⊤) (jac : zpowers a ⊔ zpowers c = ⊤)
    (jbc : zpowers b ⊔ zpowers c = ⊤) (hat : zpowers a ≠ ⊤) :
    let x := zpowers a
    let y := zpowers b
    let z := zpowers c
    (x ⊓ y) ⊔ (x ⊓ z) = ⊥ ∧ x ⊓ (y ⊔ z) = x ∧ x ⊔ (y ⊓ z) = x ∧ (x ⊔ y) ⊓ (x ⊔ z) = ⊤ ∧
      (x ⊓ y) ⊔ (x ⊓ z) ≠ x ⊓ (y ⊔ z) ∧ x ⊔ (y ⊓ z) ≠ (x ⊔ y) ⊓ (x ⊔ z) := by
  intro x y z
  have h1 : (x ⊓ y) ⊔ (x ⊓ z) = ⊥ := by
    rw [zpowers_inf_bot ha hb hab, zpowers_inf_bot ha hc hac, sup_idem]
  have h2 : x ⊓ (y ⊔ z) = x := by rw [jbc, inf_top_eq]
  have h3 : x ⊔ (y ⊓ z) = x := by rw [zpowers_inf_bot hb hc hbc, sup_bot_eq]
  have h4 : (x ⊔ y) ⊓ (x ⊔ z) = ⊤ := by rw [jab, jac, inf_idem]
  refine ⟨h1, h2, h3, h4, ?_, ?_⟩
  · rw [h1, h2]
    exact fun h => ha1 (zpowers_eq_bot.1 h.symm)
  · rw [h3, h4]; exact hat

lemma not_top_of_two {G : Type*} [Group G] {a b : G} (ha : a * a = 1) (hb1 : b ≠ 1) (hab : b ≠ a) :
    zpowers a ≠ ⊤ := by
  intro h
  have : b ∈ zpowers a := h ▸ mem_top b
  rcases (mem_zpowers_two ha b).1 this with h | h
  · exact hb1 h
  · exact hab h

lemma V4_nondistrib :
    let x := zpowers va
    let y := zpowers vb
    let z := zpowers (va * vb)
    (x ⊓ y) ⊔ (x ⊓ z) = ⊥ ∧ x ⊓ (y ⊔ z) = x ∧ x ⊔ (y ⊓ z) = x ∧ (x ⊔ y) ⊓ (x ⊔ z) = ⊤ ∧
      (x ⊓ y) ⊔ (x ⊓ z) ≠ x ⊓ (y ⊔ z) ∧ x ⊔ (y ⊓ z) ≠ (x ⊔ y) ⊓ (x ⊔ z) :=
  nondistrib va vb (va * vb) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
    (zpowers_sup_top _ _ (by decide)) (zpowers_sup_top _ _ (by decide))
    (zpowers_sup_top _ _ (by decide))
    (not_top_of_two (b := vb) (by decide) (by decide) (by decide))

/-- x.grp.order.lattice.06.solution -/
theorem lattice06 :
    (let x := zpowers va
     let y := zpowers vb
     let z := zpowers (va * vb)
     (x ⊓ y) ⊔ (x ⊓ z) = ⊥ ∧ x ⊓ (y ⊔ z) = x ∧ x ⊔ (y ⊓ z) = x ∧ (x ⊔ y) ⊓ (x ⊔ z) = ⊤ ∧
      (x ⊓ y) ⊔ (x ⊓ z) ≠ x ⊓ (y ⊔ z) ∧ x ⊔ (y ⊓ z) ≠ (x ⊔ y) ⊓ (x ⊔ z)) ∧
    (let x := zpowers (Equiv.swap 0 1 : S3)
     let y := zpowers (Equiv.swap 0 2 : S3)
     let z := zpowers (Equiv.swap 1 2 : S3)
     (x ⊓ y) ⊔ (x ⊓ z) = ⊥ ∧ x ⊓ (y ⊔ z) = x ∧ x ⊔ (y ⊓ z) = x ∧ (x ⊔ y) ⊓ (x ⊔ z) = ⊤ ∧
      (x ⊓ y) ⊔ (x ⊓ z) ≠ x ⊓ (y ⊔ z) ∧ x ⊔ (y ⊓ z) ≠ (x ⊔ y) ⊓ (x ⊔ z)) ∧
    (∀ x y z : Subgroup V4, x ≤ z → x ⊔ (y ⊓ z) = (x ⊔ y) ⊓ z) ∧
    (∀ x y z : Subgroup S3, x ≤ z → x ⊔ (y ⊓ z) = (x ⊔ y) ⊓ z) ∧
    (let x := zpowers (sr 0 : D4)
     let y := zpowers (sr 3 : D4)
     let z := Subgroup.closure {(sr 0 : D4), r 2}
     x ≤ z ∧ y ⊓ z = ⊥ ∧ x ⊔ (y ⊓ z) = x ∧ x ⊔ y = ⊤ ∧ (x ⊔ y) ⊓ z = z ∧
       Nat.card z = 4 ∧ x ⊔ (y ⊓ z) ≠ (x ⊔ y) ⊓ z) ∧
    (∀ (L : Type*) [Lattice L] [BoundedOrder L] (x y z : L), x ≤ z →
      x ⊔ (y ⊓ z) ≠ (x ⊔ y) ⊓ z →
      ⊥ < x ∧ x < z ∧ z < ⊤ ∧ y ≠ ⊥ ∧ y ≠ x ∧ y ≠ z ∧ y ≠ ⊤) := by
  refine ⟨V4_nondistrib, ?_, ?_, ?_, ?_, fun L _ _ x y z => modular_of_no_chain x y z⟩
  · exact nondistrib _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
      (zpowers_sup_top _ _ (by decide)) (zpowers_sup_top _ _ (by decide))
      (zpowers_sup_top _ _ (by decide))
      (not_top_of_two (b := Equiv.swap 0 2) (by decide) (by decide) (by decide))
  · exact sub_modular (Or.inl (by rw [Nat.card_eq_fintype_card]; rfl))
  · exact sub_modular (Or.inr (by rw [Nat.card_eq_fintype_card]; rfl))
  · intro x y z
    have hz : z = K1 := K1_eq
    have cz : Nat.card z = 4 := by
      rw [hz]
      have : Nat.card K1 = ({1, r 2, sr 0, sr 2} : Finset D4).card := by
        rw [← Nat.card_eq_finsetCard]
        exact Nat.card_congr (Equiv.subtypeEquivRight mem_K1)
      rw [this]; decide
    have xz : x ≤ z := by
      rw [hz, zpowers_le, mem_K1]; decide
    have yz : y ⊓ z = ⊥ := by
      rw [eq_bot_iff]
      intro g hg
      rw [mem_inf, mem_zpowers_two (sr_sq _), hz, mem_K1] at hg
      rw [mem_bot]
      rcases hg with ⟨h | h, h'⟩
      · exact h
      · rw [h] at h'; exact absurd h' (by decide)
    have h1 : x ⊔ (y ⊓ z) = x := by rw [yz, sup_bot_eq]
    have h2 : x ⊔ y = ⊤ := join_s_rs
    have h3 : (x ⊔ y) ⊓ z = z := by rw [h2, top_inf_eq]
    refine ⟨xz, yz, h1, h2, h3, cz, ?_⟩
    rw [h1, h3]
    intro h
    have : Nat.card x = 2 := by
      change Nat.card (zpowers (sr 0 : D4)) = 2
      rw [Nat.card_zpowers, orderOf_sr]
    rw [h, cz] at this
    exact absurd this (by decide)

/-! ### Ordering the lines of a proof -/

/-- x.grp.order.lattice.07.solution -/
theorem lattice07 :
    (∀ (P : Type*) [PartialOrder P], (∀ T : Set P, ∃ i, IsGLB T i) → ∀ S : Set P,
      (upperBounds S).Nonempty ∧ ∃ s, IsGLB (upperBounds S) s ∧
        (∀ x ∈ S, x ∈ lowerBounds (upperBounds S)) ∧ (∀ x ∈ S, x ≤ s) ∧
        s ∈ upperBounds S ∧ IsLeast (upperBounds S) s ∧ IsLUB S s) ∧
    (∀ (P : Type*) [PartialOrder P] (S : Set P) (a : P), a ∈ S →
      (a ∈ upperBounds S ↔ IsGreatest S a)) ∧
    (∃ a b c t s : D12, a.1.n = 2 ∧ b.1.n = 3 ∧ c.1.n = 6 ∧ t.1.n = 12 ∧
      upperBounds {a, b} = {c, t} ∧ IsGLB (upperBounds {a, b}) s ∧ s = c ∧
      ¬ ({a, b} : Set D12) ⊆ upperBounds {a, b} ∧ ¬ (∀ u ∈ upperBounds {a, b}, u ≤ s)) := by
  refine ⟨?_, fun P _ S a ha => ⟨fun h => ⟨ha, h⟩, fun h => h.2⟩, ?_⟩
  · intro P _ h S
    have ne : (upperBounds S).Nonempty := by
      obtain ⟨g, hg⟩ := h ∅
      rw [isGLB_empty_iff] at hg
      exact ⟨g, fun x _ => hg x⟩
    obtain ⟨s, hs⟩ := h (upperBounds S)
    have B : ∀ x ∈ S, x ∈ lowerBounds (upperBounds S) := fun x hx u hu => hu hx
    have C : ∀ x ∈ S, x ≤ s := fun x hx => hs.2 (B x hx)
    have D : s ∈ upperBounds S := C
    have E : IsLeast (upperBounds S) s := ⟨D, hs.1⟩
    exact ⟨ne, s, hs, B, C, D, E, E⟩
  · let a : D12 := ⟨⟨2⟩, by decide⟩
    let b : D12 := ⟨⟨3⟩, by decide⟩
    let c : D12 := ⟨⟨6⟩, by decide⟩
    let t : D12 := ⟨⟨12⟩, by decide⟩
    have U : upperBounds {a, b} = {c, t} := by
      ext ⟨⟨u⟩, hu⟩
      have hu' : u ∣ 12 := hu
      rw [pair_ub]
      change (2 ∣ u ∧ 3 ∣ u) ↔ (_ = c ∨ _ = t)
      have e : ∀ v : D12, ((⟨⟨u⟩, hu⟩ : D12) = v ↔ u = v.1.n) := by
        intro v
        constructor
        · rintro rfl; rfl
        · intro h
          apply Subtype.ext
          exact congrArg DN.mk h
      rw [e c, e t]
      change _ ↔ (u = 6 ∨ u = 12)
      have h12 : u ≤ 12 := Nat.le_of_dvd (by omega) hu'
      have key : ∀ u < 13, u ∣ 12 → ((2 ∣ u ∧ 3 ∣ u) ↔ (u = 6 ∨ u = 12)) := by decide
      exact key u (by omega) hu'
    have G : IsGLB (upperBounds {a, b}) c := by
      rw [U]
      constructor
      · rintro x (rfl | rfl)
        · exact le_rfl
        · change (6 : ℕ) ∣ 12; decide
      · intro w hw
        exact hw (Set.mem_insert _ _)
    refine ⟨a, b, c, t, c, rfl, rfl, rfl, rfl, U, G, rfl, ?_, ?_⟩
    · intro h
      have := (pair_ub _ _ _).1 (h (Set.mem_insert a _))
      exact absurd (show (3 : ℕ) ∣ 2 from this.2) (by decide)
    · intro h
      have : t ∈ upperBounds {a, b} := by
        rw [U]; exact Set.mem_insert_of_mem _ rfl
      exact absurd (show (12 : ℕ) ∣ 6 from h t this) (by decide)

/-! ### The wrong step -/

inductive LTerm (ι : Type) where
  | var : ι → LTerm ι
  | meet : LTerm ι → LTerm ι → LTerm ι
  | join : LTerm ι → LTerm ι → LTerm ι

def LTerm.eval {ι : Type} {L : Type*} [Lattice L] (v : ι → L) : LTerm ι → L
  | .var i => v i
  | .meet s t => s.eval v ⊓ t.eval v
  | .join s t => s.eval v ⊔ t.eval v

lemma eval_coe {ι : Type} {L : Type*} [Lattice L] (M : Sublattice L) (v : ι → M) (t : LTerm ι) :
    ((t.eval v : M) : L) = t.eval (fun i => (v i : L)) := by
  induction t with
  | var i => rfl
  | meet s t hs ht => simp only [LTerm.eval, Sublattice.coe_inf, hs, ht]
  | join s t hs ht => simp only [LTerm.eval, Sublattice.coe_sup, hs, ht]

lemma union_subgroup {G : Type*} [Group G] (H K M : Subgroup G) (h : (M : Set G) = (H : Set G) ∪ (K : Set G)) :
    H ≤ K ∨ K ≤ H := by
  have hM : ∀ g, g ∈ M ↔ g ∈ H ∨ g ∈ K := fun g => Set.ext_iff.1 h g
  by_contra hc
  rw [not_or, not_le_iff_exists_mem_notMem, not_le_iff_exists_mem_notMem] at hc
  obtain ⟨⟨a, ha, haK⟩, ⟨b, hb, hbH⟩⟩ := hc
  have : a * b ∈ M := mul_mem ((hM a).2 (Or.inl ha)) ((hM b).2 (Or.inr hb))
  rcases (hM _).1 this with h' | h'
  · exact hbH ((mul_mem_cancel_left ha).1 h')
  · exact haK ((mul_mem_cancel_right hb).1 h')

/-- x.grp.order.lattice.08.solution -/
theorem lattice08 :
    -- step 1
    (∀ (G : Type*) (A B : Set G), IsGLB {A, B} (A ∩ B) ∧ IsLUB {A, B} (A ∪ B)) ∧
    -- step 2
    (∀ (G : Type*) (A B C : Set G), A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C)) ∧
    -- step 3
    (∀ (G : Type*) [Group G] (H K : Subgroup G),
      ((H ⊓ K : Subgroup G) : Set G) = (H : Set G) ∩ K) ∧
    -- step 4 is wrong
    ((∀ (G : Type*) [Group G] (H K M : Subgroup G), (M : Set G) = (H : Set G) ∪ (K : Set G) → H ≤ K ∨ K ≤ H) ∧
      (∀ (G : Type*) [Group G] (H K : Subgroup G), H ⊔ K = Subgroup.closure ((H : Set G) ∪ K)) ∧
      (zpowers va : Set V4) ∪ (zpowers vb : Set V4) = {1, va, vb} ∧ va * vb ∉ ({1, va, vb} : Set V4) ∧
      ¬ (∀ H K : Subgroup V4, ∃ M : Subgroup V4, (M : Set V4) = (H : Set V4) ∪ (K : Set V4))) ∧
    -- step 5
    (∀ (L : Type*) [Lattice L] (M : Sublattice L) (ι : Type) (s t : LTerm ι),
      (∀ v : ι → L, s.eval v = t.eval v) → ∀ v : ι → M, s.eval v = t.eval v) ∧
    -- the claim is false
    (zpowers va ⊓ (zpowers vb ⊔ zpowers (va * vb)) = zpowers va ∧
      (zpowers va ⊓ zpowers vb) ⊔ (zpowers va ⊓ zpowers (va * vb)) = ⊥ ∧
      ¬ ∀ (G : Type) [Group G] (H K L : Subgroup G), H ⊓ (K ⊔ L) = (H ⊓ K) ⊔ (H ⊓ L)) := by
  refine ⟨fun G A B => ⟨isGLB_pair, isLUB_pair⟩,
    fun G A B C => Set.inter_union_distrib_left _ _ _, fun G _ H K => rfl, ?_, ?_, ?_⟩
  · refine ⟨fun G _ => union_subgroup, ?_, ?_, ?_, ?_⟩
    · intro G _ H K
      rw [Subgroup.closure_union, Subgroup.closure_eq, Subgroup.closure_eq]
    · ext g
      simp only [Set.mem_union, SetLike.mem_coe,
        mem_zpowers_two (show va * va = 1 by decide),
        mem_zpowers_two (show vb * vb = 1 by decide), Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      decide
    · intro h
      obtain ⟨M, hM⟩ := h (zpowers va) (zpowers vb)
      have a : va ∈ M := by
        rw [← SetLike.mem_coe, hM]; exact Or.inl (mem_zpowers _)
      have b : vb ∈ M := by
        rw [← SetLike.mem_coe, hM]; exact Or.inr (mem_zpowers _)
      have : va * vb ∈ (M : Set V4) := mul_mem a b
      rw [hM] at this
      rcases this with h | h
      · rcases (mem_zpowers_two (show va * va = 1 by decide) _).1 h with h | h <;> revert h <;> decide
      · rcases (mem_zpowers_two (show vb * vb = 1 by decide) _).1 h with h | h <;> revert h <;> decide
  · intro L _ M ι s t h v
    apply Subtype.ext
    rw [eval_coe, eval_coe]
    exact h _
  · have d := V4_nondistrib
    refine ⟨d.2.1, d.1, fun h => ?_⟩
    exact d.2.2.2.2.1 (h V4 _ _ _).symm

end Arche.Lessons.Sol.L2.B18

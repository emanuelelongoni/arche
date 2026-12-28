import Mathlib

/-!
# Worked solutions: chains, antichains and closure operators

Certificates for the solutions of Exercise 18 of the lesson on chains and antichains and of
Exercises 1 to 7 of the lesson on closure operators.
-/

namespace Arche.Lessons.Sol.L2.B13

open scoped Pointwise

/-! ## Disjoint sum and ordinal sum -/

/-- `h` is the height for `r`: some chain has `h + 1` elements and none has more. -/
def IsHeight {α : Type*} (r : α → α → Prop) (h : ℕ) : Prop :=
  (∃ C : Finset α, IsChain r (C : Set α) ∧ C.card = h + 1) ∧
    ∀ C : Finset α, IsChain r (C : Set α) → C.card ≤ h + 1

/-- `w` is the width for `r`: some antichain has `w` elements and none has more. -/
def IsWidth {α : Type*} (r : α → α → Prop) (w : ℕ) : Prop :=
  (∃ A : Finset α, IsAntichain r (A : Set α) ∧ A.card = w) ∧
    ∀ A : Finset α, IsAntichain r (A : Set α) → A.card ≤ w

section Sums

variable {P Q : Type*} (r : P → P → Prop) (s : Q → Q → Prop)

theorem disjoint_sum_order [IsPartialOrder P r] [IsPartialOrder Q s] :
    IsPartialOrder (P ⊕ Q) (Sum.LiftRel r s) where
  refl x := by
    cases x with
    | inl a => exact .inl (refl_of r a)
    | inr b => exact .inr (refl_of s b)
  trans x y z h k := by
    cases h with
    | inl h => cases k with | inl k => exact .inl (trans_of r h k)
    | inr h => cases k with | inr k => exact .inr (trans_of s h k)
  antisymm x y h k := by
    cases h with
    | inl h => cases k with | inl k => rw [antisymm_of r h k]
    | inr h => cases k with | inr k => rw [antisymm_of s h k]

theorem ordinal_sum_order [IsPartialOrder P r] [IsPartialOrder Q s] :
    IsPartialOrder (P ⊕ Q) (Sum.Lex r s) where
  refl x := by
    cases x with
    | inl a => exact .inl (refl_of r a)
    | inr b => exact .inr (refl_of s b)
  trans x y z h k := by
    cases h with
    | inl h =>
      cases k with
      | inl k => exact .inl (trans_of r h k)
      | sep _ _ => exact .sep _ _
    | inr h => cases k with | inr k => exact .inr (trans_of s h k)
    | sep _ _ => cases k with | inr _ => exact .sep _ _
  antisymm x y h k := by
    cases h with
    | inl h => cases k with | inl k => rw [antisymm_of r h k]
    | inr h => cases k with | inr k => rw [antisymm_of s h k]
    | sep _ _ => cases k

theorem chain_left {t : P ⊕ Q → P ⊕ Q → Prop} (ht : ∀ a b, t (.inl a) (.inl b) ↔ r a b)
    {C : Finset (P ⊕ Q)} (hC : IsChain t (C : Set (P ⊕ Q))) : IsChain r (C.toLeft : Set P) := by
  intro a ha b hb hab
  have := hC (Finset.mem_toLeft.1 ha) (Finset.mem_toLeft.1 hb) (by simpa using hab)
  simpa only [ht] using this

theorem chain_right {t : P ⊕ Q → P ⊕ Q → Prop} (ht : ∀ a b, t (.inr a) (.inr b) ↔ s a b)
    {C : Finset (P ⊕ Q)} (hC : IsChain t (C : Set (P ⊕ Q))) : IsChain s (C.toRight : Set Q) := by
  intro a ha b hb hab
  have := hC (Finset.mem_toRight.1 ha) (Finset.mem_toRight.1 hb) (by simpa using hab)
  simpa only [ht] using this

theorem antichain_left {t : P ⊕ Q → P ⊕ Q → Prop} (ht : ∀ a b, t (.inl a) (.inl b) ↔ r a b)
    {C : Finset (P ⊕ Q)} (hC : IsAntichain t (C : Set (P ⊕ Q))) :
    IsAntichain r (C.toLeft : Set P) := by
  intro a ha b hb hab h
  exact hC (Finset.mem_toLeft.1 ha) (Finset.mem_toLeft.1 hb) (by simpa using hab) ((ht a b).2 h)

theorem antichain_right {t : P ⊕ Q → P ⊕ Q → Prop} (ht : ∀ a b, t (.inr a) (.inr b) ↔ s a b)
    {C : Finset (P ⊕ Q)} (hC : IsAntichain t (C : Set (P ⊕ Q))) :
    IsAntichain s (C.toRight : Set Q) := by
  intro a ha b hb hab h
  exact hC (Finset.mem_toRight.1 ha) (Finset.mem_toRight.1 hb) (by simpa using hab) ((ht a b).2 h)

theorem disjoint_sum_height {hP hQ : ℕ} (HP : IsHeight r hP) (HQ : IsHeight s hQ) :
    IsHeight (Sum.LiftRel r s) (max hP hQ) := by
  constructor
  · rcases le_total hQ hP with h | h
    · obtain ⟨C, hC, hc⟩ := HP.1
      refine ⟨C.map .inl, ?_, by rw [Finset.card_map, hc, max_eq_left h]⟩
      rw [Finset.coe_map]
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
      have := hC ha hb (fun e => hab (by rw [e]))
      simpa using this
    · obtain ⟨C, hC, hc⟩ := HQ.1
      refine ⟨C.map .inr, ?_, by rw [Finset.card_map, hc, max_eq_right h]⟩
      rw [Finset.coe_map]
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
      have := hC ha hb (fun e => hab (by rw [e]))
      simpa using this
  · intro C hC
    have h1 := HP.2 _ (chain_left r (t := Sum.LiftRel r s) (by simp) hC)
    have h2 := HQ.2 _ (chain_right s (t := Sum.LiftRel r s) (by simp) hC)
    have h3 := C.card_toLeft_add_card_toRight
    have h4 : C.toLeft = ∅ ∨ C.toRight = ∅ := by
      by_contra h
      rw [not_or] at h
      obtain ⟨a, ha⟩ := Finset.ne_empty_iff_nonempty.1 h.1
      obtain ⟨b, hb⟩ := Finset.ne_empty_iff_nonempty.1 h.2
      have := hC (Finset.mem_toLeft.1 ha) (Finset.mem_toRight.1 hb) (by simp)
      simp at this
    rcases h4 with h | h <;> rw [h, Finset.card_empty] at h3 <;> omega

theorem disjoint_sum_width {wP wQ : ℕ} (HP : IsWidth r wP) (HQ : IsWidth s wQ) :
    IsWidth (Sum.LiftRel r s) (wP + wQ) := by
  constructor
  · obtain ⟨A, hA, ha⟩ := HP.1
    obtain ⟨B, hB, hb⟩ := HQ.1
    refine ⟨A.disjSum B, ?_, by rw [Finset.card_disjSum, ha, hb]⟩
    intro x hx y hy hxy h
    rw [Finset.mem_coe, Finset.mem_disjSum] at hx hy
    rcases hx with ⟨a, ha', rfl⟩ | ⟨a, ha', rfl⟩ <;>
      rcases hy with ⟨b, hb', rfl⟩ | ⟨b, hb', rfl⟩
    · exact hA ha' hb' (fun e => hxy (by rw [e])) (by simpa using h)
    · simp at h
    · simp at h
    · exact hB ha' hb' (fun e => hxy (by rw [e])) (by simpa using h)
  · intro C hC
    have h1 := HP.2 _ (antichain_left r (t := Sum.LiftRel r s) (by simp) hC)
    have h2 := HQ.2 _ (antichain_right s (t := Sum.LiftRel r s) (by simp) hC)
    have h3 := C.card_toLeft_add_card_toRight
    omega

theorem ordinal_sum_height {hP hQ : ℕ} (HP : IsHeight r hP) (HQ : IsHeight s hQ) :
    IsHeight (Sum.Lex r s) (hP + hQ + 1) := by
  constructor
  · obtain ⟨A, hA, ha⟩ := HP.1
    obtain ⟨B, hB, hb⟩ := HQ.1
    refine ⟨A.disjSum B, ?_, by rw [Finset.card_disjSum, ha, hb]; omega⟩
    intro x hx y hy hxy
    rw [Finset.mem_coe, Finset.mem_disjSum] at hx hy
    rcases hx with ⟨a, ha', rfl⟩ | ⟨a, ha', rfl⟩ <;>
      rcases hy with ⟨b, hb', rfl⟩ | ⟨b, hb', rfl⟩
    · have := hA ha' hb' (fun e => hxy (by rw [e]))
      simpa using this
    · exact .inl (.sep _ _)
    · exact .inr (.sep _ _)
    · have := hB ha' hb' (fun e => hxy (by rw [e]))
      simpa using this
  · intro C hC
    have h1 := HP.2 _ (chain_left r (t := Sum.Lex r s) (by simp) hC)
    have h2 := HQ.2 _ (chain_right s (t := Sum.Lex r s) (by simp) hC)
    have h3 := C.card_toLeft_add_card_toRight
    omega

theorem ordinal_sum_width {wP wQ : ℕ} (HP : IsWidth r wP) (HQ : IsWidth s wQ) :
    IsWidth (Sum.Lex r s) (max wP wQ) := by
  constructor
  · rcases le_total wQ wP with h | h
    · obtain ⟨C, hC, hc⟩ := HP.1
      refine ⟨C.map .inl, ?_, by rw [Finset.card_map, hc, max_eq_left h]⟩
      rw [Finset.coe_map]
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab h'
      exact hC ha hb (fun e => hab (by rw [e])) (by simpa using h')
    · obtain ⟨C, hC, hc⟩ := HQ.1
      refine ⟨C.map .inr, ?_, by rw [Finset.card_map, hc, max_eq_right h]⟩
      rw [Finset.coe_map]
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab h'
      exact hC ha hb (fun e => hab (by rw [e])) (by simpa using h')
  · intro C hC
    have h1 := HP.2 _ (antichain_left r (t := Sum.Lex r s) (by simp) hC)
    have h2 := HQ.2 _ (antichain_right s (t := Sum.Lex r s) (by simp) hC)
    have h3 := C.card_toLeft_add_card_toRight
    have h4 : C.toLeft = ∅ ∨ C.toRight = ∅ := by
      by_contra h
      rw [not_or] at h
      obtain ⟨a, ha⟩ := Finset.ne_empty_iff_nonempty.1 h.1
      obtain ⟨b, hb⟩ := Finset.ne_empty_iff_nonempty.1 h.2
      exact hC (Finset.mem_toLeft.1 ha) (Finset.mem_toRight.1 hb) (by simp) (.sep _ _)
    rcases h4 with h | h <;> rw [h, Finset.card_empty] at h3 <;> omega

end Sums

/-- A chain of three elements has height 2 and width 1. -/
theorem three_chain : IsHeight (fun a b : Fin 3 => a ≤ b) 2 ∧ IsWidth (fun a b : Fin 3 => a ≤ b) 1 := by
  refine ⟨⟨⟨Finset.univ, fun a _ b _ _ => le_total a b, rfl⟩, fun C _ => ?_⟩,
    ⟨⟨{0}, by simp, rfl⟩, fun A hA => ?_⟩⟩
  · exact le_trans (Finset.card_le_univ C) (by simp)
  · refine Finset.card_le_one.2 fun a ha b hb => ?_
    by_contra h
    rcases le_total a b with k | k
    · exact hA ha hb h k
    · exact hA hb ha (Ne.symm h) k

/-- An antichain of two elements has height 0 and width 2. -/
theorem two_antichain :
    IsHeight (fun a b : Fin 2 => a = b) 0 ∧ IsWidth (fun a b : Fin 2 => a = b) 2 := by
  refine ⟨⟨⟨{0}, by simp, rfl⟩, fun C hC => ?_⟩,
    ⟨⟨Finset.univ, fun a _ b _ h k => h k, rfl⟩, fun A _ => ?_⟩⟩
  · refine Finset.card_le_one.2 fun a ha b hb => ?_
    by_contra h
    rcases hC ha hb h with k | k
    · exact h k
    · exact h k.symm
  · exact le_trans (Finset.card_le_univ A) (by simp)

/-- `x.grp.order.chains-and-antichains.18.solution` -/
theorem chains_18 :
    (∀ (P Q : Type*) [PartialOrder P] [PartialOrder Q],
      IsPartialOrder (P ⊕ Q) (Sum.LiftRel (· ≤ ·) (· ≤ ·)) ∧
      IsPartialOrder (P ⊕ Q) (Sum.Lex (· ≤ ·) (· ≤ ·)) ∧
      (∀ a b : P, (Sum.LiftRel (· ≤ ·) (· ≤ ·) (Sum.inl a : P ⊕ Q) (Sum.inl b) ↔ a ≤ b) ∧
        (Sum.Lex (· ≤ ·) (· ≤ ·) (Sum.inl a : P ⊕ Q) (Sum.inl b) ↔ a ≤ b)) ∧
      (∀ a b : Q, (Sum.LiftRel (· ≤ ·) (· ≤ ·) (Sum.inr a : P ⊕ Q) (Sum.inr b) ↔ a ≤ b) ∧
        (Sum.Lex (· ≤ ·) (· ≤ ·) (Sum.inr a : P ⊕ Q) (Sum.inr b) ↔ a ≤ b))) ∧
    (∀ (P Q : Type*) [PartialOrder P] [PartialOrder Q] (hP hQ wP wQ : ℕ),
      IsHeight (α := P) (· ≤ ·) hP → IsHeight (α := Q) (· ≤ ·) hQ →
      IsWidth (α := P) (· ≤ ·) wP → IsWidth (α := Q) (· ≤ ·) wQ →
      IsHeight (α := P ⊕ Q) (Sum.LiftRel (· ≤ ·) (· ≤ ·)) (max hP hQ) ∧
      IsWidth (α := P ⊕ Q) (Sum.LiftRel (· ≤ ·) (· ≤ ·)) (wP + wQ) ∧
      IsHeight (α := P ⊕ Q) (Sum.Lex (· ≤ ·) (· ≤ ·)) (hP + hQ + 1) ∧
      IsWidth (α := P ⊕ Q) (Sum.Lex (· ≤ ·) (· ≤ ·)) (max wP wQ)) ∧
    (IsHeight (Sum.LiftRel (fun a b : Fin 3 => a ≤ b) (fun a b : Fin 2 => a = b)) 2 ∧
      IsWidth (Sum.LiftRel (fun a b : Fin 3 => a ≤ b) (fun a b : Fin 2 => a = b)) 3 ∧
      IsHeight (Sum.Lex (fun a b : Fin 3 => a ≤ b) (fun a b : Fin 2 => a = b)) 3 ∧
      IsWidth (Sum.Lex (fun a b : Fin 3 => a ≤ b) (fun a b : Fin 2 => a = b)) 2) := by
  refine ⟨fun P Q _ _ => ⟨disjoint_sum_order _ _, ordinal_sum_order _ _, by simp, by simp⟩,
    fun P Q _ _ hP hQ wP wQ H1 H2 W1 W2 => ⟨disjoint_sum_height _ _ H1 H2,
      disjoint_sum_width _ _ W1 W2, ordinal_sum_height _ _ H1 H2, ordinal_sum_width _ _ W1 W2⟩,
    disjoint_sum_height _ _ three_chain.1 two_antichain.1,
    disjoint_sum_width _ _ three_chain.2 two_antichain.2,
    ordinal_sum_height _ _ three_chain.1 two_antichain.1,
    ordinal_sum_width _ _ three_chain.2 two_antichain.2⟩

/-! ## Intersection-closed families -/

/-- The family contains the intersection of each of its subfamilies; the empty one gives `univ`. -/
def IntersectionClosed {X : Type*} (F : Set (Set X)) : Prop := ∀ S ⊆ F, ⋂₀ S ∈ F

/-- Closed under intersections of non-empty subfamilies. -/
def NonemptyClosed {X : Type*} (F : Set (Set X)) : Prop := ∀ S ⊆ F, S.Nonempty → ⋂₀ S ∈ F

theorem ic_of_nonempty {X : Type*} {F : Set (Set X)} (h : NonemptyClosed F) (hu : Set.univ ∈ F) :
    IntersectionClosed F := by
  intro S hS
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simpa using hu
  · exact h S hS hne

theorem ic_insert_univ {X : Type*} {F : Set (Set X)} (h : NonemptyClosed F) :
    IntersectionClosed (insert Set.univ F) := by
  refine ic_of_nonempty (fun S hS _ => ?_) (Set.mem_insert _ _)
  have e : ⋂₀ S = ⋂₀ (S \ {Set.univ}) := by
    refine Set.Subset.antisymm (Set.sInter_subset_sInter Set.sdiff_subset) fun x hx C hC => ?_
    by_cases k : C = Set.univ
    · rw [k]; trivial
    · exact hx C ⟨hC, k⟩
  rw [e]
  rcases (S \ {Set.univ}).eq_empty_or_nonempty with k | k
  · rw [k, Set.sInter_empty]; exact Set.mem_insert _ _
  · refine Set.mem_insert_of_mem _ (h _ (fun C hC => ?_) k)
    rcases hS hC.1 with e' | e'
    · exact absurd e' hC.2
    · exact e'

/-- The subsets underlying the subgroups with property `p`. -/
def subgroupSets (G : Type*) [Group G] (p : Subgroup G → Prop) : Set (Set G) :=
  {s | ∃ H : Subgroup G, p H ∧ (H : Set G) = s}

theorem sInter_subgroupSets {G : Type*} [Group G] {p : Subgroup G → Prop} {S : Set (Set G)}
    (hS : S ⊆ subgroupSets G p) :
    ((sInf {H : Subgroup G | (H : Set G) ∈ S} : Subgroup G) : Set G) = ⋂₀ S := by
  ext x
  simp only [Subgroup.coe_sInf, Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_sInter, SetLike.mem_coe]
  constructor
  · intro h s hs
    obtain ⟨H, _, rfl⟩ := hS hs
    exact h H hs
  · exact fun h H hH => h _ hH

theorem subgroups_closed (G : Type*) [Group G] :
    IntersectionClosed (subgroupSets G fun _ => True) :=
  fun _ hS => ⟨_, trivial, sInter_subgroupSets hS⟩

theorem normal_closed (G : Type*) [Group G] :
    IntersectionClosed (subgroupSets G fun H => H.Normal) := by
  intro S hS
  refine ⟨_, ⟨fun x hx g => ?_⟩, sInter_subgroupSets hS⟩
  rw [Subgroup.mem_sInf] at hx ⊢
  intro H hH
  obtain ⟨K, hK, e⟩ := hS hH
  have : K = H := SetLike.coe_injective e
  subst this
  exact hK.conj_mem x (hx _ hH) g

theorem abelian_nonempty (G : Type*) [Group G] :
    NonemptyClosed (subgroupSets G fun H => ∀ a ∈ H, ∀ b ∈ H, a * b = b * a) := by
  intro S hS ⟨s, hs⟩
  refine ⟨_, fun a ha b hb => ?_, sInter_subgroupSets hS⟩
  obtain ⟨H, hH, e⟩ := hS hs
  have k : (H : Set G) ∈ S := e ▸ hs
  exact hH a (Subgroup.mem_sInf.1 ha H k) b (Subgroup.mem_sInf.1 hb H k)

theorem cyclic_nonempty (G : Type*) [Group G] :
    NonemptyClosed (subgroupSets G fun H => IsCyclic H) := by
  intro S hS ⟨s, hs⟩
  refine ⟨_, ?_, sInter_subgroupSets hS⟩
  obtain ⟨H, hH, e⟩ := hS hs
  have k : (H : Set G) ∈ S := e ▸ hs
  have le : sInf {H : Subgroup G | (H : Set G) ∈ S} ≤ H := sInf_le k
  exact isCyclic_of_injective (Subgroup.inclusion le) (Subgroup.inclusion_injective le)

theorem finite_nonempty (G : Type*) [Group G] :
    NonemptyClosed (subgroupSets G fun H => (H : Set G).Finite) := by
  intro S hS ⟨s, hs⟩
  refine ⟨_, ?_, sInter_subgroupSets hS⟩
  change (_ : Set G).Finite
  rw [sInter_subgroupSets hS]
  obtain ⟨H, hH, e⟩ := hS hs
  exact (e ▸ hH : s.Finite).subset (Set.sInter_subset_of_mem hs)

theorem abelian_s3_not :
    ¬ IntersectionClosed (subgroupSets (Equiv.Perm (Fin 3))
      fun H => ∀ a ∈ H, ∀ b ∈ H, a * b = b * a) := by
  intro h
  obtain ⟨H, hH, e⟩ := h ∅ (Set.empty_subset _)
  rw [Set.sInter_empty] at e
  have m : ∀ x, x ∈ H := fun x => by
    rw [← SetLike.mem_coe, e]; trivial
  have := hH (Equiv.swap 0 1) (m _) (Equiv.swap 0 2) (m _)
  revert this
  decide

theorem cyclic_v4_not :
    ¬ IntersectionClosed (subgroupSets (Multiplicative (ZMod 2 × ZMod 2))
      fun H => IsCyclic H) := by
  intro h
  obtain ⟨H, hH, e⟩ := h ∅ (Set.empty_subset _)
  rw [Set.sInter_empty] at e
  have : H = ⊤ := SetLike.coe_injective (by rw [e, Subgroup.coe_top])
  subst this
  have : IsCyclic (Multiplicative (ZMod 2 × ZMod 2)) :=
    isCyclic_of_surjective Subgroup.topEquiv Subgroup.topEquiv.surjective
  obtain ⟨g, hg⟩ := this.exists_generator
  have h2 : orderOf g = 4 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card]
    rfl
  have h3 : orderOf g ∣ 2 := by
    apply orderOf_dvd_of_pow_eq_one
    have k : ∀ x : Multiplicative (ZMod 2 × ZMod 2), x ^ 2 = 1 := by decide
    exact k g
  rw [h2] at h3
  omega

theorem finite_infinite_not (G : Type*) [Group G] [Infinite G] :
    ¬ IntersectionClosed (subgroupSets G fun H => (H : Set G).Finite) := by
  intro h
  obtain ⟨H, hH, e⟩ := h ∅ (Set.empty_subset _)
  rw [Set.sInter_empty] at e
  rw [e] at hH
  exact Set.infinite_univ hH

/-- The subgroups of finite index in `ℤ`, as sets. -/
def finiteIndexSets : Set (Set ℤ) := {s | ∃ H : AddSubgroup ℤ, H.index ≠ 0 ∧ (H : Set ℤ) = s}

theorem finiteIndex_int :
    Set.univ ∈ finiteIndexSets ∧ (∀ s ∈ finiteIndexSets, ∀ t ∈ finiteIndexSets, s ∩ t ∈ finiteIndexSets) ∧
    (⋂ p : Nat.Primes, ((AddSubgroup.zmultiples ((p : ℕ) : ℤ)) : Set ℤ)) = {0} ∧
    (⊥ : AddSubgroup ℤ).index = 0 ∧ ¬ IntersectionClosed finiteIndexSets := by
  have hbot : (⊥ : AddSubgroup ℤ).index = 0 := by
    rw [AddSubgroup.index_bot]; exact Nat.card_eq_zero_of_infinite
  have hint : (⋂ p : Nat.Primes, ((AddSubgroup.zmultiples ((p : ℕ) : ℤ)) : Set ℤ)) = {0} := by
    ext x
    simp only [Set.mem_iInter, SetLike.mem_coe, Int.mem_zmultiples_iff, Set.mem_singleton_iff]
    constructor
    · intro h
      by_contra hx
      obtain ⟨p, hp, hpr⟩ := Nat.exists_infinite_primes (x.natAbs + 1)
      have := h ⟨p, hpr⟩
      have h2 : p ∣ x.natAbs := Int.natCast_dvd.1 this
      have := Nat.le_of_dvd (Int.natAbs_pos.2 hx) h2
      omega
    · rintro rfl p; exact dvd_zero _
  refine ⟨⟨⊤, by simp, AddSubgroup.coe_top⟩, ?_, hint, hbot, ?_⟩
  · rintro _ ⟨H, hH, rfl⟩ _ ⟨K, hK, rfl⟩
    exact ⟨H ⊓ K, AddSubgroup.index_inf_ne_zero hH hK, AddSubgroup.coe_inf H K⟩
  · intro h
    obtain ⟨H, hH, e⟩ := h (Set.range fun p : Nat.Primes =>
        ((AddSubgroup.zmultiples ((p : ℕ) : ℤ)) : Set ℤ)) (by
      rintro _ ⟨p, rfl⟩
      refine ⟨_, ?_, rfl⟩
      rw [Int.index_zmultiples]
      simpa using p.2.ne_zero)
    rw [Set.sInter_range, hint] at e
    have : H = ⊥ := SetLike.coe_injective (by rw [e, AddSubgroup.coe_bot])
    exact hH (this ▸ hbot)

theorem subsemigroups_closed (G : Type*) [Group G] :
    IntersectionClosed {B : Set G | ∀ b ∈ B, ∀ c ∈ B, b * c ∈ B} :=
  fun _ hS b hb c hc B hB => hS hB b (hb B hB) c (hc B hB)

theorem transitive_closed (Y : Type*) :
    IntersectionClosed {R : Set (Y × Y) | ∀ x y z, (x, y) ∈ R → (y, z) ∈ R → (x, z) ∈ R} :=
  fun _ hS x y z h k R hR => hS hR x y z (h R hR) (k R hR)

/-- The partial orders on `Y`, as sets of pairs. -/
def partialOrders (Y : Type*) : Set (Set (Y × Y)) :=
  {R | (∀ y, (y, y) ∈ R) ∧ (∀ x y, (x, y) ∈ R → (y, x) ∈ R → x = y) ∧
    ∀ x y z, (x, y) ∈ R → (y, z) ∈ R → (x, z) ∈ R}

theorem partialOrders_nonempty (Y : Type*) : NonemptyClosed (partialOrders Y) := by
  intro S hS ⟨s, hs⟩
  exact ⟨fun y R hR => (hS hR).1 y, fun x y h k => (hS hs).2.1 x y (h s hs) (k s hs),
    fun x y z h k R hR => (hS hR).2.2 x y z (h R hR) (k R hR)⟩

theorem partialOrders_two_not : ¬ IntersectionClosed (partialOrders (Fin 2)) := by
  intro h
  have := (h ∅ (Set.empty_subset _)).2.1 0 1
  rw [Set.sInter_empty] at this
  exact absurd (this trivial trivial) (by decide)

theorem downsets_closed (P : Type*) [PartialOrder P] :
    IntersectionClosed {D : Set P | ∀ x y : P, x ≤ y → y ∈ D → x ∈ D} :=
  fun _ hS x y h hy D hD => hS hD x y h (hy D hD)

/-- `x.grp.order.closure-operator.01.solution` -/
theorem closure_01 :
    (∀ (G : Type*) [Group G], IntersectionClosed (subgroupSets G fun _ => True)) ∧
    (∀ (G : Type*) [Group G], IntersectionClosed (subgroupSets G fun H => H.Normal)) ∧
    (¬ IntersectionClosed (subgroupSets (Equiv.Perm (Fin 3))
        fun H => ∀ a ∈ H, ∀ b ∈ H, a * b = b * a) ∧
      NonemptyClosed (subgroupSets (Equiv.Perm (Fin 3))
        fun H => ∀ a ∈ H, ∀ b ∈ H, a * b = b * a) ∧
      IntersectionClosed (insert Set.univ (subgroupSets (Equiv.Perm (Fin 3))
        fun H => ∀ a ∈ H, ∀ b ∈ H, a * b = b * a))) ∧
    (¬ IntersectionClosed (subgroupSets (Multiplicative (ZMod 2 × ZMod 2)) fun H => IsCyclic H) ∧
      NonemptyClosed (subgroupSets (Multiplicative (ZMod 2 × ZMod 2)) fun H => IsCyclic H) ∧
      IntersectionClosed (insert Set.univ
        (subgroupSets (Multiplicative (ZMod 2 × ZMod 2)) fun H => IsCyclic H))) ∧
    (∀ (G : Type*) [Group G] [Infinite G],
      ¬ IntersectionClosed (subgroupSets G fun H => (H : Set G).Finite) ∧
      NonemptyClosed (subgroupSets G fun H => (H : Set G).Finite) ∧
      IntersectionClosed (insert Set.univ (subgroupSets G fun H => (H : Set G).Finite))) ∧
    (Set.univ ∈ finiteIndexSets ∧
      (∀ s ∈ finiteIndexSets, ∀ t ∈ finiteIndexSets, s ∩ t ∈ finiteIndexSets) ∧
      (⋂ p : Nat.Primes, ((AddSubgroup.zmultiples ((p : ℕ) : ℤ)) : Set ℤ)) = {0} ∧
      (⊥ : AddSubgroup ℤ).index = 0 ∧ ¬ IntersectionClosed finiteIndexSets) ∧
    (∀ (G : Type*) [Group G],
      IntersectionClosed {B : Set G | ∀ b ∈ B, ∀ c ∈ B, b * c ∈ B}) ∧
    (∀ Y : Type*, IntersectionClosed
      {R : Set (Y × Y) | ∀ x y z, (x, y) ∈ R → (y, z) ∈ R → (x, z) ∈ R}) ∧
    (¬ IntersectionClosed (partialOrders (Fin 2)) ∧ NonemptyClosed (partialOrders (Fin 2)) ∧
      IntersectionClosed (insert Set.univ (partialOrders (Fin 2)))) ∧
    (∀ (P : Type*) [PartialOrder P],
      IntersectionClosed {D : Set P | ∀ x y : P, x ≤ y → y ∈ D → x ∈ D}) :=
  ⟨fun G _ => subgroups_closed G, fun G _ => normal_closed G,
    ⟨abelian_s3_not, abelian_nonempty _, ic_insert_univ (abelian_nonempty _)⟩,
    ⟨cyclic_v4_not, cyclic_nonempty _, ic_insert_univ (cyclic_nonempty _)⟩,
    fun G _ _ => ⟨finite_infinite_not G, finite_nonempty G, ic_insert_univ (finite_nonempty G)⟩,
    finiteIndex_int, fun G _ => subsemigroups_closed G, transitive_closed,
    ⟨partialOrders_two_not, partialOrders_nonempty _, ic_insert_univ (partialOrders_nonempty _)⟩,
    fun P _ => downsets_closed P⟩

/-! ## Generated subgroups and normal closures -/

/-- The Klein four-group inside `S₄`. -/
def V4 : Subgroup (Equiv.Perm (Fin 4)) where
  carrier := {x | x = 1 ∨ x = Equiv.swap 0 1 * Equiv.swap 2 3 ∨
    x = Equiv.swap 0 2 * Equiv.swap 1 3 ∨ x = Equiv.swap 0 3 * Equiv.swap 1 2}
  one_mem' := Or.inl rfl
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> decide
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at *
    rcases ha with rfl | rfl | rfl | rfl <;> decide

theorem V4_normal : V4.Normal := by
  refine ⟨fun x hx g => ?_⟩
  change _ ∨ _ ∨ _ ∨ _
  change _ ∨ _ ∨ _ ∨ _ at hx
  rcases hx with rfl | rfl | rfl | rfl <;> revert g <;> decide

theorem ncl_S4 :
    Subgroup.normalClosure {(Equiv.swap 0 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4))} = V4 := by
  apply le_antisymm
  · have := V4_normal
    refine Subgroup.normalClosure_le_normal ?_
    rw [Set.singleton_subset_iff]
    exact Or.inr (Or.inl rfl)
  · intro x hx
    have m : ∀ g : Equiv.Perm (Fin 4), g * (Equiv.swap 0 1 * Equiv.swap 2 3) * g⁻¹ ∈
        Subgroup.normalClosure {(Equiv.swap 0 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4))} :=
      fun g => Subgroup.normalClosure_normal.conj_mem _
        (Subgroup.subset_normalClosure (Set.mem_singleton _)) g
    rcases hx with rfl | rfl | rfl | rfl
    · exact one_mem _
    · exact Subgroup.subset_normalClosure (Set.mem_singleton _)
    · have h := m (Equiv.swap 1 2)
      have e : (Equiv.swap 1 2 : Equiv.Perm (Fin 4)) * (Equiv.swap 0 1 * Equiv.swap 2 3) *
          (Equiv.swap 1 2)⁻¹ = Equiv.swap 0 2 * Equiv.swap 1 3 := by decide
      rwa [e] at h
    · have h := m (Equiv.swap 1 3)
      have e : (Equiv.swap 1 3 : Equiv.Perm (Fin 4)) * (Equiv.swap 0 1 * Equiv.swap 2 3) *
          (Equiv.swap 1 3)⁻¹ = Equiv.swap 0 3 * Equiv.swap 1 2 := by decide
      rwa [e] at h

/-- The subgroup `{e, r², s, r²s}` of `D₄`. -/
def K4 : Subgroup (DihedralGroup 4) where
  carrier := {x | x = 1 ∨ x = .r 2 ∨ x = .sr 0 ∨ x = .sr 2}
  one_mem' := Or.inl rfl
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> decide
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at *
    rcases ha with rfl | rfl | rfl | rfl <;> decide

theorem K4_normal : K4.Normal := by
  refine ⟨fun x hx g => ?_⟩
  change _ ∨ _ ∨ _ ∨ _
  change _ ∨ _ ∨ _ ∨ _ at hx
  rcases hx with rfl | rfl | rfl | rfl <;> revert g <;> decide

theorem conj_s : (∀ g : DihedralGroup 4, g * .sr 0 * g⁻¹ = .sr 0 ∨ g * .sr 0 * g⁻¹ = .sr 2) ∧
    ∃ g : DihedralGroup 4, g * .sr 0 * g⁻¹ = .sr 2 := by decide

theorem ncl_D4 : Subgroup.normalClosure {(.sr 0 : DihedralGroup 4)} = K4 := by
  apply le_antisymm
  · have := K4_normal
    refine Subgroup.normalClosure_le_normal ?_
    rw [Set.singleton_subset_iff]
    exact Or.inr (Or.inr (Or.inl rfl))
  · intro x hx
    have h0 : (.sr 0 : DihedralGroup 4) ∈ Subgroup.normalClosure {(.sr 0 : DihedralGroup 4)} :=
      Subgroup.subset_normalClosure (Set.mem_singleton _)
    have h2 : (.sr 2 : DihedralGroup 4) ∈ Subgroup.normalClosure {(.sr 0 : DihedralGroup 4)} := by
      obtain ⟨g, hg⟩ := conj_s.2
      rw [← hg]
      exact Subgroup.normalClosure_normal.conj_mem _ h0 g
    rcases hx with rfl | rfl | rfl | rfl
    · exact one_mem _
    · have e : (.sr 0 : DihedralGroup 4) * .sr 2 = .r 2 := by decide
      rw [← e]; exact mul_mem h0 h2
    · exact h0
    · exact h2

theorem ncl_A4 (t : alternatingGroup (Fin 4))
    (ht : (t : Equiv.Perm (Fin 4)) = Equiv.swap 0 1 * Equiv.swap 1 2) :
    Subgroup.normalClosure {t} = ⊤ := by
  have hA : Nat.card (alternatingGroup (Fin 4)) = 12 := by
    rw [nat_card_alternatingGroup]; simp [Nat.factorial]
  let N := Subgroup.normalClosure {t}
  have hN : ∀ g : alternatingGroup (Fin 4), g * t * g⁻¹ ∈ N := fun g =>
    Subgroup.normalClosure_normal.conj_mem _
      (Subgroup.subset_normalClosure (Set.mem_singleton _)) g
  -- nine distinct elements: the identity, four conjugates and their inverses
  let S : Finset (alternatingGroup (Fin 4)) :=
    Finset.univ.image (fun g => g * t * g⁻¹) ∪ Finset.univ.image (fun g => (g * t * g⁻¹)⁻¹) ∪ {1}
  have ht' : t = ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩ :=
    Subtype.ext ht
  have hS : S.card = 9 := by
    simp only [S, ht']
    decide
  have hsub : (S : Set (alternatingGroup (Fin 4))) ⊆ (N : Set (alternatingGroup (Fin 4))) := by
    intro x hx
    simp only [S, Finset.coe_union, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Finset.coe_singleton, Set.mem_union, Set.mem_range, Set.mem_singleton_iff] at hx
    rcases hx with (⟨g, rfl⟩ | ⟨g, rfl⟩) | rfl
    · exact hN g
    · exact inv_mem (hN g)
    · exact one_mem N
  have h9 : 9 ≤ Nat.card N := by
    have := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_coe_finset, hS, ← Nat.card_coe_set_eq] at this
    exact this
  have hd : Nat.card N ∣ 12 := hA ▸ N.card_subgroup_dvd_card
  have h12 : Nat.card N = 12 := by
    obtain ⟨k, hk⟩ := hd
    have : k = 1 := by
      rcases k with _ | _ | k
      · omega
      · rfl
      · nlinarith
    subst this; omega
  exact N.eq_top_of_card_eq (h12.trans hA.symm)

/-- `x.grp.order.closure-operator.02.solution` -/
theorem closure_02 :
    AddSubgroup.closure ({12, 18, 27} : Set ℤ) = AddSubgroup.zmultiples 3 ∧
    AddSubgroup.closure ({1/2, 1/3} : Set ℚ) = AddSubgroup.zmultiples (1/6) ∧
    (AddSubgroup.closure ({8, 6} : Set (ZMod 12)) : Set (ZMod 12)) = {0, 2, 4, 6, 8, 10} ∧
    (Subgroup.normalClosure {(Equiv.swap 0 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4))} :
        Set (Equiv.Perm (Fin 4))) =
      {1, Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3,
        Equiv.swap 0 3 * Equiv.swap 1 2} ∧
    (Subgroup.normalClosure {(.sr 0 : DihedralGroup 4)} : Set (DihedralGroup 4)) =
      {1, .r 2, .sr 0, .sr 2} ∧
    ((∀ g : DihedralGroup 4, g * .sr 0 * g⁻¹ = .sr 0 ∨ g * .sr 0 * g⁻¹ = .sr 2) ∧
      ∃ g : DihedralGroup 4, g * .sr 0 * g⁻¹ = .sr 2) ∧
    (∀ t : alternatingGroup (Fin 4), (t : Equiv.Perm (Fin 4)) = Equiv.swap 0 1 * Equiv.swap 1 2 →
      Subgroup.normalClosure {t} = ⊤) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, conj_s, ncl_A4⟩
  · apply le_antisymm
    · rw [AddSubgroup.closure_le]
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rw [SetLike.mem_coe, Int.mem_zmultiples_iff]
      omega
    · rw [AddSubgroup.zmultiples_le]
      have h1 : (27 : ℤ) ∈ AddSubgroup.closure ({12, 18, 27} : Set ℤ) :=
        AddSubgroup.subset_closure (by simp)
      have h2 : (12 : ℤ) ∈ AddSubgroup.closure ({12, 18, 27} : Set ℤ) :=
        AddSubgroup.subset_closure (by simp)
      simpa using sub_mem h1 (add_mem h2 h2)
  · apply le_antisymm
    · rw [AddSubgroup.closure_le]
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rw [SetLike.mem_coe, AddSubgroup.mem_zmultiples_iff]
      rcases hx with rfl | rfl
      · exact ⟨3, by norm_num⟩
      · exact ⟨2, by norm_num⟩
    · rw [AddSubgroup.zmultiples_le]
      have h1 : (1/2 : ℚ) ∈ AddSubgroup.closure ({1/2, 1/3} : Set ℚ) :=
        AddSubgroup.subset_closure (by simp)
      have h2 : (1/3 : ℚ) ∈ AddSubgroup.closure ({1/2, 1/3} : Set ℚ) :=
        AddSubgroup.subset_closure (by simp)
      have := sub_mem h1 h2
      norm_num at this ⊢
      exact this
  · have h8 : (8 : ZMod 12) ∈ AddSubgroup.closure ({8, 6} : Set (ZMod 12)) :=
      AddSubgroup.subset_closure (by simp)
    have h6 : (6 : ZMod 12) ∈ AddSubgroup.closure ({8, 6} : Set (ZMod 12)) :=
      AddSubgroup.subset_closure (by simp)
    have h2 : (2 : ZMod 12) ∈ AddSubgroup.closure ({8, 6} : Set (ZMod 12)) := by
      have e : (8 : ZMod 12) + 6 = 2 := by decide
      exact e ▸ add_mem h8 h6
    apply Set.Subset.antisymm
    · let E : AddSubgroup (ZMod 12) :=
        { carrier := {x | x = 0 ∨ x = 2 ∨ x = 4 ∨ x = 6 ∨ x = 8 ∨ x = 10}
          zero_mem' := Or.inl rfl
          add_mem' := by
            intro a b ha hb
            simp only [Set.mem_ofPred_eq] at *
            revert a b
            decide
          neg_mem' := by
            intro a ha
            simp only [Set.mem_ofPred_eq] at *
            revert a
            decide }
      have : AddSubgroup.closure ({8, 6} : Set (ZMod 12)) ≤ E := by
        rw [AddSubgroup.closure_le]
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        change _ ∨ _
        rcases hx with rfl | rfl <;> decide
      intro x hx
      exact this hx
    · intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      have m : ∀ n : ℕ, n • (2 : ZMod 12) ∈ AddSubgroup.closure ({8, 6} : Set (ZMod 12)) :=
        fun n => nsmul_mem h2 n
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact zero_mem _
      · exact h2
      · exact (show (2 : ℕ) • (2 : ZMod 12) = 4 by decide) ▸ m 2
      · exact h6
      · exact h8
      · exact (show (5 : ℕ) • (2 : ZMod 12) = 10 by decide) ▸ m 5
  · rw [ncl_S4]; rfl
  · rw [ncl_D4]; rfl

/-! ## Stages -/

/-- One stage for the rules of subgroups, written additively. -/
def addStep {G : Type*} [AddGroup G] (A : Set G) : Set G :=
  A ∪ {x | x = 0 ∨ (∃ a ∈ A, x = -a) ∨ ∃ a ∈ A, ∃ b ∈ A, x = a + b}

/-- One stage on finite sets, additively. -/
def addStepF {G : Type*} [AddGroup G] [DecidableEq G] (A : Finset G) : Finset G :=
  A ∪ ({0} ∪ A.image (fun a => -a) ∪ Finset.image₂ (· + ·) A A)

/-- One stage on finite sets, multiplicatively. -/
def mulStepF {G : Type*} [Group G] [DecidableEq G] (A : Finset G) : Finset G :=
  A ∪ ({1} ∪ A.image (fun a => a⁻¹) ∪ Finset.image₂ (· * ·) A A)

theorem coe_addStepF {G : Type*} [AddGroup G] [DecidableEq G] (A : Finset G) :
    (addStepF A : Set G) = addStep (A : Set G) := by
  ext x
  simp only [addStepF, addStep, Finset.coe_union, Finset.coe_image, Finset.coe_image₂,
    Finset.coe_singleton, Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_image,
    Set.mem_image2, eq_comm (b := x)]
  simp only [or_assoc]

/-- The stages `A₀ = A`, `A_{n+1} = addStep A_n`. -/
def stages {G : Type*} [AddGroup G] (A : Set G) : ℕ → Set G
  | 0 => A
  | n + 1 => addStep (stages A n)

theorem stage_bound : ∀ n, ∀ x ∈ stages ({1} : Set ℤ) n, -2 ^ n ≤ x ∧ x ≤ 2 ^ n := by
  intro n
  induction n with
  | zero =>
    intro x hx
    have : x = 1 := hx
    subst this; norm_num
  | succ n ih =>
    intro x hx
    have p : (0 : ℤ) < 2 ^ n := by positivity
    rw [pow_succ]
    rcases hx with h | h | ⟨a, ha, rfl⟩ | ⟨a, ha, b, hb, rfl⟩
    · have := ih x h; omega
    · omega
    · have := ih a ha; omega
    · have := ih a ha; have := ih b hb; omega

theorem stage_pow : ∀ n, (2 ^ n : ℤ) ∈ stages ({1} : Set ℤ) n := by
  intro n
  induction n with
  | zero => simp [stages]
  | succ n ih =>
    exact Or.inr (Or.inr (Or.inr ⟨_, ih, _, ih, by ring⟩))

theorem stages_mono {m n : ℕ} (h : m ≤ n) :
    stages ({1} : Set ℤ) m ⊆ stages ({1} : Set ℤ) n := by
  induction h with
  | refl => exact Set.Subset.rfl
  | step _ ih => exact ih.trans Set.subset_union_left

theorem stages_int : (∀ n, stages ({1} : Set ℤ) n ⊆ Set.Icc (-2 ^ n) (2 ^ n)) ∧
    (∀ n, (2 ^ n : ℤ) ∈ stages ({1} : Set ℤ) n) ∧
    (∀ n, (stages ({1} : Set ℤ) n).Finite) ∧
    (AddSubgroup.closure ({1} : Set ℤ) : Set ℤ) = Set.univ ∧
    (∀ n, stages ({1} : Set ℤ) n ≠ Set.univ) ∧
    (⋃ n, stages ({1} : Set ℤ) n) = Set.univ := by
  have hb : ∀ n, stages ({1} : Set ℤ) n ⊆ Set.Icc (-2 ^ n) (2 ^ n) :=
    fun n x hx => stage_bound n x hx
  have hfin : ∀ n, (stages ({1} : Set ℤ) n).Finite := fun n => (Set.finite_Icc _ _).subset (hb n)
  have h1 : (AddSubgroup.closure ({1} : Set ℤ) : Set ℤ) = Set.univ := by
    refine Set.eq_univ_of_forall fun x => ?_
    have : x • (1 : ℤ) ∈ AddSubgroup.closure ({1} : Set ℤ) :=
      zsmul_mem (AddSubgroup.subset_closure rfl) x
    simp
  refine ⟨hb, stage_pow, hfin, h1, fun n h => Set.infinite_univ (h ▸ hfin n), ?_⟩
  refine Set.eq_univ_of_forall fun x => ?_
  let U : AddSubgroup ℤ :=
    { carrier := ⋃ n, stages ({1} : Set ℤ) n
      zero_mem' := Set.mem_iUnion.2 ⟨1, Or.inr (Or.inl rfl)⟩
      add_mem' := by
        intro a b ha hb
        obtain ⟨m, hm⟩ := Set.mem_iUnion.1 ha
        obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hb
        exact Set.mem_iUnion.2 ⟨max m n + 1, Or.inr (Or.inr (Or.inr
          ⟨a, stages_mono (le_max_left _ _) hm, b, stages_mono (le_max_right _ _) hn, rfl⟩))⟩
      neg_mem' := by
        intro a ha
        obtain ⟨m, hm⟩ := Set.mem_iUnion.1 ha
        exact Set.mem_iUnion.2 ⟨m + 1, Or.inr (Or.inr (Or.inl ⟨a, hm, rfl⟩))⟩ }
  have : AddSubgroup.closure ({1} : Set ℤ) ≤ U := by
    rw [AddSubgroup.closure_le]
    rintro y rfl
    exact Set.mem_iUnion.2 ⟨0, rfl⟩
  exact this (show x ∈ (AddSubgroup.closure ({1} : Set ℤ) : Set ℤ) by rw [h1]; trivial)

set_option maxRecDepth 20000 in
/-- `x.grp.order.closure-operator.03.solution` -/
theorem closure_03 :
    (∀ A : Finset (ZMod 12), (addStepF A : Set (ZMod 12)) = addStep (A : Set (ZMod 12))) ∧
    (addStepF ({8} : Finset (ZMod 12)) = {0, 4, 8} ∧
      addStepF ({0, 4, 8} : Finset (ZMod 12)) = {0, 4, 8}) ∧
    (addStepF ({1} : Finset (ZMod 12)) = {0, 1, 2, 11} ∧
      addStepF ({0, 1, 2, 11} : Finset (ZMod 12)) = {0, 1, 2, 3, 4, 10, 11} ∧
      addStepF ({0, 1, 2, 3, 4, 10, 11} : Finset (ZMod 12)) = Finset.univ ∧
      ({0, 1, 2, 3, 4, 10, 11} : Finset (ZMod 12)) ≠ Finset.univ ∧
      addStepF (Finset.univ : Finset (ZMod 12)) = Finset.univ) ∧
    (mulStepF ({Equiv.swap 0 1, Equiv.swap 0 1 * Equiv.swap 1 2} : Finset (Equiv.Perm (Fin 3)))
        = Finset.univ ∧
      ({Equiv.swap 0 1, Equiv.swap 0 1 * Equiv.swap 1 2} : Finset (Equiv.Perm (Fin 3)))
        ≠ Finset.univ ∧
      mulStepF (Finset.univ : Finset (Equiv.Perm (Fin 3))) = Finset.univ) ∧
    ((∀ n, stages ({1} : Set ℤ) n ⊆ Set.Icc (-2 ^ n) (2 ^ n)) ∧
      (∀ n, (2 ^ n : ℤ) ∈ stages ({1} : Set ℤ) n) ∧
      (∀ n, (stages ({1} : Set ℤ) n).Finite) ∧
      (AddSubgroup.closure ({1} : Set ℤ) : Set ℤ) = Set.univ ∧
      (∀ n, stages ({1} : Set ℤ) n ≠ Set.univ) ∧
      (⋃ n, stages ({1} : Set ℤ) n) = Set.univ) :=
  ⟨coe_addStepF, by decide, by decide, by decide, stages_int⟩

/-! ## Smallest cosets and relations -/

/-- One stage for the rule of transitivity. -/
def transStep (R : Finset (Fin 3 × Fin 3)) : Finset (Fin 3 × Fin 3) :=
  R ∪ Finset.univ.filter fun p => ∃ y, (p.1, y) ∈ R ∧ (y, p.2) ∈ R

/-- The given pairs of part (c), with `1, …, 6` written as `0, …, 5`. -/
def pairs (x y : Fin 6) : Prop := (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) ∨ (x = 3 ∧ y = 4)

theorem pairs_eqv (x y : Fin 6) :
    Relation.EqvGen pairs x y ↔ (![0, 0, 0, 1, 1, 2] : Fin 6 → ℕ) x = ![0, 0, 0, 1, 1, 2] y := by
  constructor
  · intro h
    induction h with
    | rel a b h => rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ i j => exact i.trans j
  · intro h
    have h01 : Relation.EqvGen pairs 0 1 := .rel _ _ (Or.inl ⟨rfl, rfl⟩)
    have h12 : Relation.EqvGen pairs 1 2 := .rel _ _ (Or.inr (Or.inl ⟨rfl, rfl⟩))
    have h34 : Relation.EqvGen pairs 3 4 := .rel _ _ (Or.inr (Or.inr ⟨rfl, rfl⟩))
    have base : ∀ z : Fin 6, Relation.EqvGen pairs (![0, 0, 0, 3, 3, 5] z) z := by
      intro z
      fin_cases z
      · exact .refl _
      · exact h01
      · exact .trans _ _ _ h01 h12
      · exact .refl _
      · exact h34
      · exact .refl _
    have e : (![0, 0, 0, 3, 3, 5] : Fin 6 → Fin 6) x = ![0, 0, 0, 3, 3, 5] y := by
      revert h
      revert x y
      decide
    exact .trans _ _ _ (.symm _ _ (base x)) (e ▸ base y)

/-- `x.grp.order.closure-operator.04.solution` -/
theorem closure_04 :
    (let T : Set (Equiv.Perm (Fin 3)) := {(Equiv.swap 0 1 : Equiv.Perm (Fin 3)), Equiv.swap 0 2, Equiv.swap 1 2};
      (∃ H : Subgroup (Equiv.Perm (Fin 3)), H = alternatingGroup (Fin 3) ∧
          T = (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) • (H : Set (Equiv.Perm (Fin 3)))) ∧
      ∀ (g : Equiv.Perm (Fin 3)) (H : Subgroup (Equiv.Perm (Fin 3))),
        (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) ∈ g • (H : Set (Equiv.Perm (Fin 3))) →
        (Equiv.swap 0 2 : Equiv.Perm (Fin 3)) ∈ g • (H : Set (Equiv.Perm (Fin 3))) →
        T ⊆ g • (H : Set (Equiv.Perm (Fin 3)))) ∧
    (let T : Set ℤ := {x | (4 : ℤ) ∣ x - 3};
      T = (3 : ℤ) +ᵥ (AddSubgroup.zmultiples (4 : ℤ) : Set ℤ) ∧ 3 ∈ T ∧ 7 ∈ T ∧ 15 ∈ T ∧
      ∀ (g : ℤ) (H : AddSubgroup ℤ), 3 ∈ g +ᵥ (H : Set ℤ) → 7 ∈ g +ᵥ (H : Set ℤ) →
        15 ∈ g +ᵥ (H : Set ℤ) → T ⊆ g +ᵥ (H : Set ℤ)) ∧
    ((∀ x y : Fin 6, Relation.EqvGen pairs x y ↔
        (![0, 0, 0, 1, 1, 2] : Fin 6 → ℕ) x = ![0, 0, 0, 1, 1, 2] y) ∧
      Nat.card {p : Fin 6 × Fin 6 // Relation.EqvGen pairs p.1 p.2} = 14) ∧
    ((∀ S : Fin 3 → Fin 3 → Prop, (∀ a b c, S a b → S b c → S a c) → S 0 1 → S 1 2 → S 2 0 → ∀ x y, S x y) ∧
      (let R : Fin 3 → Fin 3 → Prop := fun x y =>
          (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) ∨ (x = 0 ∧ y = 2);
        (∀ a b c, R a b → R b c → R a c) ∧ R 0 1 ∧ R 1 2 ∧
        ∀ S : Fin 3 → Fin 3 → Prop, (∀ a b c, S a b → S b c → S a c) → S 0 1 → S 1 2 → ∀ x y, R x y → S x y) ∧
      transStep {(0, 1), (1, 2), (2, 0)} = {(0, 1), (1, 2), (2, 0), (0, 2), (1, 0), (2, 1)} ∧
      transStep (transStep {(0, 1), (1, 2), (2, 0)}) = Finset.univ ∧
      transStep {(0, 1), (1, 2)} = {(0, 1), (1, 2), (0, 2)} ∧
      transStep {(0, 1), (1, 2), (0, 2)} = {(0, 1), (1, 2), (0, 2)}) := by
  refine ⟨⟨⟨_, rfl, ?_⟩, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨pairs_eqv, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · have key : ∀ x : Equiv.Perm (Fin 3), (x = Equiv.swap 0 1 ∨ x = Equiv.swap 0 2 ∨
        x = Equiv.swap 1 2) ↔ Equiv.Perm.sign ((Equiv.swap 0 1)⁻¹ * x) = 1 := by decide
    ext x
    rw [Set.mem_smul_set_iff_inv_smul_mem, SetLike.mem_coe, Equiv.Perm.mem_alternatingGroup]
    exact key x
  · intro g H ha hb
    rw [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul, SetLike.mem_coe] at ha hb
    have hab : (Equiv.swap 0 1 : Equiv.Perm (Fin 3))⁻¹ * Equiv.swap 0 2 ∈ H := by
      have := mul_mem (inv_mem ha) hb
      simpa [mul_assoc] using this
    have hc : g⁻¹ * (Equiv.swap 1 2 : Equiv.Perm (Fin 3)) ∈ H := by
      have e : (Equiv.swap 1 2 : Equiv.Perm (Fin 3)) = Equiv.swap 0 1 *
          (((Equiv.swap 0 1 : Equiv.Perm (Fin 3))⁻¹ * Equiv.swap 0 2) *
           ((Equiv.swap 0 1 : Equiv.Perm (Fin 3))⁻¹ * Equiv.swap 0 2)) := by decide
      rw [e, ← mul_assoc]
      exact mul_mem ha (mul_mem hab hab)
    intro x hx
    rw [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul, SetLike.mem_coe]
    rcases hx with rfl | rfl | rfl
    exacts [ha, hb, hc]
  · ext x
    rw [Set.mem_vadd_set_iff_neg_vadd_mem, SetLike.mem_coe, Int.mem_zmultiples_iff, vadd_eq_add,
      neg_add_eq_sub]
    rfl
  · show (4 : ℤ) ∣ 3 - 3
    norm_num
  · show (4 : ℤ) ∣ 7 - 3
    norm_num
  · show (4 : ℤ) ∣ 15 - 3
    norm_num
  · intro g H h3 h7 _ x hx
    rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, SetLike.mem_coe] at h3 h7 ⊢
    have h4 : (4 : ℤ) ∈ H := by
      have := sub_mem h7 h3
      have e : -g + 7 - (-g + 3) = (4 : ℤ) := by ring
      rwa [e] at this
    obtain ⟨k, hk⟩ := hx
    have e : -g + x = (-g + 3) + k • (4 : ℤ) := by rw [smul_eq_mul]; omega
    rw [e]
    exact add_mem h3 (zsmul_mem h4 k)
  · classical
    have e : Nat.card {p : Fin 6 × Fin 6 // Relation.EqvGen pairs p.1 p.2} =
        Nat.card {p : Fin 6 × Fin 6 //
          (![0, 0, 0, 1, 1, 2] : Fin 6 → ℕ) p.1 = ![0, 0, 0, 1, 1, 2] p.2} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun p => pairs_eqv p.1 p.2)
    rw [e, Nat.card_eq_fintype_card]
    decide
  · intro S t h01 h12 h20 x y
    have h02 := t _ _ _ h01 h12
    have h10 := t _ _ _ h12 h20
    have h21 := t _ _ _ h20 h01
    have h00 := t _ _ _ h01 h10
    have h11 := t _ _ _ h10 h01
    have h22 := t _ _ _ h20 h02
    fin_cases x <;> fin_cases y <;> assumption
  · refine ⟨?_, by simp, by simp, ?_⟩
    · intro x y z
      revert x y z
      decide
    · intro S t h01 h12 x y h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [h01, h12, t _ _ _ h01 h12]
  · decide

/-! ## Which maps are closure operators -/

/-- (C1), (C2), (C3). -/
def IsClosureOp {α : Type*} [Preorder α] (c : α → α) : Prop :=
  (∀ x, x ≤ c x) ∧ Monotone c ∧ ∀ x, c (c x) = c x

theorem square_mono (G : Type*) [Group G] : Monotone fun A : Set G => A * A :=
  fun _ _ h => Set.mul_subset_mul h h

theorem square_iff (G : Type*) [Group G] :
    IsClosureOp (fun A : Set G => A * A) ↔ Subsingleton G := by
  constructor
  · intro h
    refine subsingleton_of_forall_eq 1 fun g => ?_
    have := h.1 {g} (Set.mem_singleton g)
    simp only [Set.singleton_mul_singleton, Set.mem_singleton_iff] at this
    exact mul_left_cancel (a := g) (by rw [mul_one]; exact this.symm)
  · intro _
    have e : ∀ A : Set G, A * A = A := by
      intro A
      ext x
      constructor
      · rintro ⟨a, ha, b, _, rfl⟩
        show a * b ∈ A
        rwa [Subsingleton.elim (a * b) a]
      · intro hx
        exact ⟨x, hx, x, hx, Subsingleton.elim _ _⟩
    exact ⟨fun A => (e A).ge, square_mono G, fun A => by simp only [e]⟩

theorem square_C2 : ∀ A : Set (Multiplicative (ZMod 2)), (A * A) * (A * A) = A * A := by
  classical
  intro A
  have key : ∀ B : Finset (Multiplicative (ZMod 2)), (B * B) * (B * B) = B * B := by decide
  have := congrArg (fun s : Finset (Multiplicative (ZMod 2)) => (s : Set (Multiplicative (ZMod 2))))
    (key A.toFinite.toFinset)
  simpa only [Finset.coe_mul, Set.Finite.coe_toFinset] using this

theorem square_fails :
    (¬ ({Multiplicative.ofAdd 1} : Set (Multiplicative (ZMod 2))) ⊆
        {Multiplicative.ofAdd 1} * {Multiplicative.ofAdd 1}) ∧
    (let A : Set (Multiplicative (ZMod 3)) := {Multiplicative.ofAdd 1};
      (A * A) * (A * A) ≠ A * A) := by
  refine ⟨?_, ?_⟩
  · rw [Set.singleton_mul_singleton, Set.singleton_subset_iff, Set.mem_singleton_iff]
    decide
  · simp only [Set.singleton_mul_singleton, ne_eq, Set.singleton_eq_singleton_iff]
    decide

theorem conj_union (G : Type*) [Group G] :
    IsClosureOp (fun A : Set G => ⋃ g : G, (fun a => g * a * g⁻¹) '' A) := by
  have c1 : ∀ A : Set G, A ⊆ ⋃ g : G, (fun a => g * a * g⁻¹) '' A := fun A x hx =>
    Set.mem_iUnion.2 ⟨1, x, hx, by simp⟩
  have c2 : Monotone fun A : Set G => ⋃ g : G, (fun a => g * a * g⁻¹) '' A :=
    fun A B h => Set.iUnion_mono fun _ => Set.image_mono h
  refine ⟨c1, c2, fun A => Set.Subset.antisymm ?_ (c1 _)⟩
  intro x hx
  obtain ⟨g, y, hy, rfl⟩ := Set.mem_iUnion.1 hx
  obtain ⟨h, a, ha, rfl⟩ := Set.mem_iUnion.1 hy
  exact Set.mem_iUnion.2 ⟨g * h, a, ha, by simp [mul_assoc]⟩

theorem centralizer_iff (G : Type*) [Group G] :
    IsClosureOp (fun A : Set G => Set.centralizer A) ↔ ∀ a b : G, a * b = b * a := by
  constructor
  · intro h a b
    exact h.1 Set.univ (Set.mem_univ b) a (Set.mem_univ a)
  · intro h
    have e : ∀ A : Set G, Set.centralizer A = Set.univ := fun A =>
      Set.eq_univ_of_forall fun x a _ => h a x
    refine ⟨fun A => ?_, fun A B _ => ?_, fun A => ?_⟩
    · simp only [e]; exact Set.subset_univ A
    · simp only [e]; exact le_rfl
    · simp only [e]

theorem centralizer_S3 :
    let C : Set (Equiv.Perm (Fin 3)) → Set (Equiv.Perm (Fin 3)) := fun A => Set.centralizer A;
    C Set.univ = {1} ∧ ¬ Set.univ ⊆ C Set.univ ∧
    ((∅ : Set (Equiv.Perm (Fin 3))) ⊆ Set.univ ∧ C ∅ = Set.univ ∧ ¬ C ∅ ⊆ C Set.univ) ∧
    C (C Set.univ) = Set.univ ∧ C (C Set.univ) ≠ C Set.univ := by
  intro C
  have h1 : C Set.univ = {1} := by
    ext x
    simp only [C, Set.mem_centralizer_iff, Set.mem_univ, true_implies, Set.mem_singleton_iff]
    revert x
    decide
  have h2 : ¬ (Set.univ : Set (Equiv.Perm (Fin 3))) ⊆ {1} := by
    intro h
    have := h (Set.mem_univ (Equiv.swap 0 1))
    rw [Set.mem_singleton_iff] at this
    revert this
    decide
  have h3 : C ∅ = Set.univ := Set.centralizer_empty
  have h4 : C {1} = Set.univ := Set.eq_univ_of_forall fun x a ha => by
    have : a = 1 := ha
    subst this; simp
  refine ⟨h1, h1 ▸ h2, ⟨Set.empty_subset _, h3, ?_⟩, ?_, ?_⟩
  · rw [h3, h1]; exact h2
  · rw [h1, h4]
  · rw [h1, h4]
    exact fun h => h2 h.subset

theorem double_centralizer (G : Type*) [Group G] :
    IsClosureOp (fun A : Set G => Set.centralizer (Set.centralizer A)) := by
  refine ⟨fun A => Set.subset_centralizer_centralizer,
    fun A B h => Set.centralizer_subset (Set.centralizer_subset h), fun A => ?_⟩
  simp only [Set.centralizer_centralizer_centralizer]

theorem join_normal (G : Type*) [Group G] (N : Subgroup G) [N.Normal] :
    IsClosureOp (fun H : Subgroup G => H ⊔ N) ∧
    (∀ H : Subgroup G, ((H ⊔ N : Subgroup G) : Set G) = (H : Set G) * (N : Set G)) ∧
    ∀ H : Subgroup G, H ⊔ N = H ↔ N ≤ H := by
  refine ⟨⟨fun H => le_sup_left, fun H K h => sup_le_sup_right h N, fun H => ?_⟩,
    fun H => Subgroup.mul_normal H N, fun H => sup_eq_left⟩
  show H ⊔ N ⊔ N = H ⊔ N
  rw [sup_assoc, sup_idem]

theorem core_props (G : Type*) [Group G] :
    Monotone (fun H : Subgroup G => H.normalCore) ∧
    (∀ H : Subgroup G, H.normalCore.normalCore = H.normalCore) ∧
    (∀ H : Subgroup G, H.normalCore ≤ H) ∧
    (IsClosureOp (fun H : Subgroup G => H.normalCore) ↔ ∀ H : Subgroup G, H.Normal) ∧
    ((∀ H : Subgroup G, H.Normal) → ∀ H : Subgroup G, H.normalCore = H) := by
  have m : Monotone (fun H : Subgroup G => H.normalCore) := fun _ _ h => Subgroup.normalCore_mono h
  have i : ∀ H : Subgroup G, H.normalCore.normalCore = H.normalCore := fun H =>
    le_antisymm (Subgroup.normalCore_le _) (Subgroup.normal_le_normalCore.2 le_rfl)
  have id' : (∀ H : Subgroup G, H.Normal) → ∀ H : Subgroup G, H.normalCore = H := fun h H => by
    have := h H
    exact le_antisymm (Subgroup.normalCore_le _) (Subgroup.normal_le_normalCore.2 le_rfl)
  refine ⟨m, i, Subgroup.normalCore_le, ⟨fun h H => ?_, fun h => ?_⟩, id'⟩
  · have e : H.normalCore = H := le_antisymm (Subgroup.normalCore_le _) (h.1 H)
    rw [← e]
    exact Subgroup.normalCore_normal H
  · exact ⟨fun H => (id' h H).ge, m, i⟩

theorem core_S3 :
    ¬ Subgroup.zpowers (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) ≤
        (Subgroup.zpowers (Equiv.swap 0 1 : Equiv.Perm (Fin 3))).normalCore ∧
    (Subgroup.zpowers (Equiv.swap 0 1 : Equiv.Perm (Fin 3))).normalCore = ⊥ := by
  have key : (Subgroup.zpowers (Equiv.swap 0 1 : Equiv.Perm (Fin 3))).normalCore = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have h := hx (Equiv.swap 1 2)
    have h0 := hx 1
    rw [one_mul, inv_one, mul_one] at h0
    have mem : ∀ y ∈ Subgroup.zpowers (Equiv.swap 0 1 : Equiv.Perm (Fin 3)),
        y = 1 ∨ y = Equiv.swap 0 1 := by
      intro y hy
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hy
      have s2 : (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) ^ (2 : ℤ) = 1 := by
        rw [zpow_two]; exact Equiv.swap_mul_self 0 1
      rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · left; rw [← two_mul, zpow_mul, s2, one_zpow]
      · right; rw [zpow_add, zpow_mul, s2, one_zpow, one_mul, zpow_one]
    rw [Subgroup.mem_bot]
    rcases mem x h0 with rfl | rfl
    · rfl
    · have := mem _ h
      revert this
      decide
  refine ⟨fun h => ?_, key⟩
  rw [key, le_bot_iff, Subgroup.zpowers_eq_bot] at h
  revert h
  decide

theorem Q8_normal : ∀ H : Subgroup (QuaternionGroup 2), H.Normal := by
  intro H
  have key : ∀ g x : QuaternionGroup 2, g * x * g⁻¹ = x ∨ g * x * g⁻¹ = x⁻¹ := by decide
  refine ⟨fun x hx g => ?_⟩
  rcases key g x with h | h <;> rw [h]
  exacts [hx, inv_mem hx]

/-- `x.grp.order.closure-operator.05.solution` -/
theorem closure_05 :
    ((∀ (G : Type*) [Group G], Monotone fun A : Set G => A * A) ∧
      (¬ ({Multiplicative.ofAdd 1} : Set (Multiplicative (ZMod 2))) ⊆
        {Multiplicative.ofAdd 1} * {Multiplicative.ofAdd 1}) ∧
      (let A : Set (Multiplicative (ZMod 3)) := {Multiplicative.ofAdd 1};
        (A * A) * (A * A) ≠ A * A) ∧
      (∀ A : Set (Multiplicative (ZMod 2)), (A * A) * (A * A) = A * A) ∧
      (∀ (G : Type*) [Group G], IsClosureOp (fun A : Set G => A * A) ↔ Subsingleton G)) ∧
    (∀ (G : Type*) [Group G],
      IsClosureOp (fun A : Set G => ⋃ g : G, (fun a => g * a * g⁻¹) '' A)) ∧
    ((let C : Set (Equiv.Perm (Fin 3)) → Set (Equiv.Perm (Fin 3)) := fun A => Set.centralizer A;
        C Set.univ = {1} ∧ ¬ Set.univ ⊆ C Set.univ ∧
        ((∅ : Set (Equiv.Perm (Fin 3))) ⊆ Set.univ ∧ C ∅ = Set.univ ∧ ¬ C ∅ ⊆ C Set.univ) ∧
        C (C Set.univ) = Set.univ ∧ C (C Set.univ) ≠ C Set.univ) ∧
      (∀ (G : Type*) [Group G],
        IsClosureOp (fun A : Set G => Set.centralizer A) ↔ ∀ a b : G, a * b = b * a)) ∧
    (∀ (G : Type*) [Group G],
      IsClosureOp (fun A : Set G => Set.centralizer (Set.centralizer A))) ∧
    (∀ (G : Type*) [Group G] (N : Subgroup G) [N.Normal],
      IsClosureOp (fun H : Subgroup G => H ⊔ N) ∧
      (∀ H : Subgroup G, ((H ⊔ N : Subgroup G) : Set G) = (H : Set G) * (N : Set G)) ∧
      ∀ H : Subgroup G, H ⊔ N = H ↔ N ≤ H) ∧
    ((¬ Subgroup.zpowers (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) ≤
          (Subgroup.zpowers (Equiv.swap 0 1 : Equiv.Perm (Fin 3))).normalCore ∧
        (Subgroup.zpowers (Equiv.swap 0 1 : Equiv.Perm (Fin 3))).normalCore = ⊥) ∧
      (∀ (G : Type*) [Group G],
        Monotone (fun H : Subgroup G => H.normalCore) ∧
        (∀ H : Subgroup G, H.normalCore.normalCore = H.normalCore) ∧
        (∀ H : Subgroup G, H.normalCore ≤ H) ∧
        (IsClosureOp (fun H : Subgroup G => H.normalCore) ↔ ∀ H : Subgroup G, H.Normal) ∧
        ((∀ H : Subgroup G, H.Normal) → ∀ H : Subgroup G, H.normalCore = H)) ∧
      (∀ H : Subgroup (QuaternionGroup 2), H.Normal) ∧
      IsClosureOp (fun H : Subgroup (QuaternionGroup 2) => H.normalCore)) :=
  ⟨⟨fun G _ => square_mono G, square_fails.1, square_fails.2, square_C2, fun G _ => square_iff G⟩,
    fun G _ => conj_union G, ⟨centralizer_S3, fun G _ => centralizer_iff G⟩,
    fun G _ => double_centralizer G, fun G _ N _ => join_normal G N,
    core_S3, fun G _ => core_props G, Q8_normal, (core_props _).2.2.2.1.2 Q8_normal⟩

/-- `x.grp.order.closure-operator.06.solution` -/
theorem closure_06 (X : Type*) (c : Set X → Set X) :
    (IsClosureOp c ↔ ∀ A B : Set X, A ⊆ c B ↔ c A ⊆ c B) ∧
    (IsClosureOp c → ∀ A C : Set X, c C = C → (c A ⊆ C ↔ A ⊆ C)) := by
  refine ⟨?_, fun h A C hC => ⟨fun k => (h.1 A).trans k, fun k => hC ▸ h.2.1 k⟩⟩
  constructor
  · rintro ⟨h1, h2, h3⟩ A B
    refine ⟨fun h => ?_, fun h => (h1 A).trans h⟩
    have := h2 h
    rwa [h3] at this
  · intro h
    have c1 : ∀ A, A ⊆ c A := fun A => (h A A).2 Set.Subset.rfl
    refine ⟨c1, fun A B hab => (h A B).1 (hab.trans (c1 B)), fun A => ?_⟩
    exact Set.Subset.antisymm ((h (c A) A).1 Set.Subset.rfl) (c1 _)

/-! ## Counting closure operators -/

/-- A family of subsets that contains the whole set and the intersection of any two members. -/
def IsFamily {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  Finset.univ ∈ F ∧ ∀ A ∈ F, ∀ B ∈ F, A ∩ B ∈ F

instance {n : ℕ} (F : Finset (Finset (Fin n))) : Decidable (IsFamily F) := by
  unfold IsFamily; infer_instance

/-- The closure operator of a family. -/
def famCl {n : ℕ} (F : Finset (Finset (Fin n))) (S : Set (Fin n)) : Set (Fin n) :=
  {x | ∀ C ∈ F, S ⊆ (C : Set (Fin n)) → x ∈ C}

theorem least_member {n : ℕ} {F : Finset (Finset (Fin n))} (hF : IsFamily F) (S : Set (Fin n)) :
    ∃ D ∈ F, famCl F S = (D : Set (Fin n)) := by
  classical
  have inf_mem : ∀ G : Finset (Finset (Fin n)), G ⊆ F → G.inf id ∈ F := by
    intro G
    induction G using Finset.induction_on with
    | empty => intro _; simpa using hF.1
    | insert a G _ ih =>
      intro h
      rw [Finset.insert_subset_iff] at h
      rw [Finset.inf_insert]
      exact hF.2 _ h.1 _ (ih h.2)
  refine ⟨(F.filter fun C : Finset (Fin n) => S ⊆ (C : Set (Fin n))).inf id, inf_mem _ (Finset.filter_subset _ _), ?_⟩
  ext x
  rw [Finset.mem_coe, ← Finset.singleton_subset_iff]
  rw [Finset.le_inf_iff]
  simp [famCl]

theorem famCl_op {n : ℕ} {F : Finset (Finset (Fin n))} (_hF : IsFamily F) : IsClosureOp (famCl F) := by
  have c1 : ∀ S, S ⊆ famCl F S := fun S x hx C _ h => h hx
  refine ⟨c1, fun S T h x hx C hC k => hx C hC (h.trans k), fun S => ?_⟩
  refine Set.Subset.antisymm (fun x hx C hC k => hx C hC fun y hy => hy C hC k) (c1 _)

open Classical in
noncomputable def closureEquiv (n : ℕ) :
    {c : Set (Fin n) → Set (Fin n) // IsClosureOp c} ≃
      {F : Finset (Finset (Fin n)) // IsFamily F} where
  toFun c := ⟨Finset.univ.filter fun C => c.1 (C : Set (Fin n)) = C, by
    obtain ⟨h1, h2, h3⟩ := c.2
    refine ⟨?_, fun A hA B hB => ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, Set.Subset.antisymm ?_ (h1 _)⟩
      rw [Finset.coe_univ]; exact Set.subset_univ _
    · rw [Finset.mem_filter] at hA hB ⊢
      refine ⟨Finset.mem_univ _, Set.Subset.antisymm ?_ (h1 _)⟩
      rw [Finset.coe_inter]
      refine Set.subset_inter ?_ ?_
      · exact (h2 Set.inter_subset_left).trans hA.2.le
      · exact (h2 Set.inter_subset_right).trans hB.2.le⟩
  invFun F := ⟨famCl F.1, famCl_op F.2⟩
  left_inv c := by
    obtain ⟨h1, h2, h3⟩ := c.2
    apply Subtype.ext
    funext S
    apply Set.Subset.antisymm
    · intro x hx
      have := hx (c.1 S).toFinite.toFinset (by simp [h3]) (by simpa using h1 S)
      simpa using this
    · intro x hx C hC hS
      rw [Finset.mem_filter] at hC
      have := h2 hS hx
      rw [hC.2] at this
      exact this
  right_inv F := by
    apply Subtype.ext
    ext D
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      obtain ⟨E, hE, e⟩ := least_member F.2 (D : Set (Fin n))
      rw [h] at e
      rwa [Finset.coe_injective e]
    · intro h
      exact Set.Subset.antisymm (fun x hx => hx D h Set.Subset.rfl) ((famCl_op F.2).1 _)

theorem count_eq (n : ℕ) : Nat.card {c : Set (Fin n) → Set (Fin n) // IsClosureOp c} =
    (Finset.univ.filter fun F : Finset (Finset (Fin n)) => IsFamily F).card := by
  rw [Nat.card_congr (closureEquiv n), Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- The number of families on three elements with `d` members of size two. -/
def byTwo (d : ℕ) : ℕ :=
  (Finset.univ.filter fun F : Finset (Finset (Fin 3)) =>
    IsFamily F ∧ (F.filter fun A => A.card = 2).card = d).card

theorem fam1 : (Finset.univ.filter fun F : Finset (Finset (Fin 1)) => IsFamily F).card = 2 := by
  decide +kernel

theorem fam2 : (Finset.univ.filter fun F : Finset (Finset (Fin 2)) => IsFamily F).card = 7 := by
  decide +kernel

theorem fam3 : (Finset.univ.filter fun F : Finset (Finset (Fin 3)) => IsFamily F).card = 61 := by
  decide +kernel

theorem fam_split : byTwo 0 = 12 ∧ byTwo 1 = 33 ∧ byTwo 2 = 15 ∧ byTwo 3 = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- `x.grp.order.closure-operator.07.solution` -/
theorem closure_07 :
    Nat.card {c : Set (Fin 1) → Set (Fin 1) // IsClosureOp c} = 2 ∧
    Nat.card {c : Set (Fin 2) → Set (Fin 2) // IsClosureOp c} = 7 ∧
    Nat.card {c : Set (Fin 3) → Set (Fin 3) // IsClosureOp c} = 61 ∧
    (byTwo 0 = 12 ∧ byTwo 1 = 33 ∧ byTwo 2 = 15 ∧ byTwo 3 = 1) :=
  ⟨by rw [count_eq, fam1], by rw [count_eq, fam2], by rw [count_eq, fam3], fam_split⟩

end Arche.Lessons.Sol.L2.B13

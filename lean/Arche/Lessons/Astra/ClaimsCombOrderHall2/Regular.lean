import Mathlib

namespace Arche.Lessons.Astra.ClaimsCombOrderHall2.Regular

open Finset Function

private theorem matching {W M : Type*} [Fintype W] [Fintype M]
    (r : W → M → Prop) [DecidableRel r] (d : ℕ) (hd : 0 < d)
    (left : ∀ w, d ≤ #{m | r w m}) (right : ∀ m, #{w | r w m} ≤ d) :
    ∃ f : W → M, Injective f ∧ ∀ w, r w (f w) := by
  apply (Fintype.all_card_le_filter_rel_iff_exists_injective r).mp
  intro s
  apply Nat.le_of_mul_le_mul_right _ hd
  refine card_mul_le_card_mul r (fun w hw => (left w).trans ?_)
    (fun m _ => le_trans ?_ (right m))
  · apply card_le_card
    intro m hm
    exact mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_univ _, w, hw, (mem_filter.mp hm).2⟩, (mem_filter.mp hm).2⟩
  · apply card_le_card
    exact fun w hw => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2⟩

theorem dance {W M : Type*} [Fintype W] [Fintype M] (r : W → M → Prop) [DecidableRel r]
    (hw : ∀ w, #{m | r w m} = 3) (hm : ∀ m, #{w | r w m} = 3) :
    ∃ f : W → M, Injective f ∧ ∀ w, r w (f w) :=
  matching r 3 (by decide) (fun w => (hw w).ge) (fun m => (hm m).le)

abbrev Layer (α : Type*) (k : ℕ) := {s : Finset α // s.card = k}

theorem larger {α : Type*} [Fintype α] (k : ℕ) (h : 2*k < Fintype.card α) :
    ∃ f : Layer α k → Layer α (k+1), Injective f ∧ ∀ s, s.val ⊆ (f s).val := by
  classical
  refine matching (fun (s : Layer α k) (t : Layer α (k+1)) => s.val ⊆ t.val) (k+1) (by omega) ?_ ?_
  · intro s
    have hc : k+1 ≤ #(s.valᶜ : Finset α) := by rw [card_compl, s.property]; omega
    refine hc.trans (card_le_card_of_injective (f := fun x => ⟨⟨insert x.val s.val, ?_⟩, ?_⟩) ?_)
    · exact (card_insert_of_notMem (mem_compl.mp x.property)).trans (congrArg Nat.succ s.property)
    · exact mem_filter.mpr ⟨mem_univ _, subset_insert _ _⟩
    · intro x y he
      exact Subtype.ext (s.val.insert_inj_on' x.property y.property
        (congrArg (fun z => z.val.val) he))
  · intro t
    have hc : #(t.val.powersetCard k) = k+1 := by
      rw [card_powersetCard, t.property, Nat.choose_succ_self_right]
    refine le_trans (card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn) hc.le
    exact fun s hs => mem_powersetCard.mpr ⟨(mem_filter.mp hs).2, s.property⟩

theorem missing {A B : Type*} [Fintype A] [DecidableEq A] [DecidableEq B]
    (N : A → Finset B) (d : ℕ) (h : ∀ s : Finset A, s.card - d ≤ (s.biUnion N).card) :
    ∃ s : Finset A, (univ \ s).card ≤ d ∧
      ∃ f : s → B, Injective f ∧ ∀ a : s, f a ∈ N a := by
  classical
  let T (a : A) := (N a).disjSum (univ : Finset (Fin d))
  have hall : ∀ s : Finset A, s.card ≤ (s.biUnion T).card := by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    have he : s.biUnion T = (s.biUnion N).disjSum (univ : Finset (Fin d)) := by
      ext z
      cases z with
      | inl b => simp [T]
      | inr i => simp [T, show ∃ a, a ∈ s from ⟨x, hx⟩]
    rw [he, card_disjSum, card_univ, Fintype.card_fin]
    have := h s
    omega
  obtain ⟨f, hf, hm⟩ := (all_card_le_biUnion_card_iff_exists_injective T).mp hall
  let s := univ.filter (fun a => ∃ b, f a = Sum.inl b)
  refine ⟨s, ?_, ?_⟩
  · have right (a : ↥(univ \ s)) : ∃ i, f a = Sum.inr i := by
      cases e : f a with
      | inl b => exact False.elim ((mem_sdiff.mp a.property).2
          (mem_filter.mpr ⟨mem_univ _, b, e⟩))
      | inr i => exact ⟨i, rfl⟩
    choose g hg using right
    have inj : Injective g := fun a b he => Subtype.ext (hf (by rw [hg, hg, he]))
    simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective g inj
  · have left (a : s) : ∃ b, f a = Sum.inl b := (mem_filter.mp a.property).2
    choose g hg using left
    refine ⟨g, fun a b he => Subtype.ext (hf (by rw [hg, hg, he])), ?_⟩
    intro a
    have hh := hm a
    rw [hg] at hh
    exact inl_mem_disjSum.mp hh

theorem cosets {G : Type*} [Group G] [Finite G] (H : Subgroup G) :
    ∃ f : (G ⧸ H) ≃ Quotient (QuotientGroup.rightRel H), ∀ x, ∃ g : G,
      QuotientGroup.mk g = x ∧ Quotient.mk (QuotientGroup.rightRel H) g = f x := by
  classical
  let := Fintype.ofFinite (G ⧸ H)
  let r (x y : G ⧸ H) := ∃ g : G, QuotientGroup.mk g = x ∧ QuotientGroup.mk g⁻¹ = y
  have hall : ∀ s : Finset (G ⧸ H), #s ≤ #{y | ∃ x ∈ s, r x y} := by
    intro s
    let t := univ.filter (fun y => ∃ x ∈ s, r x y)
    let pre (u : Finset (G ⧸ H)) : Set G := QuotientGroup.mk ⁻¹' (u : Set (G ⧸ H))
    have cnt (u : Finset (G ⧸ H)) : Nat.card (pre u) = Nat.card H * #u := by
      rw [Nat.card_congr (QuotientGroup.preimageMkEquivSubgroupProdSet H (u : Set (G ⧸ H))),
        Nat.card_prod, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    let i : pre s → pre t := fun g => ⟨g.val⁻¹,
      mem_filter.mpr ⟨mem_univ _, QuotientGroup.mk g.val, g.property, g.val, rfl, rfl⟩⟩
    have hi : Injective i := fun _ _ he => Subtype.ext (inv_injective (congrArg Subtype.val he))
    have h := Nat.card_le_card_of_injective i hi
    rw [cnt, cnt] at h
    exact Nat.le_of_mul_le_mul_left h Nat.card_pos
  obtain ⟨f, hf, hr⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective r).mp hall
  let e := QuotientGroup.quotientRightRelEquivQuotientLeftRel H
  refine ⟨(Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)).trans e.symm, ?_⟩
  intro x
  obtain ⟨g, hg, hg'⟩ := hr x
  refine ⟨g, hg, ?_⟩
  exact e.eq_symm_apply.mpr hg'

theorem table {G α : Type*} [Group G] [Finite G] (H : Subgroup G)
    [Fintype α] (hα : Fintype.card α = 7) :
    (∃ f : (G ⧸ H) ≃ Quotient (QuotientGroup.rightRel H), ∀ x, ∃ g : G,
      QuotientGroup.mk g = x ∧ Quotient.mk (QuotientGroup.rightRel H) g = f x) ∧
    (∃ f : Layer α 3 → Layer α 4, Injective f ∧ ∀ s, s.val ⊆ (f s).val) :=
  ⟨cosets H, larger 3 (by omega)⟩

theorem problems {A B α : Type*} [Fintype A] [DecidableEq A] [DecidableEq B]
    (N : A → Finset B) (d : ℕ) (h : ∀ s : Finset A, s.card - d ≤ (s.biUnion N).card)
    [Fintype α] (k : ℕ) (hk : 2*k < Fintype.card α) :
    (∃ s : Finset A, (univ \ s).card ≤ d ∧
      ∃ f : s → B, Injective f ∧ ∀ a : s, f a ∈ N a) ∧
    (∃ f : Layer α k → Layer α (k+1), Injective f ∧ ∀ s, s.val ⊆ (f s).val) :=
  ⟨missing N d h, larger k hk⟩

end Arche.Lessons.Astra.ClaimsCombOrderHall2.Regular

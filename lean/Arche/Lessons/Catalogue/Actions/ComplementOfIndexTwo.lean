import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

/-! When the elements outside a subgroup of index `2` form one conjugacy class: two proofs. -/

namespace Arche.Lessons.Catalogue.Actions.ComplementOfIndexTwo

variable {G : Type*} [Group G] {H : Subgroup G}

/-- The class `{g a g⁻¹}` of `a`. -/
def cl (a : G) : Set G := {z | ∃ g : G, g * a * g⁻¹ = z}

/-- Condition (i): the centraliser of every `h ≠ e` in `H` lies in `H`. -/
def CentralisersInside (H : Subgroup G) : Prop :=
  ∀ h ∈ H, h ≠ 1 → Subgroup.centralizer {h} ≤ H

/-- Condition (ii): the complement of `H` is a single conjugacy class of `G`. -/
def ComplementOneClass (H : Subgroup G) : Prop := ∃ a : G, (H : Set G)ᶜ = cl a

theorem mem_centraliser {a g : G} : g ∈ Subgroup.centralizer {a} ↔ g * a = a * g := by
  rw [Subgroup.mem_centralizer_iff]
  exact ⟨fun h => (h a rfl).symm, fun h b hb => by rw [Set.mem_singleton_iff.mp hb]; exact h.symm⟩

/-- Every conjugate of an element outside the normal subgroup `H` is outside `H`. -/
theorem conjugate_outside (hH : H.index = 2) {a : G} (ha : a ∉ H) (g : G) : g * a * g⁻¹ ∉ H := by
  have := Subgroup.normal_of_index_eq_two hH
  intro h
  apply ha
  simpa [mul_assoc] using this.conj_mem _ h g⁻¹

theorem exists_outside (hH : H.index = 2) : ∃ a, a ∉ H := by
  by_contra h
  push Not at h
  rw [(Subgroup.eq_top_iff' H).mpr h, Subgroup.index_top] at hH
  omega

/-- The complement of `H` has as many elements as `H`. -/
theorem card_complement [Finite G] (hH : H.index = 2) :
    ((H : Set G)ᶜ).ncard = Nat.card H := by
  have h1 := Set.ncard_add_ncard_compl (H : Set G)
  have h2 := H.card_mul_index
  have h3 : (H : Set G).ncard = Nat.card H := (Nat.card_coe_set_eq _).symm
  rw [hH] at h2
  omega

/-- `|cl(a)| |C_G(a)| = |G|`. -/
theorem card_class (a : G) : (cl a).ncard * Nat.card (Subgroup.centralizer {a}) = Nat.card G := by
  have : cl a = conjugatesOf a := by
    ext z
    exact isConj_iff.symm
  rw [this, ← Subgroup.index_centralizer_eq_ncard, mul_comm, Subgroup.card_mul_index]

/-- An element outside `H` commutes with no element of `H` other than `e`. -/
theorem trivial_meet (hi : CentralisersInside H) {a : G} (ha : a ∉ H) {h : G} (hh : h ∈ H)
    (hc : h * a = a * h) : h = 1 := by
  by_contra hne
  exact ha (hi h hh hne (mem_centraliser.mpr hc.symm))

/-- Proof A: the `|H|` conjugates of `a` by elements of `H` are distinct and fill the complement. -/
theorem class_by_distinct_conjugates [Finite G] (hH : H.index = 2) (hi : CentralisersInside H)
    {a : G} (ha : a ∉ H) : (H : Set G)ᶜ = cl a := by
  have inj : Set.InjOn (fun h : G => h * a * h⁻¹) (H : Set G) := by
    intro h hh k hk e
    have e : h * a * h⁻¹ = k * a * k⁻¹ := e
    have hc : (k⁻¹ * h) * a = a * (k⁻¹ * h) := by
      calc (k⁻¹ * h) * a = k⁻¹ * (h * a * h⁻¹) * h := by group
        _ = k⁻¹ * (k * a * k⁻¹) * h := by rw [e]
        _ = a * (k⁻¹ * h) := by group
    have := trivial_meet hi ha (H.mul_mem (H.inv_mem hk) hh) hc
    exact (inv_mul_eq_one.mp this).symm
  have sub : (fun h : G => h * a * h⁻¹) '' (H : Set G) ⊆ (H : Set G)ᶜ := by
    rintro _ ⟨h, -, rfl⟩
    exact conjugate_outside hH ha h
  have fill : (fun h : G => h * a * h⁻¹) '' (H : Set G) = (H : Set G)ᶜ := by
    refine Set.eq_of_subset_of_ncard_le sub ?_ (Set.toFinite _)
    rw [inj.ncard_image, card_complement hH]
    exact (Nat.card_coe_set_eq _).le
  apply Set.Subset.antisymm
  · rw [← fill]
    rintro _ ⟨h, -, rfl⟩
    exact ⟨h, rfl⟩
  · rintro _ ⟨g, rfl⟩
    exact conjugate_outside hH ha g

theorem class_of_any {a b : G} (h : (H : Set G)ᶜ = cl b) (ha : a ∉ H) : (H : Set G)ᶜ = cl a := by
  have ha' : a ∈ cl b := h ▸ ha
  obtain ⟨g, rfl⟩ := ha'
  rw [h]
  ext z
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k * g⁻¹, by group⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k * g, by group⟩

/-- If the complement is one class, the centraliser of an outside element is `{e, a}`. -/
theorem centraliser_outside [Finite G] (hH : H.index = 2) (hii : ComplementOneClass H)
    {a : G} (ha : a ∉ H) : (Subgroup.centralizer {a} : Set G) = {1, a} := by
  obtain ⟨b, hb⟩ := hii
  have h1 := card_class a
  rw [← class_of_any hb ha, card_complement hH, ← H.card_mul_index, hH] at h1
  have h2 : Nat.card (Subgroup.centralizer {a}) = 2 := Nat.eq_of_mul_eq_mul_left Nat.card_pos h1
  have hne : (1 : G) ≠ a := fun e => ha (e ▸ H.one_mem)
  symm
  refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
  · rintro x (rfl | rfl)
    · exact Subgroup.one_mem _
    · exact mem_centraliser.mpr rfl
  · rw [Set.ncard_pair hne, ← h2]
    exact (Nat.card_coe_set_eq _).ge

theorem square_outside [Finite G] (hH : H.index = 2) (hii : ComplementOneClass H)
    {a : G} (ha : a ∉ H) : a * a = 1 := by
  have hm : a * a ∈ (Subgroup.centralizer {a} : Set G) := mem_centraliser.mpr (mul_assoc a a a)
  rw [centraliser_outside hH hii ha] at hm
  rcases hm with h | h
  · exact h
  · have : a = 1 := mul_eq_left.mp h
    exact absurd (this ▸ H.one_mem) ha

theorem centralisers_inside [Finite G] (hH : H.index = 2) (hii : ComplementOneClass H) :
    CentralisersInside H := by
  intro h hh hne g hg
  by_contra hgH
  have hm : h ∈ (Subgroup.centralizer {g} : Set G) :=
    mem_centraliser.mpr (mem_centraliser.mp hg).symm
  rw [centraliser_outside hH hii hgH] at hm
  rcases hm with e | e
  · exact hne e
  · exact hgH (e ▸ hh)

/-- The theorem on the complement of a subgroup of index `2`, by counting conjugates by `H`.

Atom: `grp.actions.complement-of-index-two-is-one-class.proof-count-distinct-conjugates`. -/
theorem certificate {G : Type*} [Group G] (H : Subgroup G) (hH : H.index = 2) :
    (H.Normal ∧ ∀ a ∉ H, ∀ b ∈ H, ¬ IsConj a b) ∧
    (Finite G → (CentralisersInside H ↔ ComplementOneClass H)) ∧
    (Finite G → CentralisersInside H → ComplementOneClass H →
      ∀ a ∉ H, (Subgroup.centralizer {a} : Set G) = {1, a} ∧ orderOf a = 2) := by
  refine ⟨⟨Subgroup.normal_of_index_eq_two hH, ?_⟩, ?_, ?_⟩
  · intro a ha b hb hab
    obtain ⟨g, rfl⟩ := isConj_iff.mp hab
    exact conjugate_outside hH ha g hb
  · intro _
    refine ⟨fun hi => ?_, centralisers_inside hH⟩
    obtain ⟨a, ha⟩ := exists_outside hH
    exact ⟨a, class_by_distinct_conjugates hH hi ha⟩
  · intro _ _ hii a ha
    refine ⟨centraliser_outside hH hii ha, orderOf_eq_prime ?_ ?_⟩
    · rw [pow_two, square_outside hH hii ha]
    · rintro rfl
      exact ha H.one_mem

/-- `|C_G(a)| ≤ 2` for `a` outside `H`, since the products of `C_G(a)` and `H` are all distinct. -/
theorem centraliser_small [Finite G] (hH : H.index = 2) (hi : CentralisersInside H)
    {a : G} (ha : a ∉ H) : Nat.card (Subgroup.centralizer {a}) ≤ 2 := by
  have inj : Function.Injective
      (fun p : Subgroup.centralizer {a} × H => (p.1 : G) * (p.2 : G)) := by
    refine Subgroup.mul_injective_of_disjoint ?_
    rw [Subgroup.disjoint_def]
    intro x hx hxH
    exact trivial_meet hi ha hxH (mem_centraliser.mp hx)
  have h1 := Nat.card_le_card_of_injective _ inj
  rw [Nat.card_prod, ← H.card_mul_index, hH, mul_comm (Nat.card H)] at h1
  exact Nat.le_of_mul_le_mul_right h1 Nat.card_pos

/-- If `C_G(h) ⊆ H` for every `h ≠ e` in `H`, the complement is one class: the centraliser of an
outside element has at most two elements, so its class is at least half of the group.

Atom: `grp.actions.complement-of-index-two-is-one-class.proof-bound-the-centraliser`. -/
theorem certificateByCentraliser {G : Type*} [Group G] [Finite G] (H : Subgroup G)
    (hH : H.index = 2) (hi : ∀ h ∈ H, h ≠ 1 → Subgroup.centralizer {h} ≤ H) :
    ∃ a : G, (H : Set G)ᶜ = {z | ∃ g : G, g * a * g⁻¹ = z} := by
  obtain ⟨a, ha⟩ := exists_outside hH
  refine ⟨a, ?_⟩
  symm
  refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
  · rintro _ ⟨g, rfl⟩
    exact conjugate_outside hH ha g
  · show _ ≤ (cl a).ncard
    rw [card_complement hH]
    have h1 := card_class a
    have h2 := centraliser_small hH hi ha
    have h3 := H.card_mul_index
    rw [hH] at h3
    have h4 := Nat.mul_le_mul_left (cl a).ncard h2
    omega

end Arche.Lessons.Catalogue.Actions.ComplementOfIndexTwo

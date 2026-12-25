import Arche.Developments.EnoughOpens.Claim4

set_option autoImplicit false

open Set

namespace Arche.Developments.EnoughOpens.Claim5

/-!
Certificate for the claim `m5` of `dev.top.separation.compact.enough-opens`, stated in "The same step
once more".
-/

section
variable {X : Type*} [TopologicalSpace X]

/-- The step of the point and the compact set, repeated: now `K` is held fixed and `L` is covered. -/
theorem two_compact (h : IsHausdorff X) {K L : Set X} (hK : IsCompactSet K) (hL : IsCompactSet L)
    (hKL : K ∩ L = ∅) : ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ L ⊆ U ∧ K ⊆ V ∧ U ∩ V = ∅ := by
  have pairs : ∀ x : L, ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ (x : X) ∈ U ∧ K ⊆ V ∧ U ∩ V = ∅ :=
    fun x => Claim4.point_compact h hK fun k => (hKL ▸ ⟨k, x.2⟩ : (x : X) ∈ (∅ : Set X))
  choose U V hU hV hxU hKV hd using pairs
  obtain ⟨t, ht⟩ := (isCompactSet_iff.1 hL).elim_finite_subcover U hU
    fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩
  refine ⟨⋃ x ∈ t, U x, ⋂ x ∈ t, V x, isOpen_biUnion fun x _ => hU x,
    t.finite_toSet.isOpen_biInter fun x _ => hV x, ht, subset_iInter₂ fun x _ => hKV x,
    eq_empty_of_forall_notMem fun z hz => ?_⟩
  obtain ⟨x, hx, hu⟩ := mem_iUnion₂.1 hz.1
  exact (hd x ▸ ⟨hu, mem_iInter₂.1 hz.2 x hx⟩ : z ∈ (∅ : Set X))

/-- Add the complement of `F` to the family, and take it away again at the end. -/
theorem closed_compact (h : IsCompactSet (univ : Set X)) {F : Set X} (hF : IsClosed F) :
    IsCompactSet F := by
  intro C hC hFC
  obtain ⟨G, hG, hf, hc⟩ := h (insert Fᶜ C)
    (by rintro U (rfl | hU); exacts [hF.isOpen_compl, hC U hU]) fun x _ => by
      by_cases hx : x ∈ F
      · obtain ⟨U, hU, k⟩ := hFC hx
        exact ⟨U, .inr hU, k⟩
      · exact ⟨Fᶜ, .inl rfl, hx⟩
  refine ⟨G \ {Fᶜ}, fun U hU => (hG hU.1).resolve_left hU.2, hf.subset sdiff_subset,
    fun x hx => ?_⟩
  obtain ⟨U, hU, k⟩ := hc (mem_univ x)
  exact ⟨U, ⟨hU, fun e => (e ▸ k : x ∈ Fᶜ) hx⟩, k⟩

end

/-- The claim `m5`. -/
theorem certificate :
    -- two compact sets in a Hausdorff space
    (∀ (X : Type*) [TopologicalSpace X], IsHausdorff X → ∀ K L : Set X, IsCompactSet K →
      IsCompactSet L → K ∩ L = ∅ →
      ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ K ⊆ U ∧ L ⊆ V ∧ U ∩ V = ∅) ∧
    -- closed subsets of a compact space
    (∀ (X : Type*) [TopologicalSpace X], IsCompactSet (univ : Set X) → ∀ F : Set X, IsClosed F →
      IsCompactSet F) ∧
    -- two closed sets in a compact Hausdorff space
    (∀ (X : Type*) [TopologicalSpace X], IsCompactSet (univ : Set X) → IsHausdorff X →
      ∀ F G : Set X, IsClosed F → IsClosed G → F ∩ G = ∅ →
      ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ F ⊆ U ∧ G ⊆ V ∧ U ∩ V = ∅) :=
  ⟨fun _ _ h _ _ hK hL hd => two_compact h hL hK (inter_comm _ _ ▸ hd),
    fun _ _ h _ => closed_compact h,
    fun _ _ hc h _ _ hF hG hd => two_compact h (closed_compact hc hG) (closed_compact hc hF)
      (inter_comm _ _ ▸ hd)⟩

end Arche.Developments.EnoughOpens.Claim5

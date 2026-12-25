import Arche.Lessons.CompactSpaces.Ultrafilters
import Arche.Lessons.First.W4Topology.FilterBases

/-!
Ultrafilters as maximal proper filters. An ultrafilter is a family of sets with the four properties
of `top.compact.ultrafilter`. The extension of a family without a finite contradiction to an
ultrafilter is the cited part (a) of that atom, certified in `CompactSpaces.Ultrafilters`. Mathlib's
`Ultrafilter` is not used.
-/

namespace Arche.Lessons.First.W4Topology.Ultrafilters

open Set FilterNet FilterBases

universe u v

variable {X : Type u} {Y : Type v}

/-- An ultrafilter, word for word as in `top.compact.ultrafilter`. -/
structure IsUltra (𝓤 : Set (Set X)) : Prop where
  empty : ∅ ∉ 𝓤
  inter : ∀ A ∈ 𝓤, ∀ B ∈ 𝓤, A ∩ B ∈ 𝓤
  larger : ∀ A ∈ 𝓤, ∀ B, A ⊆ B → B ∈ 𝓤
  decides : ∀ A, A ∈ 𝓤 ∨ Aᶜ ∈ 𝓤

theorem IsUltra.univ_mem {𝓤 : Set (Set X)} (h : IsUltra 𝓤) : univ ∈ 𝓤 :=
  (h.decides univ).resolve_right fun h' => h.empty (compl_univ ▸ h')

/-- An ultrafilter is a proper filter. -/
theorem IsUltra.proper {𝓤 : Set (Set X)} (h : IsUltra 𝓤) : Proper 𝓤 :=
  ⟨⟨⟨univ, h.univ_mem⟩, fun hA hAB => h.larger _ hA _ hAB, fun hA hB => h.inter _ hA _ hB⟩, h.empty⟩

theorem IsUltra.compl_mem_iff {𝓤 : Set (Set X)} (h : IsUltra 𝓤) (A : Set X) : Aᶜ ∈ 𝓤 ↔ A ∉ 𝓤 := by
  refine ⟨fun hc hA => h.empty ?_, (h.decides A).resolve_left⟩
  rw [← inter_compl_self A]
  exact h.inter A hA _ hc

theorem isUltra_of_proper {𝓤 : Set (Set X)} (h : Proper 𝓤) (hd : ∀ A, A ∈ 𝓤 ∨ Aᶜ ∈ 𝓤) :
    IsUltra 𝓤 :=
  ⟨h.2, fun _ hA _ hB => h.1.meet hA hB, fun _ hA _ hAB => h.1.enlarge hA hAB, hd⟩

/-- The same notion as in the certificate of `top.compact.ultrafilter`. -/
theorem isUltra_iff (𝓤 : Set (Set X)) : IsUltra 𝓤 ↔ CompactSpaces.Ultrafilters.Ultra 𝓤 :=
  ⟨fun h => ⟨⟨h.univ_mem, h.empty, h.inter, h.larger⟩, h.decides⟩,
    fun h => ⟨h.1.empty, h.1.inter, h.1.up, h.2⟩⟩

/-- The cited `top.compact.ultrafilter` (a). -/
theorem exists_ultra {𝓢 : Set (Set X)} (h : FinitelyMeeting 𝓢) : ∃ 𝓤, IsUltra 𝓤 ∧ 𝓢 ⊆ 𝓤 := by
  obtain ⟨𝓤, hs, hU⟩ := CompactSpaces.Ultrafilters.extendFamily 𝓢 h
  exact ⟨𝓤, (isUltra_iff 𝓤).2 hU, hs⟩

theorem exists_ultra_of_proper {𝓕 : Set (Set X)} (h : Proper 𝓕) : ∃ 𝓤, IsUltra 𝓤 ∧ 𝓕 ⊆ 𝓤 :=
  exists_ultra (finitelyMeeting_of_proper h Subset.rfl)

/-- No proper filter contains `𝓤` and is different from it. -/
def Maximal (𝓤 : Set (Set X)) : Prop := ¬ ∃ 𝓖, Proper 𝓖 ∧ 𝓤 ⊆ 𝓖 ∧ 𝓖 ≠ 𝓤

/-- If a union belongs to `𝓤`, so does one of the two sets. -/
def Splits (𝓤 : Set (Set X)) : Prop := ∀ A B, A ∪ B ∈ 𝓤 → A ∈ 𝓤 ∨ B ∈ 𝓤

/-- Step 1: a filter that contains `𝓤` and one more set `A` contains `A ∩ Aᶜ`. -/
theorem IsUltra.maximal {𝓤 : Set (Set X)} (h : IsUltra 𝓤) : Maximal 𝓤 := by
  rintro ⟨𝓖, h𝓖, hs, hne⟩
  obtain ⟨A, hA, hA'⟩ := not_subset.1 fun h' => hne (h'.antisymm hs)
  have hc : Aᶜ ∈ 𝓖 := hs ((h.compl_mem_iff A).2 hA')
  apply h𝓖.2
  rw [← inter_compl_self A]
  exact h𝓖.1.meet hA hc

/-- Step 2: the sets `C` with `A ∪ C ∈ 𝓤` form a proper filter. -/
theorem proper_after_adding {𝓤 : Set (Set X)} (h : Laws 𝓤) {A : Set X} (hA : A ∉ 𝓤) :
    Proper {C | A ∪ C ∈ 𝓤} ∧ 𝓤 ⊆ {C | A ∪ C ∈ 𝓤} := by
  have hs : 𝓤 ⊆ {C | A ∪ C ∈ 𝓤} := fun C hC => h.enlarge hC subset_union_right
  refine ⟨⟨⟨h.someSet.mono hs, ?_, ?_⟩, ?_⟩, hs⟩
  · intro C C' hC hCC'
    exact h.enlarge hC (union_subset_union_right A hCC')
  · intro C C' hC hC'
    change A ∪ (C ∩ C') ∈ 𝓤
    rw [union_inter_distrib_left]
    exact h.meet hC hC'
  · change A ∪ ∅ ∉ 𝓤
    rwa [union_empty]

/-- Step 2: a maximal proper filter splits unions. -/
theorem splits_of_maximal {𝓤 : Set (Set X)} (h : Proper 𝓤) (hm : Maximal 𝓤) : Splits 𝓤 := by
  intro A B hAB
  by_cases hA : A ∈ 𝓤
  · exact Or.inl hA
  · obtain ⟨hp, hs⟩ := proper_after_adding h.1 hA
    have he : {C | A ∪ C ∈ 𝓤} = 𝓤 := by
      by_contra hne
      exact hm ⟨_, hp, hs, hne⟩
    have hB : B ∈ {C | A ∪ C ∈ 𝓤} := hAB
    rw [he] at hB
    exact Or.inr hB

/-- Step 3: a proper filter that splits unions decides every set. -/
theorem isUltra_of_splits {𝓤 : Set (Set X)} (h : Proper 𝓤) (hs : Splits 𝓤) : IsUltra 𝓤 := by
  obtain ⟨F, hF⟩ := h.1.someSet
  have hu : univ ∈ 𝓤 := h.1.enlarge hF (subset_univ F)
  refine isUltra_of_proper h fun A => hs A Aᶜ ?_
  rwa [union_compl_self]

/-- Step 4: an ultrafilter that contains `𝓕` and not the given set `A ∉ 𝓕`. -/
theorem exists_ultra_not_mem {𝓕 : Set (Set X)} (h : Proper 𝓕) {A : Set X} (hA : A ∉ 𝓕) :
    ∃ 𝓤, IsUltra 𝓤 ∧ 𝓕 ⊆ 𝓤 ∧ A ∉ 𝓤 := by
  have meet : ∀ F ∈ 𝓕, (F ∩ Aᶜ).Nonempty := by
    intro F hF
    obtain ⟨x, hx, hxA⟩ := not_subset.1 fun hFA => hA (h.1.enlarge hF hFA)
    exact ⟨x, hx, hxA⟩
  have fm : FinitelyMeeting (insert Aᶜ 𝓕) := by
    intro E hE hf
    have hE' : E \ {Aᶜ} ⊆ 𝓕 := fun S hS => (hE hS.1).resolve_left hS.2
    obtain ⟨x, hx, hxA⟩ := meet _ (sInter_mem h.1 hf.sdiff hE')
    refine ⟨x, fun S hS => ?_⟩
    by_cases hSA : S = Aᶜ
    · exact hSA ▸ hxA
    · exact hx S ⟨hS, hSA⟩
  obtain ⟨𝓤, hU, hs⟩ := exists_ultra fm
  exact ⟨𝓤, hU, (subset_insert _ _).trans hs, (hU.compl_mem_iff A).1 (hs (mem_insert _ _))⟩

/-- Step 4: a proper filter is the intersection of the ultrafilters that contain it. -/
theorem eq_sInter {𝓕 : Set (Set X)} (h : Proper 𝓕) : 𝓕 = ⋂₀ {𝓤 | IsUltra 𝓤 ∧ 𝓕 ⊆ 𝓤} := by
  refine Subset.antisymm (fun A hA 𝓤 hU => hU.2 hA) fun A hA => ?_
  by_contra hn
  obtain ⟨𝓤, hU, hs, hA'⟩ := exists_ultra_not_mem h hn
  exact hA' (hA 𝓤 ⟨hU, hs⟩)

/-- Step 5: inverse images respect all four properties. -/
theorem IsUltra.image {𝓤 : Set (Set X)} (h : IsUltra 𝓤) (f : X → Y) :
    IsUltra (FilterBases.image f 𝓤) where
  empty h0 := h.empty (by rwa [← preimage_empty (f := f)])
  inter A hA B hB := by
    change f ⁻¹' (A ∩ B) ∈ 𝓤
    rw [preimage_inter]
    exact h.inter _ hA _ hB
  larger A hA B hAB := h.larger _ hA _ (preimage_mono hAB)
  decides B := by
    change f ⁻¹' B ∈ 𝓤 ∨ f ⁻¹' Bᶜ ∈ 𝓤
    rw [preimage_compl]
    exact h.decides _

/-- Certifies `top.filters.ultra.proof`. (a) For a proper filter the three conditions are
equivalent. (b) A proper filter is the intersection of the ultrafilters that contain it. (c) The
image of an ultrafilter is an ultrafilter. -/
theorem ultra :
    (∀ (X : Type u) (𝓤 : Set (Set X)), Proper 𝓤 →
      [IsUltra 𝓤, Maximal 𝓤, Splits 𝓤].TFAE) ∧
    (∀ (X : Type u) (𝓕 : Set (Set X)), Proper 𝓕 → 𝓕 = ⋂₀ {𝓤 | IsUltra 𝓤 ∧ 𝓕 ⊆ 𝓤}) ∧
    ∀ (X : Type u) (Y : Type v) (f : X → Y) (𝓤 : Set (Set X)),
      IsUltra 𝓤 → IsUltra (FilterBases.image f 𝓤) := by
  refine ⟨fun X 𝓤 h => ?_, fun _ _ => eq_sInter, fun _ _ f _ h => h.image f⟩
  tfae_have 1 → 2 := IsUltra.maximal
  tfae_have 2 → 3 := splits_of_maximal h
  tfae_have 3 → 1 := isUltra_of_splits h
  tfae_finish

end Arche.Lessons.First.W4Topology.Ultrafilters

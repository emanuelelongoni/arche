import Arche.Lessons.FilterNet
import Arche.Lessons.First.W4Topology.Neighbourhoods
import Mathlib.Topology.Neighborhoods
import Mathlib.Tactic

/-!
Filter bases, generated filters and images of filters.

A filter is a family of sets with the laws of `top.net.filter` (`FilterNet.Laws`), it is proper if
`∅` is not a member (`FilterNet.Proper`), and it converges to `x` if it contains all open sets
around `x` (`FilterNet.reaches`). `dictionary` compares this with Mathlib's `Filter`. Nothing else
in this file uses Mathlib's filters.
-/

namespace Arche.Lessons.First.W4Topology.FilterBases

open Set FilterNet Neighbourhoods

universe u v

variable {X : Type u} {Y : Type v}

/-- A filter base, as in `top.filters.base`. -/
structure FilterBase (𝓑 : Set (Set X)) : Prop where
  nonempty : 𝓑.Nonempty
  point : ∀ B ∈ 𝓑, B.Nonempty
  smaller : ∀ B ∈ 𝓑, ∀ B' ∈ 𝓑, ∃ B'' ∈ 𝓑, B'' ⊆ B ∩ B'

/-- The filter that `𝓑` generates: all sets that contain a member of `𝓑`. -/
def generatedBy (𝓑 : Set (Set X)) : Set (Set X) := {A | ∃ B ∈ 𝓑, B ⊆ A}

/-- The image of a family of sets: all `V` whose inverse image belongs to the family. -/
def image (f : X → Y) (𝓕 : Set (Set X)) : Set (Set Y) := {V | f ⁻¹' V ∈ 𝓕}

/-- The family of all neighbourhoods of `x`. -/
def nbhds [t : TopologicalSpace X] (x : X) : Set (Set X) := {N | IsNbhd t x N}

/-- Every subfamily of finitely many sets has a common point; for no sets this is a point of `X`. -/
def FinitelyMeeting (𝓢 : Set (Set X)) : Prop := ∀ E ⊆ 𝓢, E.Finite → (⋂₀ E).Nonempty

/-- The notions of this file and Mathlib's: filters are the families of sets of Mathlib's filters,
proper means `NeBot`, the image is `Filter.map`, and convergence is `≤ 𝓝 x`. -/
theorem dictionary (𝓕 : Set (Set X)) :
    (Laws 𝓕 ↔ ∃ G : Filter X, G.sets = 𝓕) ∧
    ∀ G : Filter X, G.sets = 𝓕 → (Proper 𝓕 ↔ G.NeBot) ∧
      (∀ (Y : Type v) (f : X → Y), (G.map f).sets = image f 𝓕) ∧
      ∀ [TopologicalSpace X] (x : X), reaches 𝓕 x ↔ G ≤ nhds x := by
  have laws (G : Filter X) : Laws G.sets :=
    ⟨⟨univ, G.univ_sets⟩, G.sets_of_superset, G.inter_sets⟩
  refine ⟨⟨fun h => ⟨⟨𝓕, ?_, h.enlarge, h.meet⟩, rfl⟩, ?_⟩, ?_⟩
  · obtain ⟨A, hA⟩ := h.someSet
    exact h.enlarge hA (subset_univ A)
  · rintro ⟨G, rfl⟩
    exact laws G
  · rintro G rfl
    refine ⟨⟨fun h => ⟨fun e => h.2 (Filter.empty_mem_iff_bot.2 e)⟩,
      fun h => ⟨laws G, fun e => h.ne (Filter.empty_mem_iff_bot.1 e)⟩⟩, fun _ _ => rfl, ?_⟩
    intro _ x
    constructor
    · intro h N hN
      obtain ⟨U, hUN, hU, hx⟩ := mem_nhds_iff.1 hN
      exact G.sets_of_superset (h U hU hx) hUN
    · exact fun h U hU hx => h (hU.mem_nhds hx)

/-! ### Step 1: the generated filter -/

theorem subset_generatedBy (𝓑 : Set (Set X)) : 𝓑 ⊆ generatedBy 𝓑 := fun B hB => ⟨B, hB, Subset.rfl⟩

theorem FilterBase.proper {𝓑 : Set (Set X)} (h : FilterBase 𝓑) : Proper (generatedBy 𝓑) := by
  refine ⟨⟨h.nonempty.mono (subset_generatedBy 𝓑), ?_, ?_⟩, ?_⟩
  · rintro A C ⟨B, hB, hBA⟩ hAC
    exact ⟨B, hB, hBA.trans hAC⟩
  · rintro A A' ⟨B, hB, hBA⟩ ⟨B', hB', hBA'⟩
    obtain ⟨B'', hB'', hs⟩ := h.smaller B hB B' hB'
    exact ⟨B'', hB'', hs.trans (inter_subset_inter hBA hBA')⟩
  · rintro ⟨B, hB, hB0⟩
    obtain ⟨b, hb⟩ := h.point B hB
    exact hB0 hb

theorem generatedBy_subset {𝓑 𝓖 : Set (Set X)} (h𝓖 : Laws 𝓖) (h : 𝓑 ⊆ 𝓖) :
    generatedBy 𝓑 ⊆ 𝓖 := by
  rintro A ⟨B, hB, hBA⟩
  exact h𝓖.enlarge (h hB) hBA

/-! ### Step 2: convergence -/

/-- A filter converges to `x` exactly if it contains all neighbourhoods of `x`. -/
theorem reaches_iff [TopologicalSpace X] {𝓖 : Set (Set X)} (h𝓖 : Laws 𝓖) (x : X) :
    reaches 𝓖 x ↔ nbhds x ⊆ 𝓖 := by
  constructor
  · rintro h N ⟨U, hU, hx, hUN⟩
    exact h𝓖.enlarge (h U hU hx) hUN
  · exact fun h U hU hx => h ⟨U, hU, hx, Subset.rfl⟩

/-- For a generated filter: every neighbourhood contains a member of the base. -/
theorem FilterBase.reaches_iff [TopologicalSpace X] {𝓑 : Set (Set X)} (h : FilterBase 𝓑) (x : X) :
    reaches (generatedBy 𝓑) x ↔ ∀ N ∈ nbhds x, ∃ B ∈ 𝓑, B ⊆ N :=
  FilterBases.reaches_iff h.proper.1 x

/-! ### Step 3: images -/

theorem FilterBase.image {𝓑 : Set (Set X)} (h : FilterBase 𝓑) (f : X → Y) :
    FilterBase ((f '' ·) '' 𝓑) := by
  refine ⟨h.nonempty.image _, ?_, ?_⟩
  · rintro _ ⟨B, hB, rfl⟩
    exact (h.point B hB).image f
  · rintro _ ⟨B, hB, rfl⟩ _ ⟨B', hB', rfl⟩
    obtain ⟨B'', hB'', hs⟩ := h.smaller B hB B' hB'
    refine ⟨f '' B'', ⟨B'', hB'', rfl⟩, subset_inter ?_ ?_⟩
    · exact image_mono (hs.trans inter_subset_left)
    · exact image_mono (hs.trans inter_subset_right)

/-- `f(B) ⊆ V` exactly if `B ⊆ f⁻¹(V)`, for any family of sets. -/
theorem generatedBy_image (𝓑 : Set (Set X)) (f : X → Y) :
    generatedBy ((f '' ·) '' 𝓑) = image f (generatedBy 𝓑) := by
  ext V
  constructor
  · rintro ⟨_, ⟨B, hB, rfl⟩, hV⟩
    exact ⟨B, hB, image_subset_iff.1 hV⟩
  · rintro ⟨B, hB, hV⟩
    exact ⟨_, ⟨B, hB, rfl⟩, image_subset_iff.2 hV⟩

/-- A proper filter is a filter base. -/
theorem filterBase_of_proper {𝓕 : Set (Set X)} (h : Proper 𝓕) : FilterBase 𝓕 :=
  ⟨h.1.someSet, fun _ hB => pointExists h hB,
    fun B hB B' hB' => ⟨B ∩ B', h.1.meet hB hB', Subset.rfl⟩⟩

/-- A filter generates itself. -/
theorem generatedBy_self {𝓕 : Set (Set X)} (h : Laws 𝓕) : generatedBy 𝓕 = 𝓕 :=
  (generatedBy_subset h Subset.rfl).antisymm (subset_generatedBy 𝓕)

theorem proper_image {𝓕 : Set (Set X)} (h : Proper 𝓕) (f : X → Y) : Proper (image f 𝓕) := by
  have h' := ((filterBase_of_proper h).image f).proper
  rwa [generatedBy_image, generatedBy_self h.1] at h'

/-! ### Step 4: no finite contradiction -/

/-- A filter contains the finite intersections of its members. -/
theorem sInter_mem {𝓕 : Set (Set X)} (h : Laws 𝓕) {E : Set (Set X)} (hE : E.Finite) (hs : E ⊆ 𝓕) :
    ⋂₀ E ∈ 𝓕 := by
  induction E, hE using Set.Finite.induction_on with
  | empty =>
    obtain ⟨A, hA⟩ := h.someSet
    rw [sInter_empty]
    exact h.enlarge hA (subset_univ A)
  | @insert S E _ _ ih =>
    rw [sInter_insert]
    exact h.meet (hs (mem_insert S E)) (ih ((subset_insert S E).trans hs))

theorem finitelyMeeting_of_proper {𝓕 𝓢 : Set (Set X)} (h : Proper 𝓕) (hs : 𝓢 ⊆ 𝓕) :
    FinitelyMeeting 𝓢 := fun _ hE hf => pointExists h (sInter_mem h.1 hf (hE.trans hs))

/-- The finite intersections of members of `𝓢`; for no members this is `X`. -/
def finiteInters (𝓢 : Set (Set X)) : Set (Set X) := {B | ∃ E ⊆ 𝓢, E.Finite ∧ B = ⋂₀ E}

theorem FinitelyMeeting.filterBase {𝓢 : Set (Set X)} (h : FinitelyMeeting 𝓢) :
    FilterBase (finiteInters 𝓢) := by
  refine ⟨⟨_, ∅, empty_subset _, finite_empty, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨E, hE, hf, rfl⟩
    exact h E hE hf
  · rintro _ ⟨E, hE, hf, rfl⟩ _ ⟨E', hE', hf', rfl⟩
    exact ⟨_, ⟨E ∪ E', union_subset hE hE', hf.union hf', rfl⟩, (sInter_union E E').subset⟩

theorem exists_proper_iff (𝓢 : Set (Set X)) :
    (∃ 𝓕, Proper 𝓕 ∧ 𝓢 ⊆ 𝓕) ↔ FinitelyMeeting 𝓢 := by
  constructor
  · rintro ⟨𝓕, h, hs⟩
    exact finitelyMeeting_of_proper h hs
  · intro h
    refine ⟨_, h.filterBase.proper, fun S hS => subset_generatedBy _ ?_⟩
    exact ⟨{S}, singleton_subset_iff.2 hS, finite_singleton S, (sInter_singleton S).symm⟩

/-- In a nonempty set only nonempty finite subfamilies need to be tested. -/
theorem finitelyMeeting_iff [Nonempty X] (𝓢 : Set (Set X)) :
    FinitelyMeeting 𝓢 ↔ ∀ E ⊆ 𝓢, E.Finite → E.Nonempty → (⋂₀ E).Nonempty := by
  refine ⟨fun h E hE hf _ => h E hE hf, fun h E hE hf => ?_⟩
  rcases E.eq_empty_or_nonempty with rfl | hne
  · rw [sInter_empty]
    exact univ_nonempty
  · exact h E hE hf hne

/-- Certifies `top.filters.bases.proof`, parts (a) to (d) in this order. -/
theorem bases :
    (∀ (X : Type u) (𝓑 : Set (Set X)), FilterBase 𝓑 →
      (Proper (generatedBy 𝓑) ∧ 𝓑 ⊆ generatedBy 𝓑 ∧
        ∀ 𝓖, Laws 𝓖 → 𝓑 ⊆ 𝓖 → generatedBy 𝓑 ⊆ 𝓖) ∧
      (∀ [TopologicalSpace X] (x : X),
        reaches (generatedBy 𝓑) x ↔ ∀ N ∈ nbhds x, ∃ B ∈ 𝓑, B ⊆ N) ∧
      ∀ (Y : Type v) (f : X → Y), FilterBase ((f '' ·) '' 𝓑) ∧
        generatedBy ((f '' ·) '' 𝓑) = image f (generatedBy 𝓑)) ∧
    (∀ (X : Type u) [TopologicalSpace X] (𝓖 : Set (Set X)) (x : X), Laws 𝓖 →
      (reaches 𝓖 x ↔ nbhds x ⊆ 𝓖)) ∧
    (∀ (X : Type u) (Y : Type v) (f : X → Y) (𝓕 : Set (Set X)), Proper 𝓕 → Proper (image f 𝓕)) ∧
    ∀ (X : Type u) [Nonempty X] (𝓢 : Set (Set X)),
      (∃ 𝓕, Proper 𝓕 ∧ 𝓢 ⊆ 𝓕) ↔ ∀ E ⊆ 𝓢, E.Finite → E.Nonempty → (⋂₀ E).Nonempty :=
  ⟨fun _ 𝓑 h => ⟨⟨h.proper, subset_generatedBy 𝓑, fun _ => generatedBy_subset⟩,
      h.reaches_iff, fun _ f => ⟨h.image f, generatedBy_image 𝓑 f⟩⟩,
    fun _ _ _ x h => reaches_iff h x, fun _ _ f _ h => proper_image h f,
    fun _ _ 𝓢 => (exists_proper_iff 𝓢).trans (finitelyMeeting_iff 𝓢)⟩

/-! ### The images of the sets of a filter -/

/-- The claim `top.filters.false-image`. -/
def ImagesFormFilter : Prop :=
  ∀ (X Y : Type) (f : X → Y) (𝓕 : Set (Set X)), Laws 𝓕 → Laws ((f '' ·) '' 𝓕)

/-- The function from `{0}` to `{0, 1}` with the value `0`. -/
def zero : Fin 1 → Fin 2 := fun _ => 0

/-- The only image is `{0}`. -/
theorem images_zero : (zero '' ·) '' ({univ} : Set (Set (Fin 1))) = {{0}} := by
  rw [image_singleton, image_univ]
  exact congrArg _ (range_const (c := (0 : Fin 2)))

/-- The images do not contain the larger set `{0, 1}`. -/
theorem not_laws_zero : ¬ Laws ((zero '' ·) '' ({univ} : Set (Set (Fin 1)))) := by
  rw [images_zero]
  intro h
  have h1 : ({0, 1} : Set (Fin 2)) = {0} :=
    h.enlarge (mem_singleton _) (singleton_subset_iff.2 (mem_insert _ _))
  have h2 : (1 : Fin 2) ∈ ({0} : Set (Fin 2)) := h1 ▸ mem_insert_of_mem _ rfl
  exact absurd h2 (by decide)

/-- Where the argument breaks: `f(f⁻¹(V))` is the part of `V` that `f` reaches. -/
theorem where_it_breaks {𝓕 : Set (Set X)} (h : Laws 𝓕) (f : X → Y) {A : Set X} (hA : A ∈ 𝓕)
    {V : Set Y} (hV : f '' A ⊆ V) : f ⁻¹' V ∈ 𝓕 ∧ f '' (f ⁻¹' V) = V ∩ range f :=
  ⟨h.enlarge hA (image_subset_iff.1 hV), image_preimage_eq_inter_range⟩

/-- What is true: for a surjective function the images are exactly the members of the image. -/
theorem images_of_surjective {𝓕 : Set (Set X)} (h : Laws 𝓕) {f : X → Y}
    (hf : Function.Surjective f) :
    (f '' ·) '' 𝓕 = image f 𝓕 ∧ Laws ((f '' ·) '' 𝓕) := by
  have he : (f '' ·) '' 𝓕 = image f 𝓕 := by
    ext V
    constructor
    · rintro ⟨A, hA, rfl⟩
      exact h.enlarge hA (subset_preimage_image f A)
    · exact fun hV => ⟨_, hV, image_preimage_eq V hf⟩
  refine ⟨he, ?_⟩
  rw [he]
  refine ⟨?_, fun {A B} hA hAB => h.enlarge hA (preimage_mono hAB), fun {A B} hA hB => h.meet hA hB⟩
  obtain ⟨A, hA⟩ := h.someSet
  exact ⟨univ, h.enlarge hA (subset_univ A)⟩

/-- Certifies `top.filters.false-image.witness`: the claim is false, by the function `zero` and the
filter `{{0}}`; the reason why the argument breaks; and the two true statements. -/
theorem false_image :
    ¬ ImagesFormFilter ∧
    (Laws ({univ} : Set (Set (Fin 1))) ∧ (zero '' ·) '' ({univ} : Set (Set (Fin 1))) = {{0}} ∧
      ¬ Laws ((zero '' ·) '' ({univ} : Set (Set (Fin 1))))) ∧
    ∀ (X : Type u) (Y : Type v) (f : X → Y) (𝓕 : Set (Set X)), Laws 𝓕 →
      (∀ A ∈ 𝓕, ∀ V, f '' A ⊆ V → f ⁻¹' V ∈ 𝓕 ∧ f '' (f ⁻¹' V) = V ∩ range f) ∧
      (Proper 𝓕 → FilterBase ((f '' ·) '' 𝓕) ∧ generatedBy ((f '' ·) '' 𝓕) = image f 𝓕) ∧
      (Function.Surjective f → Laws ((f '' ·) '' 𝓕)) := by
  have hl : Laws ({univ} : Set (Set (Fin 1))) := (wholeProper (0 : Fin 1)).1
  refine ⟨fun h => not_laws_zero (h _ _ zero _ hl), ⟨hl, images_zero, not_laws_zero⟩, ?_⟩
  intro X Y f 𝓕 h
  refine ⟨fun A hA V hV => where_it_breaks h f hA hV, fun hp => ⟨?_, ?_⟩,
    fun hf => (images_of_surjective h hf).2⟩
  · exact (filterBase_of_proper hp).image f
  · rw [generatedBy_image, generatedBy_self h]

end Arche.Lessons.First.W4Topology.FilterBases

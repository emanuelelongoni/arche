import Arche.Lessons.First.W4Topology.FilterBases
import Arche.Lessons.First.W4Topology.Touching
import Arche.Lessons.First.W4Topology.AtAPoint
import Arche.Lessons.First.W4Topology.InitialFinal
import Mathlib.Topology.Separation.Hausdorff

/-!
Closure, continuity, separation and initial topologies in terms of convergent filters. Filters are
families of sets, as in `FilterBases`. Mathlib's neighbourhood filters are not used.
-/

namespace Arche.Lessons.First.W4Topology.FiltersSuffice

open Set FilterNet Neighbourhoods FilterBases AtAPoint InitialFinal

universe u v w

section General

variable {X : Type u} {Y : Type v} [TX : TopologicalSpace X] [TY : TopologicalSpace Y]

/-- The neighbourhoods of a point form a proper filter. -/
theorem proper_nbhds (x : X) : Proper (nbhds x) := by
  have h := threeRules_nbhd TX
  exact ⟨⟨h.nonempty x, fun hA hAB => h.larger x _ hA _ hAB, fun hA hB => h.inter x _ hA _ hB⟩,
    fun h0 => h.mem x ∅ h0⟩

/-- It converges to the point. -/
theorem reaches_nbhds (x : X) : reaches (nbhds x) x :=
  (reaches_iff (proper_nbhds x).1 x).2 Subset.rfl

/-! ### Step 1: closure -/

/-- The traces `N ∩ A` of the neighbourhoods of a point of the closure form a filter base. -/
theorem traces_base {A : Set X} {x : X} (hx : x ∈ closure A) :
    FilterBase ((· ∩ A) '' nbhds x) := by
  refine ⟨(proper_nbhds x).1.someSet.image _, ?_, ?_⟩
  · rintro _ ⟨N, hN, rfl⟩
    exact (Touching.mem_closure_iff A x).1 hx N hN
  · rintro _ ⟨N, hN, rfl⟩ _ ⟨N', hN', rfl⟩
    exact ⟨_, ⟨N ∩ N', (proper_nbhds x).1.meet hN hN', rfl⟩,
      fun y hy => ⟨⟨hy.1.1, hy.2⟩, hy.1.2, hy.2⟩⟩

theorem mem_closure_iff (A : Set X) (x : X) :
    x ∈ closure A ↔ ∃ 𝓕, Proper 𝓕 ∧ A ∈ 𝓕 ∧ reaches 𝓕 x := by
  constructor
  · intro hx
    have hb := traces_base hx
    obtain ⟨N, hN⟩ := (proper_nbhds x).1.someSet
    refine ⟨_, hb.proper, ⟨_, ⟨N, hN, rfl⟩, inter_subset_right⟩, ?_⟩
    rw [hb.reaches_iff]
    exact fun N hN => ⟨_, ⟨N, hN, rfl⟩, inter_subset_left⟩
  · rintro ⟨𝓕, hp, hA, hx⟩
    refine (Touching.mem_closure_iff A x).2 ?_
    rintro N ⟨U, hU, hxU, hUN⟩
    exact (pointExists hp (hp.1.meet (hx U hU hxU) hA)).mono (inter_subset_inter_left A hUN)

/-! ### Step 2: continuity -/

/-- The first half does not need that the filter is proper. -/
theorem reaches_image {f : X → Y} {x : X} (hf : ContAt TX TY f x) {𝓕 : Set (Set X)} (h𝓕 : Laws 𝓕)
    (hx : reaches 𝓕 x) : reaches (image f 𝓕) (f x) := fun V hV hy =>
  (reaches_iff h𝓕 x).1 hx (hf V ⟨V, hV, hy, Subset.rfl⟩)

theorem contAt_iff (f : X → Y) (x : X) :
    ContAt TX TY f x ↔ ∀ 𝓕, Proper 𝓕 → reaches 𝓕 x → reaches (image f 𝓕) (f x) := by
  constructor
  · exact fun hf 𝓕 hp hx => reaches_image hf hp.1 hx
  · rintro h N ⟨V, hV, hy, hVN⟩
    have hmem : f ⁻¹' V ∈ nbhds x := h _ (proper_nbhds x) (reaches_nbhds x) V hV hy
    exact (proper_nbhds x).1.enlarge hmem (preimage_mono hVN)

/-! ### Step 3: uniqueness of limits -/

/-- The sets `U ∩ V` with `U` open around `x` and `V` open around `y`. -/
def common (x y : X) : Set (Set X) :=
  {B | ∃ U V : Set X, IsOpen U ∧ x ∈ U ∧ IsOpen V ∧ y ∈ V ∧ B = U ∩ V}

theorem common_base {x y : X}
    (h : ∀ U V : Set X, IsOpen U → x ∈ U → IsOpen V → y ∈ V → (U ∩ V).Nonempty) :
    FilterBase (common x y) := by
  refine ⟨⟨_, univ, univ, isOpen_univ, trivial, isOpen_univ, trivial, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨U, V, hU, hx, hV, hy, rfl⟩
    exact h U V hU hx hV hy
  · rintro _ ⟨U, V, hU, hx, hV, hy, rfl⟩ _ ⟨U', V', hU', hx', hV', hy', rfl⟩
    exact ⟨_, ⟨U ∩ U', V ∩ V', hU.inter hU', ⟨hx, hx'⟩, hV.inter hV', ⟨hy, hy'⟩, rfl⟩,
      (inter_inter_inter_comm U U' V V').subset⟩

theorem hausdorff_unique [T2Space X] {𝓕 : Set (Set X)} (hp : Proper 𝓕) {x y : X}
    (hx : reaches 𝓕 x) (hy : reaches 𝓕 y) : x = y := by
  by_contra hne
  obtain ⟨U, V, hU, hV, hxU, hyV, hd⟩ := T2Space.t2 hne
  have h := hp.1.meet (hx U hU hxU) (hy V hV hyV)
  rw [hd.inter_eq] at h
  exact hp.2 h

/-- Two points without disjoint open sets around them are limits of one proper filter. -/
theorem exists_two_limits (h : ¬ T2Space X) :
    ∃ (x y : X) (𝓕 : Set (Set X)), x ≠ y ∧ Proper 𝓕 ∧ reaches 𝓕 x ∧ reaches 𝓕 y := by
  by_contra hno
  refine h ⟨fun x y hne => ?_⟩
  by_contra hs
  have hb : FilterBase (common x y) := common_base fun U V hU hx hV hy => by
    by_contra he
    exact hs ⟨U, V, hU, hV, hx, hy, disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 he)⟩
  refine hno ⟨x, y, _, hne, hb.proper, fun U hU hx => ?_, fun V hV hy => ?_⟩
  · exact ⟨_, ⟨U, univ, hU, hx, isOpen_univ, trivial, rfl⟩, inter_subset_left⟩
  · exact ⟨_, ⟨univ, V, isOpen_univ, trivial, hV, hy, rfl⟩, inter_subset_right⟩

theorem hausdorff_iff :
    T2Space X ↔ ∀ 𝓕, Proper 𝓕 → ∀ x y : X, reaches 𝓕 x → reaches 𝓕 y → x = y := by
  constructor
  · intro _ 𝓕 hp x y hx hy
    exact hausdorff_unique hp hx hy
  · intro h
    by_contra hn
    obtain ⟨x, y, 𝓕, hne, hp, hx, hy⟩ := exists_two_limits hn
    exact hne (h 𝓕 hp x y hx hy)

end General

/-! ### Step 4: initial topologies -/

theorem initial_iff {X : Type u} {I : Type v} {Y : I → Type w} [∀ i, TopologicalSpace (Y i)]
    {f : ∀ i, X → Y i} [σ : TopologicalSpace X] (hσ : Generates σ (pulled f))
    {𝓕 : Set (Set X)} (h𝓕 : Laws 𝓕) (x : X) :
    reaches 𝓕 x ↔ ∀ i, reaches (image (f i) 𝓕) (f i x) := by
  constructor
  · intro hx i
    have hc : Continuous (f i) := (initial_coarsest hσ).1 i
    exact reaches_image ((continuous_iff σ inferInstance (f i)).1 hc x) h𝓕 hx
  · intro h W hW hxW
    -- the finite intersections of the generating sets are a base
    obtain ⟨_, ⟨E, hE, hf, rfl⟩, hxE, hEW⟩ := hσ.2 W hW x hxW
    refine h𝓕.enlarge (sInter_mem h𝓕 hf fun S hS => ?_) hEW
    obtain ⟨i, U, hU, rfl⟩ := hE hS
    exact h i U hU (hxE _ hS)

/-- Certifies `top.filters.filters-suffice.proof`: (a) closure, (b) continuity at a point,
(c) Hausdorff spaces, (d) initial topologies and, as a case, products. -/
theorem filters_suffice :
    (∀ (X : Type u) [TopologicalSpace X] (A : Set X) (x : X),
      x ∈ closure A ↔ ∃ 𝓕, Proper 𝓕 ∧ A ∈ 𝓕 ∧ reaches 𝓕 x) ∧
    (∀ (X : Type u) (Y : Type v) [TX : TopologicalSpace X] [TY : TopologicalSpace Y] (f : X → Y)
      (x : X), ContAt TX TY f x ↔
        ∀ 𝓕, Proper 𝓕 → reaches 𝓕 x → reaches (image f 𝓕) (f x)) ∧
    (∀ (X : Type u) [TopologicalSpace X],
      T2Space X ↔ ∀ 𝓕, Proper 𝓕 → ∀ x y : X, reaches 𝓕 x → reaches 𝓕 y → x = y) ∧
    (∀ (X : Type u) (I : Type v) (Y : I → Type w) [∀ i, TopologicalSpace (Y i)] (f : ∀ i, X → Y i)
      [σ : TopologicalSpace X], Generates σ (pulled f) → ∀ 𝓕, Laws 𝓕 → ∀ x,
        (reaches 𝓕 x ↔ ∀ i, reaches (image (f i) 𝓕) (f i x))) ∧
    ∀ (I : Type v) (Y : I → Type w) [∀ i, TopologicalSpace (Y i)] (𝓕 : Set (Set (∀ i, Y i))),
      Laws 𝓕 → ∀ x, (reaches 𝓕 x ↔ ∀ i, reaches (image (fun y : ∀ j, Y j => y i) 𝓕) (x i)) :=
  ⟨fun _ _ => mem_closure_iff, fun _ _ _ _ => contAt_iff, fun _ _ => hausdorff_iff,
    fun _ _ _ _ _ _ hσ _ h𝓕 x => initial_iff hσ h𝓕 x,
    fun _ Y _ _ h𝓕 x => initial_iff (product_initial Y) h𝓕 x⟩

end Arche.Lessons.First.W4Topology.FiltersSuffice

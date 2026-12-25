import Arche.Lessons.First.W4Topology.FiltersSuffice
import Arche.Lessons.First.W4Topology.ManyCoordinates

set_option autoImplicit false

namespace Arche.Developments.CloseEnough.Claim2

/-!
Certificate for the claim `m2` of `dev.top.filters.filters-suffice.close-enough`, stated in
the section "Filters see everything".

Filters are families of sets: `FilterBase`, `Laws` (a filter), `Proper` (a proper filter),
`generatedBy`, `image f 𝓕` (all `V` with `f⁻¹(V)` in `𝓕`) and `reaches 𝓕 x` (every open set around
`x` belongs to `𝓕`) are the notions of the text; see also `Claim1`. `ContAt _ _ f x` says that the
inverse image of each neighbourhood of `f x` is a neighbourhood of `x`.

A picture is a function from the real numbers to `{0, 1}`, which is `Bool` with `1 = true`; the
pictures have the product topology. `A` is the set of the pictures with countably many lamps on, and
`one` is the picture with all lamps on.
-/

open Set _root_.Topology Arche.FilterNet
open Arche.Lessons.First.W4Topology.FilterBases Arche.Lessons.First.W4Topology.FiltersSuffice
open Arche.Lessons.First.W4Topology.AtAPoint Arche.Lessons.First.W4Topology.InitialFinal
open Arche.Lessons.First.W4Topology.ManyCoordinates (A one)

/-- The set `B_E` of all pictures in `A` in which the lamps of the finite set `E` are on. -/
def lit (E : Finset ℝ) : Set (ℝ → Bool) := {x | x ∈ A ∧ ∀ t ∈ E, x t = true}

/-- The family of all `B_E`. -/
def pictures : Set (Set (ℝ → Bool)) := {B | ∃ E, B = lit E}

/-- `σ` is the coarsest topology for which all `f i` are continuous. -/
def IsCoarsest {X I : Type*} {Y : I → Type*} [∀ i, TopologicalSpace (Y i)] (σ : TopologicalSpace X)
    (f : ∀ i, X → Y i) : Prop :=
  (∀ i, Continuous[σ, inferInstance] (f i)) ∧
    ∀ τ : TopologicalSpace X, (∀ i, Continuous[τ, inferInstance] (f i)) →
      ∀ U, IsOpen[σ] U → IsOpen[τ] U

theorem IsCoarsest.generates {X I : Type*} {Y : I → Type*} [∀ i, TopologicalSpace (Y i)]
    {σ : TopologicalSpace X} {f : ∀ i, X → Y i} (h : IsCoarsest σ f) : Generates σ (pulled f) :=
  generates_of_coarsest ((continuous_iff_pulled f σ).1 h.1) fun τ hτ =>
    h.2 τ ((continuous_iff_pulled f τ).2 hτ)

theorem lit_nonempty (E : Finset ℝ) : (lit E).Nonempty := by
  classical
  refine ⟨fun t => decide (t ∈ E), ?_, fun t ht => decide_eq_true ht⟩
  exact E.countable_toSet.mono fun t ht => of_decide_eq_true ht

theorem lit_inter [DecidableEq ℝ] (E E' : Finset ℝ) : lit E ∩ lit E' = lit (E ∪ E') := by
  ext x
  constructor
  · rintro ⟨h, h'⟩
    exact ⟨h.1, fun t ht => (Finset.mem_union.1 ht).elim (h.2 t) (h'.2 t)⟩
  · exact fun h => ⟨⟨h.1, fun t ht => h.2 t (Finset.mem_union_left _ ht)⟩,
      h.1, fun t ht => h.2 t (Finset.mem_union_right _ ht)⟩

theorem pictures_base : FilterBase pictures := by
  classical
  refine ⟨⟨_, ∅, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨E, rfl⟩
    exact lit_nonempty E
  · rintro _ ⟨E, rfl⟩ _ ⟨E', rfl⟩
    exact ⟨_, ⟨E ∪ E', rfl⟩, (lit_inter E E').symm.subset⟩

/-- For the coordinate `t` take the set `B_{t}`. -/
theorem pictures_reaches : reaches (generatedBy pictures) one := by
  refine (initial_iff (product_initial fun _ : ℝ => Bool) pictures_base.proper.1 one).2
    fun t V _ hV => ⟨_, ⟨{t}, rfl⟩, fun x hx => ?_⟩
  change x t ∈ V
  rw [hx.2 t (Finset.mem_singleton_self t)]
  exact hV

/-- The claim `m2`. -/
theorem certificate :
    -- the pictures: `A` are those with countably many lamps on, `one` has all lamps on
    ((∀ x : ℝ → Bool, x ∈ A ↔ {t | x t = true}.Countable) ∧ (∀ t, one t = true) ∧
      -- no `B_E` is empty, and `B_E ∩ B_E' = B_(E ∪ E')`
      (∀ E, (lit E).Nonempty) ∧
      (∀ E E' E'' : Finset ℝ, (E'' : Set ℝ) = E ∪ E' → lit E ∩ lit E' = lit E'') ∧
      -- they form a filter base, and its filter contains `A` and converges to `one`
      FilterBase pictures ∧ Proper (generatedBy pictures) ∧ A ∈ generatedBy pictures ∧
      reaches (generatedBy pictures) one) ∧
    -- `x` lies in the closure of `A` iff some proper filter that contains `A` converges to `x`
    (∀ (X : Type*) [TopologicalSpace X] (A : Set X) (x : X),
      x ∈ closure A ↔ ∃ 𝓕, Proper 𝓕 ∧ A ∈ 𝓕 ∧ reaches 𝓕 x) ∧
    -- `f` is continuous at `x` iff `f_* 𝓕` converges to `f x` for every proper filter `𝓕` that
    -- converges to `x`
    (∀ (X Y : Type*) [TX : TopologicalSpace X] [TY : TopologicalSpace Y] (f : X → Y) (x : X),
      ContAt TX TY f x ↔ ∀ 𝓕, Proper 𝓕 → reaches 𝓕 x → reaches (image f 𝓕) (f x)) ∧
    -- any two points have disjoint open sets around them iff no proper filter converges to two
    -- different points
    (∀ (X : Type*) [TopologicalSpace X],
      (∀ x y : X, x ≠ y → ∃ U V, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧ U ∩ V = ∅) ↔
        ¬ ∃ 𝓕, Proper 𝓕 ∧ ∃ x y : X, x ≠ y ∧ reaches 𝓕 x ∧ reaches 𝓕 y) ∧
    -- if `X` has the coarsest topology for which the `f i` are continuous, a filter converges to `x`
    -- iff all its images converge to the `f i x`
    (∀ (X I : Type*) (Y : I → Type*) [∀ i, TopologicalSpace (Y i)] (f : ∀ i, X → Y i)
      [σ : TopologicalSpace X], IsCoarsest σ f → ∀ 𝓕, Laws 𝓕 → ∀ x,
        (reaches 𝓕 x ↔ ∀ i, reaches (image (f i) 𝓕) (f i x))) ∧
    -- a product has the coarsest topology for its coordinates, and so the same holds there
    (∀ (I : Type*) (Y : I → Type*) [∀ i, TopologicalSpace (Y i)],
      IsCoarsest (inferInstance : TopologicalSpace (∀ i, Y i)) (fun i (x : ∀ j, Y j) => x i) ∧
      ∀ 𝓕 : Set (Set (∀ i, Y i)), Laws 𝓕 → ∀ x,
        (reaches 𝓕 x ↔ ∀ i, reaches (image (fun y : ∀ j, Y j => y i) 𝓕) (x i))) := by
  classical
  refine ⟨⟨fun _ => Iff.rfl, fun _ => rfl, lit_nonempty, fun E E' E'' h => ?_, pictures_base,
    pictures_base.proper, ⟨_, ⟨∅, rfl⟩, fun x hx => hx.1⟩, pictures_reaches⟩,
    fun X _ => mem_closure_iff, fun X Y _ _ => contAt_iff, fun X _ => ?_,
    fun X I Y _ f σ hσ 𝓕 h𝓕 x => initial_iff hσ.generates h𝓕 x,
    fun I Y _ => ⟨initial_coarsest (product_initial Y),
      fun 𝓕 h𝓕 x => initial_iff (product_initial Y) h𝓕 x⟩⟩
  · rw [lit_inter]
    congr 1
    apply Finset.coe_injective
    rw [h, Finset.coe_union]
  · have h2 : (∀ x y : X, x ≠ y → ∃ U V, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧ U ∩ V = ∅) ↔
        T2Space X := by
      simp only [t2Space_iff, Pairwise, disjoint_iff_inter_eq_empty]
    rw [h2, hausdorff_iff]
    constructor
    · rintro h ⟨𝓕, hp, x, y, hne, hx, hy⟩
      exact hne (h 𝓕 hp x y hx hy)
    · intro h 𝓕 hp x y hx hy
      by_contra hne
      exact h ⟨𝓕, hp, x, y, hne, hx, hy⟩

end Arche.Developments.CloseEnough.Claim2

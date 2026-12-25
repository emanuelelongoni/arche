import Arche.Lessons.First.W4Topology.HomeomorphismTests
import Mathlib.Topology.Constructions
import Mathlib.Tactic

/-!
# Disjoint unions of spaces

Certifies `top.built.sum-map.proof`. The disjoint union is the type `Σ j, X j` with Mathlib's
topology. The lemma `isOpen_iff` says that this is the topology of `top.built.sum`: a set is
open if its inverse image in each piece is open.
-/

namespace Arche.Lessons.First.W4Topology.Sums

open Function Set
open HomeomorphismTests (IsHomeo isHomeo_iff_open)

/-- An embedding as in `top.infinity.embedding`: an injective function such that the open sets
of the source are precisely the inverse images of the open sets of the target. -/
def IsEmb {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (i : X → Y) : Prop :=
  Injective i ∧ ∀ V : Set X, IsOpen V ↔ ∃ U : Set Y, IsOpen U ∧ i ⁻¹' U = V

section
variable {J : Type*} {X : J → Type*} [∀ j, TopologicalSpace (X j)]

/-- The map `i_j` of the piece with the label `j` into the disjoint union. -/
def incl (j : J) (x : X j) : Σ j, X j := ⟨j, x⟩

/-- The definition of the topology in `top.built.sum`. -/
lemma isOpen_iff (U : Set (Σ j, X j)) : IsOpen U ↔ ∀ j, IsOpen (incl j ⁻¹' U) :=
  isOpen_sigma_iff

omit [∀ j, TopologicalSpace (X j)] in
/-- Step 1: `i_j` is injective. -/
lemma incl_injective (j : J) : Injective (incl (X := X) j) := by
  intro x y h
  exact eq_of_heq (Sigma.mk.inj h).2

omit [∀ j, TopologicalSpace (X j)] in
/-- Step 1: the inverse image of `i_j(V)` in `X_j` is `V`. -/
lemma preimage_same (j : J) (V : Set (X j)) : incl j ⁻¹' (incl j '' V) = V :=
  preimage_image_eq V (incl_injective j)

omit [∀ j, TopologicalSpace (X j)] in
/-- Step 1: the inverse image of `i_j(V)` in another piece is empty. -/
lemma preimage_other {j k : J} (h : k ≠ j) (V : Set (X j)) :
    incl (X := X) k ⁻¹' (incl j '' V) = ∅ := by
  ext x
  simp only [mem_preimage, mem_image, mem_empty_iff_false, iff_false]
  rintro ⟨y, -, hy⟩
  exact h (congrArg Sigma.fst hy).symm

/-- Step 1: `i_j(V)` is open for an open `V`. -/
lemma isOpen_image (j : J) {V : Set (X j)} (hV : IsOpen V) : IsOpen (incl (X := X) j '' V) := by
  rw [isOpen_iff]
  intro k
  by_cases h : k = j
  · subst h
    rwa [preimage_same]
  · rw [preimage_other h]
    exact isOpen_empty

/-- Step 1: `i_j` is an embedding. -/
lemma incl_embedding (j : J) : IsEmb (incl (X := X) j) := by
  refine ⟨incl_injective j, fun V => ⟨fun hV => ?_, ?_⟩⟩
  · exact ⟨incl j '' V, isOpen_image j hV, preimage_same j V⟩
  · rintro ⟨U, hU, rfl⟩
    exact (isOpen_iff U).1 hU j

/-- Step 1: the image of a piece is open. -/
lemma isOpen_range (j : J) : IsOpen (range (incl (X := X) j)) := by
  rw [← image_univ]
  exact isOpen_image j isOpen_univ

omit [∀ j, TopologicalSpace (X j)] in
/-- Step 1: the complement of a piece is the union of the other pieces. -/
lemma compl_range (j : J) :
    (range (incl (X := X) j))ᶜ = ⋃ k : {k // k ≠ j}, range (incl (X := X) k.1) := by
  ext ⟨k, x⟩
  simp only [mem_compl_iff, mem_iUnion]
  constructor
  · intro h
    refine ⟨⟨k, ?_⟩, x, rfl⟩
    rintro rfl
    exact h ⟨x, rfl⟩
  · rintro ⟨⟨l, hl⟩, y, hy⟩ ⟨z, hz⟩
    exact hl ((congrArg Sigma.fst hy).trans (congrArg Sigma.fst hz).symm)

/-- Step 1: the image of a piece is closed. -/
lemma isClosed_range (j : J) : IsClosed (range (incl (X := X) j)) := by
  rw [← isOpen_compl_iff, compl_range]
  exact isOpen_iUnion fun k => isOpen_range k.1

/-- Step 2: the test for maps out of the disjoint union. -/
lemma continuous_iff {Z : Type*} [TopologicalSpace Z] (k : (Σ j, X j) → Z) :
    Continuous k ↔ ∀ j, Continuous (k ∘ incl j) := by
  have key : ∀ V : Set Z, IsOpen (k ⁻¹' V) ↔ ∀ j, IsOpen ((k ∘ incl j) ⁻¹' V) :=
    fun V => isOpen_iff _
  constructor
  · intro h j
    exact continuous_def.2 fun V hV => (key V).1 (hV.preimage h) j
  · intro h
    exact continuous_def.2 fun V hV => (key V).2 fun j => hV.preimage (h j)

omit [∀ j, TopologicalSpace (X j)] in
/-- Step 2: the only function with the given restrictions is `(j, x) ↦ k_j(x)`. -/
lemma existsUnique_map {Z : Type*} (k : ∀ j, X j → Z) :
    ∃! h : (Σ j, X j) → Z, ∀ j, h ∘ incl j = k j :=
  ⟨fun p => k p.1 p.2, fun _ => rfl, fun _ hh => funext fun p => congrFun (hh p.1) p.2⟩

end

section
variable {J X : Type*} [TopologicalSpace X] (A : J → Set X)

/-- The map `(j, x) ↦ x` of Step 3. -/
def collect (p : Σ j, A j) : X := p.2.1

omit [TopologicalSpace X] in
/-- Step 3: each point lies in exactly one `A_j`. -/
lemma collect_bijective (hc : ⋃ j, A j = univ) (hd : ∀ j k, j ≠ k → A j ∩ A k = ∅) :
    Bijective (collect A) := by
  constructor
  · rintro ⟨j, x, hx⟩ ⟨k, y, hy⟩ (rfl : x = y)
    have : j = k := by
      by_contra h
      have hm : x ∈ A j ∩ A k := ⟨hx, hy⟩
      rw [hd j k h] at hm
      exact hm
    subst this
    rfl
  · intro x
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hc ▸ mem_univ x : x ∈ ⋃ j, A j)
    exact ⟨⟨j, x, hj⟩, rfl⟩

/-- Step 3: on each piece the map is the inclusion. -/
lemma collect_continuous : Continuous (collect A) :=
  (continuous_iff _).2 fun _ => continuous_subtypeVal

omit [TopologicalSpace X] in
/-- Step 3: the image of `U` is the union of the sets `V_j`. -/
lemma image_collect (U : Set (Σ j, A j)) :
    collect A '' U = ⋃ j, Subtype.val '' (incl (X := fun j => A j) j ⁻¹' U) := by
  ext x
  simp only [mem_iUnion]
  constructor
  · rintro ⟨⟨j, y⟩, hy, rfl⟩
    exact ⟨j, y, hy, rfl⟩
  · rintro ⟨j, y, hy, rfl⟩
    exact ⟨⟨j, y⟩, hy, rfl⟩

/-- Step 3: the map is open. Each `V_j` is `W ∩ A_j` for an open set `W` of `X`. -/
lemma collect_open (ho : ∀ j, IsOpen (A j)) (U : Set (Σ j, A j)) (hU : IsOpen U) :
    IsOpen (collect A '' U) := by
  rw [image_collect]
  refine isOpen_iUnion fun j => ?_
  obtain ⟨W, hW, h⟩ := isOpen_induced_iff.1 ((isOpen_iff U).1 hU j)
  rw [← h, Subtype.image_preimage_coe]
  exact (ho j).inter hW

/-- Step 3. -/
lemma collect_isHomeo (ho : ∀ j, IsOpen (A j)) (hc : ⋃ j, A j = univ)
    (hd : ∀ j k, j ≠ k → A j ∩ A k = ∅) : IsHomeo (collect A) :=
  (isHomeo_iff_open (collect_continuous A) (collect_bijective A hc hd)).2 (collect_open A ho)

end

/-- Certifies `top.built.sum-map.proof`: parts (a), (b), (c). -/
theorem sum_map :
    (∀ (J : Type*) (X : J → Type*) [∀ j, TopologicalSpace (X j)] (j : J),
      IsEmb (incl (X := X) j) ∧ IsOpen (range (incl (X := X) j)) ∧
        IsClosed (range (incl (X := X) j))) ∧
    (∀ (J : Type*) (X : J → Type*) [∀ j, TopologicalSpace (X j)] (Z : Type*)
      [TopologicalSpace Z],
      (∀ k : (Σ j, X j) → Z, Continuous k ↔ ∀ j, Continuous (k ∘ incl j)) ∧
      ∀ k : ∀ j, X j → Z, (∀ j, Continuous (k j)) →
        ∃! h : (Σ j, X j) → Z, Continuous h ∧ ∀ j, h ∘ incl j = k j) ∧
    (∀ (J X : Type*) [TopologicalSpace X] (A : J → Set X), (∀ j, IsOpen (A j)) →
      ⋃ j, A j = univ → (∀ j k, j ≠ k → A j ∩ A k = ∅) →
        IsHomeo (fun p : Σ j, A j => (p.2 : X))) := by
  refine ⟨fun J X _ j => ⟨incl_embedding j, isOpen_range j, isClosed_range j⟩,
    fun J X _ Z _ => ⟨continuous_iff, fun k hk => ?_⟩,
    fun J X _ A ho hc hd => collect_isHomeo A ho hc hd⟩
  obtain ⟨h, hh, hu⟩ := existsUnique_map k
  refine ⟨h, ⟨(continuous_iff h).2 fun j => ?_, hh⟩, fun h' hh' => hu h' hh'.2⟩
  rw [hh j]
  exact hk j

end Arche.Lessons.First.W4Topology.Sums

import Arche.Lessons.First.W1Maps.InheritedQuotients

/-!
Certificates for `grp.order.classes-equal-or-disjoint.proof-common-element-links-the-classes` and
`grp.order.generated-equivalence.proof-intersect-from-above`. The class `[x]` is the literal set
`cls r x = {y | r x y}`.
-/

set_option autoImplicit false

namespace Arche.Lessons.First.W1Maps.InheritedClasses

open Arche.Lessons.Order.Partitions

universe u

variable {X : Type u}

/-! ### One common element links the classes

Each step assumes only the laws that it uses. -/

/-- Step 1, one inclusion: `x ∼ y` gives `[y] ⊆ [x]`, by transitivity. -/
theorem class_subset {r : X → X → Prop} (trans : ∀ x y z, r x y → r y z → r x z) {x y : X}
    (xy : r x y) : cls r y ⊆ cls r x := by
  intro z (yz : r y z)
  exact trans x y z xy yz

/-- Step 1. Related elements have the same class. -/
theorem class_eq {r : X → X → Prop} (symm : ∀ x y, r x y → r y x)
    (trans : ∀ x y z, r x y → r y z → r x z) {x y : X} (xy : r x y) : cls r x = cls r y :=
  Set.Subset.antisymm (class_subset trans (symm x y xy)) (class_subset trans xy)

/-- Step 2. Equal classes have a common element, namely `y`. -/
theorem common_of_eq {r : X → X → Prop} (refl : ∀ x, r x x) {x y : X}
    (e : cls r x = cls r y) : (cls r x ∩ cls r y).Nonempty := by
  have hy : y ∈ cls r y := refl y
  exact ⟨y, e ▸ hy, hy⟩

/-- Step 3. If two classes have a common element, then `x ∼ y`. -/
theorem related_of_common {r : X → X → Prop} (symm : ∀ x y, r x y → r y x)
    (trans : ∀ x y z, r x y → r y z → r x z) {x y : X}
    (h : (cls r x ∩ cls r y).Nonempty) : r x y := by
  obtain ⟨z, xz, yz⟩ := h
  have zy : r z y := symm y z yz
  exact trans x z y xz zy

/-- **grp.order.classes-equal-or-disjoint.proof-common-element-links-the-classes.** The three
statements are equivalent, by the cycle 1 ⇒ 2 ⇒ 3 ⇒ 1, and two classes are equal or disjoint. -/
theorem classes_equal_or_disjoint {r : X → X → Prop} (h : Equivalence r) (x y : X) :
    [r x y, {z | r x z} = {z | r y z}, {z | r x z} ∩ {z | r y z} ≠ ∅].TFAE ∧
    ({z | r x z} = {z | r y z} ∨ {z | r x z} ∩ {z | r y z} = ∅) := by
  have symm : ∀ x y, r x y → r y x := fun _ _ => h.symm
  have trans : ∀ x y z, r x y → r y z → r x z := fun _ _ _ => h.trans
  have s1 : r x y → cls r x = cls r y := class_eq symm trans
  have s2 : cls r x = cls r y → cls r x ∩ cls r y ≠ ∅ := fun e => (common_of_eq h.refl e).ne_empty
  have s3 : cls r x ∩ cls r y ≠ ∅ → r x y := fun ne =>
    related_of_common symm trans (Set.ne_empty_iff_nonempty.mp ne)
  constructor
  · tfae_have 1 → 2 := s1
    tfae_have 2 → 3 := s2
    tfae_have 3 → 1 := s3
    tfae_finish
  · by_cases meet : cls r x ∩ cls r y = ∅
    · exact Or.inr meet
    · exact Or.inl (s1 (s3 meet))

/-! ### The intersection of all equivalence relations that contain the given pairs -/

/-- The intersection of a family of relations: `x E y` when `x T y` for every `T` in `F`. -/
def meet (F : Set (X → X → Prop)) (x y : X) : Prop := ∀ T ∈ F, T x y

/-- The family of all equivalence relations on `X` that contain `R`. -/
def above (R : X → X → Prop) : Set (X → X → Prop) :=
  {T | Equivalence T ∧ ∀ x y, R x y → T x y}

/-- Step 1. Each law holds in the intersection because it holds in every member. That the family
is not empty is not used. -/
theorem meet_equivalence {F : Set (X → X → Prop)} (hF : ∀ T ∈ F, Equivalence T) :
    Equivalence (meet F) where
  refl x := fun T hT => (hF T hT).refl x
  symm xy := fun T hT => (hF T hT).symm (xy T hT)
  trans xy yz := fun T hT => (hF T hT).trans (xy T hT) (yz T hT)

/-- Step 2. The family is not empty: the relation that holds for every pair is a member. -/
theorem above_nonempty (R : X → X → Prop) : (above R).Nonempty :=
  ⟨fun _ _ => True, ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩,
    fun _ _ _ => trivial⟩

/-- Step 2. Every member contains `R`, so the intersection does. -/
theorem meet_contains (R : X → X → Prop) (x y : X) (h : R x y) : meet (above R) x y :=
  fun _ hT => hT.2 x y h

/-- Step 2. The intersection is contained in every member. -/
theorem meet_below {R T : X → X → Prop} (hT : T ∈ above R) (x y : X)
    (h : meet (above R) x y) : T x y := h T hT

/-- **grp.order.generated-equivalence.proof-intersect-from-above.** Statements 1 to 3 of
`grp.order.generated-equivalence`, which are also the statement
`grp.order.generated-equivalence-by-intersection`. -/
theorem generated_by_intersection (X : Type u) :
    -- 1. the intersection of a non-empty family of equivalence relations is one
    (∀ F : Set (X → X → Prop), F.Nonempty → (∀ T ∈ F, Equivalence T) →
      Equivalence fun x y => ∀ T ∈ F, T x y) ∧
    ∀ R : X → X → Prop,
      -- 2. there is exactly one smallest equivalence relation containing `R`
      (∃! S : X → X → Prop, Equivalence S ∧ (∀ x y, R x y → S x y) ∧
        ∀ T : X → X → Prop, Equivalence T → (∀ x y, R x y → T x y) → ∀ x y, S x y → T x y) ∧
      -- 3. it is the intersection of all equivalence relations containing `R`
      ∀ S : X → X → Prop, (Equivalence S ∧ (∀ x y, R x y → S x y) ∧
        ∀ T : X → X → Prop, Equivalence T → (∀ x y, R x y → T x y) → ∀ x y, S x y → T x y) →
        S = fun x y => ∀ T : X → X → Prop, Equivalence T ∧ (∀ x y, R x y → T x y) → T x y := by
  have one : ∀ F : Set (X → X → Prop), F.Nonempty → (∀ T ∈ F, Equivalence T) →
      Equivalence (meet F) := fun _ _ hF => meet_equivalence hF
  refine ⟨one, fun R => ?_⟩
  have E : InheritedQuotients.IsLeast R (meet (above R)) :=
    ⟨one _ (above_nonempty R) fun _ hT => hT.1, meet_contains R,
      fun _ hT hR => meet_below ⟨hT, hR⟩⟩
  -- two smallest ones contain each other
  have same : ∀ S, InheritedQuotients.IsLeast R S → S = meet (above R) := fun S hS =>
    funext fun x => funext fun y => propext
      ⟨hS.2.2 _ E.1 E.2.1 x y, E.2.2 _ hS.1 hS.2.1 x y⟩
  exact ⟨⟨_, E, same⟩, same⟩

end Arche.Lessons.First.W1Maps.InheritedClasses

import Mathlib

set_option autoImplicit false

namespace Arche.Lessons.Order.Partitions

universe u

variable {X : Type u} {r s : X → X → Prop} {P : Set (Set X)}

/-- grp.order.partition, three conditions used in classes-form-a-partition. -/
structure IsPartition (P : Set (Set X)) : Prop where
  nonempty : ∀ B ∈ P, B.Nonempty
  disjoint : ∀ B ∈ P, ∀ C ∈ P, B ≠ C → Disjoint B C
  cover : ⋃₀ P = Set.univ

/-- grp.order.equivalence-relation, class in classes-form-a-partition. -/
def cls (r : X → X → Prop) (x : X) : Set X := {y | r x y}

/-- grp.order.equivalence-relation, family in classes-form-a-partition. -/
def classes (r : X → X → Prop) : Set (Set X) := {C | ∃ x, C = cls r x}

/-- grp.order.equivalence-and-partition, part 2 (same-block). -/
def sameBlock (P : Set (Set X)) (x y : X) : Prop := ∃ B ∈ P, x ∈ B ∧ y ∈ B

/-- grp.order.partition, refinement in part 4. -/
def Refines (P Q : Set (Set X)) : Prop := ∀ B ∈ P, ∃ C ∈ Q, B ⊆ C

/-- grp.order.classes-equal-or-disjoint.proof-common-element-links-the-classes,
steps 3 ⇒ 1 ⇒ 2 from a common point. -/
theorem equal_or_disjoint (h : Equivalence r) (x y : X) :
    cls r x = cls r y ∨ Disjoint (cls r x) (cls r y) := by
  by_cases meet : (cls r x ∩ cls r y).Nonempty
  · obtain ⟨z, hx, hy⟩ := meet
    have xy : r x y := h.trans (show r x z from hx) (h.symm hy)
    have back : cls r y ⊆ cls r x := fun _ hz => h.trans xy hz
    exact Or.inl (Set.Subset.antisymm (fun _ hz => h.trans (h.symm xy) hz) back)
  · exact Or.inr (Set.disjoint_left.mpr fun z hx hy => meet ⟨z, hx, hy⟩)

/-- grp.order.equivalence-and-partition.proof-classes-are-blocks, classes-form-a-partition. -/
theorem classes_form_a_partition (h : Equivalence r) : IsPartition (classes r) where
  nonempty := by
    rintro _ ⟨x, rfl⟩
    exact ⟨x, h.refl x⟩
  disjoint := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ ne
    exact (equal_or_disjoint h x y).resolve_left ne
  cover := by
    apply Set.eq_univ_of_forall
    intro x
    exact Set.mem_sUnion.mpr ⟨cls r x, ⟨x, rfl⟩, h.refl x⟩

/-- grp.order.equivalence-and-partition.proof-classes-are-blocks, one-block. -/
theorem one_block (h : IsPartition P) (x : X) : ∃! B, B ∈ P ∧ x ∈ B := by
  have hx : x ∈ ⋃₀ P := h.cover.symm ▸ (Set.mem_univ x)
  obtain ⟨B, hb, xb⟩ := Set.mem_sUnion.mp hx
  refine ⟨B, ⟨hb, xb⟩, ?_⟩
  rintro C ⟨hc, xc⟩
  by_contra ne
  exact Set.disjoint_left.mp (h.disjoint C hc B hb ne) xc xb

/-- grp.order.equivalence-and-partition.proof-classes-are-blocks, same-block. -/
theorem same_block (h : IsPartition P) : Equivalence (sameBlock P) where
  refl x := by
    obtain ⟨B, hb, xb⟩ := (one_block h x).exists
    exact ⟨B, hb, xb, xb⟩
  symm := by
    rintro x y ⟨B, hb, xb, yb⟩
    exact ⟨B, hb, yb, xb⟩
  trans := by
    rintro x y z ⟨B, hb, xb, yb⟩ ⟨C, hc, yc, zc⟩
    have e : B = C := (one_block h y).unique ⟨hb, yb⟩ ⟨hc, yc⟩
    exact ⟨B, hb, xb, e.symm ▸ zc⟩

/-- grp.order.equivalence-and-partition.proof-classes-are-blocks, class-is-block. -/
theorem class_is_block (h : IsPartition P) {B : Set X} (hb : B ∈ P)
    {x : X} (xb : x ∈ B) : cls (sameBlock P) x = B := by
  have incl : B ⊆ cls (sameBlock P) x := fun _ yb => ⟨B, hb, xb, yb⟩
  refine Set.Subset.antisymm ?_ incl
  rintro y ⟨C, hc, xc, yc⟩
  have e : C = B := (one_block h x).unique ⟨hc, xc⟩ ⟨hb, xb⟩
  exact e ▸ yc

/-- grp.order.equivalence-and-partition.proof-classes-are-blocks, classes-are-blocks. -/
theorem classes_are_blocks (h : IsPartition P) : classes (sameBlock P) = P := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, rfl⟩
    obtain ⟨B, hb, xb⟩ := (one_block h x).exists
    exact (class_is_block h hb xb).symm ▸ hb
  · intro B hb
    obtain ⟨x, xb⟩ := h.nonempty B hb
    exact ⟨x, (class_is_block h hb xb).symm⟩

/-- grp.order.equivalence-and-partition.proof-classes-are-blocks, empty-carrier. -/
theorem empty_carrier (X : Type u) [IsEmpty X] :
    (∀ P : Set (Set X), IsPartition P ↔ P = ∅) ∧
    (∀ r : X → X → Prop, classes r = ∅) ∧
    (∀ P : Set (Set X), IsPartition P → classes (sameBlock P) = P) := by
  have only (P : Set (Set X)) : IsPartition P ↔ P = ∅ := by
    constructor
    · intro h
      apply Set.eq_empty_of_forall_notMem
      intro B hb
      obtain ⟨x, _⟩ := h.nonempty B hb
      exact isEmptyElim x
    · rintro rfl
      exact ⟨fun _ hb => False.elim hb, fun _ hb => False.elim hb,
        Set.eq_univ_of_forall fun x => isEmptyElim x⟩
  have none (t : X → X → Prop) : classes t = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro _ ⟨x, _⟩
    exact isEmptyElim x
  exact ⟨only, none, fun P h => (none (sameBlock P)).trans ((only P).mp h).symm⟩

/-- grp.order.equivalence-and-partition.proof-classes-are-blocks, relation-recovered, shared with refinement. -/
theorem related_in_class (h : Equivalence r) {C : Set X} (hc : C ∈ classes r)
    {x y : X} (hx : x ∈ C) (hy : y ∈ C) : r x y := by
  obtain ⟨z, rfl⟩ := hc
  exact h.trans (h.symm (show r z x from hx)) hy

/-- grp.order.equivalence-and-partition.proof-classes-are-blocks, relation-recovered. -/
theorem relation_recovered (h : Equivalence r) : sameBlock (classes r) = r := by
  funext x y
  apply propext
  constructor
  · rintro ⟨C, hc, hx, hy⟩
    exact related_in_class h hc hx hy
  · intro xy
    exact ⟨cls r x, ⟨x, rfl⟩, h.refl x, xy⟩

/-- grp.order.equivalence-and-partition.proof-classes-are-blocks, relation-recovered, forward rule. -/
def toPartition (t : {r : X → X → Prop // Equivalence r}) :
    {P : Set (Set X) // IsPartition P} := ⟨classes t.val, classes_form_a_partition t.property⟩

/-- grp.order.equivalence-and-partition.proof-classes-are-blocks, relation-recovered, reverse rule. -/
def toRelation (p : {P : Set (Set X) // IsPartition P}) :
    {r : X → X → Prop // Equivalence r} := ⟨sameBlock p.val, same_block p.property⟩

/-- grp.order.equivalence-and-partition.proof-classes-are-blocks, relation-recovered, both composites and bijections. -/
theorem inverse_rules (X : Type u) :
    Function.LeftInverse toRelation (toPartition (X := X)) ∧
    Function.RightInverse toRelation (toPartition (X := X)) ∧
    Function.Bijective (toPartition (X := X)) ∧ Function.Bijective (toRelation (X := X)) := by
  have l : Function.LeftInverse toRelation (toPartition (X := X)) :=
    fun t => Subtype.ext (relation_recovered t.property)
  have k : Function.LeftInverse toPartition (toRelation (X := X)) :=
    fun p => Subtype.ext (classes_are_blocks p.property)
  exact ⟨l, k, ⟨l.injective, fun p => ⟨_, k p⟩⟩, ⟨k.injective, fun t => ⟨_, l t⟩⟩⟩

/-- grp.order.equivalence-and-partition.proof-classes-are-blocks, refinement. -/
theorem refinement (h : Equivalence r) (g : Equivalence s) :
    (∀ x y, r x y → s x y) ↔ Refines (classes r) (classes s) := by
  constructor
  · rintro incl _ ⟨x, rfl⟩
    exact ⟨cls s x, ⟨x, rfl⟩, fun y hy => incl x y hy⟩
  · intro ref x y xy
    obtain ⟨C, hc, sub⟩ := ref (cls r x) ⟨x, rfl⟩
    exact related_in_class g hc (sub (h.refl x)) (sub xy)

/-- grp.order.equivalence-and-partition, parts 1–4 by grp.order.equivalence-and-partition.proof-classes-are-blocks. -/
theorem equivalences_are_partitions (X : Type u) :
    (∀ r : X → X → Prop, Equivalence r → IsPartition (classes r)) ∧
    (∀ P : Set (Set X), IsPartition P →
      Equivalence (sameBlock P) ∧ classes (sameBlock P) = P) ∧
    (Function.LeftInverse toRelation (toPartition (X := X)) ∧
      Function.RightInverse toRelation (toPartition (X := X)) ∧
      Function.Bijective (toPartition (X := X)) ∧ Function.Bijective (toRelation (X := X))) ∧
    (∀ r s : X → X → Prop, Equivalence r → Equivalence s →
      ((∀ x y, r x y → s x y) ↔ Refines (classes r) (classes s))) :=
  ⟨fun _ h => classes_form_a_partition h, fun _ h => ⟨same_block h, classes_are_blocks h⟩,
    inverse_rules X, fun _ _ h g => refinement h g⟩

end Arche.Lessons.Order.Partitions

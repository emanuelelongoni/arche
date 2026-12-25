import Mathlib.Data.Set.Lattice.Image
import Mathlib.Tactic

/-! Images, preimages and the operations on sets, by chasing one element. -/

set_option autoImplicit false

namespace Arche.Lessons.First.W1Maps.InheritedImages

open Function

universe u v w

variable {X : Type u} {Y : Type v} {I : Type w}

theorem preimage_union (f : X → Y) (B : I → Set Y) :
    f ⁻¹' (⋃ i, B i) = ⋃ i, f ⁻¹' B i := by
  ext x
  calc
    x ∈ f ⁻¹' (⋃ i, B i) ↔ f x ∈ ⋃ i, B i := Iff.rfl
    _ ↔ ∃ i, f x ∈ B i := Set.mem_iUnion
    _ ↔ ∃ i, x ∈ f ⁻¹' B i := Iff.rfl
    _ ↔ x ∈ ⋃ i, f ⁻¹' B i := Set.mem_iUnion.symm

theorem preimage_inter (f : X → Y) (B : I → Set Y) :
    f ⁻¹' (⋂ i, B i) = ⋂ i, f ⁻¹' B i := by
  ext x
  calc
    x ∈ f ⁻¹' (⋂ i, B i) ↔ f x ∈ ⋂ i, B i := Iff.rfl
    _ ↔ ∀ i, f x ∈ B i := Set.mem_iInter
    _ ↔ ∀ i, x ∈ f ⁻¹' B i := Iff.rfl
    _ ↔ x ∈ ⋂ i, f ⁻¹' B i := Set.mem_iInter.symm

theorem preimage_complement (f : X → Y) (B : Set Y) :
    f ⁻¹' (Set.univ \ B) = Set.univ \ f ⁻¹' B := by
  ext x
  calc
    x ∈ f ⁻¹' (Set.univ \ B) ↔ f x ∉ B := ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩
    _ ↔ x ∉ f ⁻¹' B := Iff.rfl
    _ ↔ x ∈ Set.univ \ f ⁻¹' B := ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩

/-- The two existential quantifiers are exchanged. -/
theorem image_union (f : X → Y) (A : I → Set X) : f '' (⋃ i, A i) = ⋃ i, f '' A i := by
  ext y
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha
    exact Set.mem_iUnion.mpr ⟨i, a, hi, rfl⟩
  · intro hy
    obtain ⟨i, a, hi, rfl⟩ := Set.mem_iUnion.mp hy
    exact ⟨a, Set.mem_iUnion.mpr ⟨i, hi⟩, rfl⟩

theorem image_inter_subset (f : X → Y) (A : I → Set X) :
    f '' (⋂ i, A i) ⊆ ⋂ i, f '' A i := by
  rintro _ ⟨a, ha, rfl⟩
  exact Set.mem_iInter.mpr fun i => ⟨a, Set.mem_iInter.mp ha i, rfl⟩

/-- The easy half for two sets, as in statement 2. -/
theorem image_inter_pair (f : X → Y) (A A' : Set X) : f '' (A ∩ A') ⊆ f '' A ∩ f '' A' := by
  rintro _ ⟨a, ⟨h, h'⟩, rfl⟩
  exact ⟨⟨a, h, rfl⟩, ⟨a, h', rfl⟩⟩

/-- Statement 3. -/
theorem image_inter_iff (f : X → Y) :
    (∀ A A' : Set X, f '' (A ∩ A') = f '' A ∩ f '' A') ↔ Injective f := by
  constructor
  · -- if `f x = f x'` with `x ≠ x'`, the two singletons break the law
    intro law x x' e
    by_contra ne
    have empty : f '' ({x} ∩ {x'}) = ∅ := by
      have : ({x} ∩ {x'} : Set X) = ∅ := by
        ext z
        constructor
        · rintro ⟨hz, hz'⟩
          exact ne ((show z = x from hz).symm.trans hz')
        · exact False.elim
      rw [this, Set.image_empty]
    have mem : f x ∈ f '' {x} ∩ f '' {x'} := ⟨⟨x, rfl, rfl⟩, ⟨x', rfl, e.symm⟩⟩
    rw [← law, empty] at mem
    exact mem
  · intro inj A A'
    refine Set.Subset.antisymm (image_inter_pair f A A') ?_
    rintro y ⟨⟨a, ha, rfl⟩, ⟨a', ha', e⟩⟩
    have same : a' = a := inj e
    exact ⟨a, ⟨ha, same ▸ ha'⟩, rfl⟩

/-- grp.order.image-and-preimage.proof-chase-one-element. -/
theorem image_and_preimage (f : X → Y) [Nonempty I] (B : I → Set Y) (A : I → Set X) :
    (f ⁻¹' (⋃ i, B i) = ⋃ i, f ⁻¹' B i ∧ f ⁻¹' (⋂ i, B i) = ⋂ i, f ⁻¹' B i ∧
      ∀ C : Set Y, f ⁻¹' (Set.univ \ C) = Set.univ \ f ⁻¹' C) ∧
    (f '' (⋃ i, A i) = ⋃ i, f '' A i ∧ f '' (⋂ i, A i) ⊆ ⋂ i, f '' A i) ∧
    ((∀ A A' : Set X, f '' (A ∩ A') = f '' A ∩ f '' A') ↔ Injective f) :=
  ⟨⟨preimage_union f B, preimage_inter f B, preimage_complement f⟩,
    ⟨image_union f A, image_inter_subset f A⟩, image_inter_iff f⟩

/-- The set `{1, 2}`. -/
abbrev Two := {n : ℕ // n = 1 ∨ n = 2}

/-- The set `{0}`. -/
abbrev Zero := {n : ℕ // n = 0}

/-- The constant map `{1, 2} → {0}`. -/
def const : Two → Zero := fun _ => ⟨0, rfl⟩

/-- grp.order.false-image-of-intersection.witness. The constant map breaks the law; every map
that breaks it has two points in its domain and a point in its codomain; and a common value
`f a = f a'` lies in the image of the intersection as soon as `a = a'`. -/
theorem image_of_intersection_fails :
    (let A : Set Two := {⟨1, Or.inl rfl⟩}
      let A' : Set Two := {⟨2, Or.inr rfl⟩}
      A ∩ A' = ∅ ∧ const '' (A ∩ A') = ∅ ∧ const '' A ∩ const '' A' = {⟨0, rfl⟩} ∧
        const '' (A ∩ A') ≠ const '' A ∩ const '' A') ∧
    (∀ (X : Type u) (Y : Type v) (f : X → Y),
      ¬ (∀ A A' : Set X, f '' (A ∩ A') = f '' A ∩ f '' A') → Nontrivial X ∧ Nonempty Y) ∧
    (∀ (X : Type u) (Y : Type v) (f : X → Y) (A A' : Set X) (y : Y), y ∈ f '' A ∩ f '' A' →
      ∃ a ∈ A, ∃ a' ∈ A', y = f a ∧ y = f a' ∧ (a = a' → y ∈ f '' (A ∩ A'))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro A A'
    have e : A ∩ A' = ∅ := by
      ext z
      constructor
      · rintro ⟨h, h'⟩
        have : (1 : ℕ) = 2 := congrArg Subtype.val ((show z = _ from h).symm.trans h')
        omega
      · exact False.elim
    have e1 : const '' (A ∩ A') = ∅ := by rw [e, Set.image_empty]
    have e2 : const '' A ∩ const '' A' = {⟨0, rfl⟩} := by
      ext z
      constructor
      · intro _
        exact Subtype.ext z.2
      · rintro rfl
        exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩
    refine ⟨e, e1, e2, ?_⟩
    rw [e1, e2]
    exact (Set.singleton_nonempty _).ne_empty.symm
  · intro X Y f fails
    have notInj : ¬ Injective f := fun i => fails ((image_inter_iff f).mpr i)
    -- at most one point in the domain would make the map injective
    have nt : Nontrivial X := by
      by_contra h
      have : Subsingleton X := not_nontrivial_iff_subsingleton.mp h
      exact notInj fun a b _ => Subsingleton.elim a b
    obtain ⟨x, _⟩ := nt.exists_pair_ne
    exact ⟨nt, ⟨f x⟩⟩
  · rintro X Y f A A' y ⟨⟨a, ha, rfl⟩, ⟨a', ha', e⟩⟩
    exact ⟨a, ha, a', ha', rfl, e.symm, fun s => ⟨a, ⟨ha, s ▸ ha'⟩, rfl⟩⟩

end Arche.Lessons.First.W1Maps.InheritedImages

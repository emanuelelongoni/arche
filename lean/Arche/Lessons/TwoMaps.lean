import Arche.Lessons.Separation

/-! M060. Test two functions on a bare set, in both directions.
Comparisons below use ordinary inclusion of lists of opens. -/

namespace Arche.TwoMaps

open Set
open scoped Topology
variable {X A B Z : Type*} [a : TopologicalSpace A] [b : TopologicalSpace B]
  [z : TopologicalSpace Z]

/-- Every safe subbasic set stays safe under the generating rules. -/
theorem safeOpen (S : Set (Set X)) (h : Z → X)
    (start : ∀ W ∈ S, IsOpen (h ⁻¹' W)) (W : Set X)
    (hw : (TopologicalSpace.generateFrom S).IsOpen W) : IsOpen (h ⁻¹' W) := by
  change TopologicalSpace.GenerateOpen S W at hw
  induction hw with
  | basic U hu => exact start U hu
  | univ => exact isOpen_univ
  | inter _ _ _ _ left right => exact left.inter right
  | sUnion _ _ all => simpa only [preimage_sUnion] using isOpen_biUnion all

section Readers
variable (f : X → A) (g : X → B)

def demands : Set (Set X) :=
  {W | (∃ U, IsOpen U ∧ f ⁻¹' U = W) ∨ (∃ V, IsOpen V ∧ g ⁻¹' V = W)}

@[instance_reducible] def initial : TopologicalSpace X :=
  TopologicalSpace.generateFrom (demands f g)

theorem least :
    Continuous[initial f g, a] f ∧ Continuous[initial f g, b] g ∧
    ∀ t : TopologicalSpace X, Continuous[t, a] f → Continuous[t, b] g →
      ∀ W, (initial f g).IsOpen W → t.IsOpen W := by
  refine ⟨continuous_def.mpr (fun U hu => TopologicalSpace.GenerateOpen.basic _
    (.inl ⟨U, hu, rfl⟩)), continuous_def.mpr (fun V hv =>
    TopologicalSpace.GenerateOpen.basic _ (.inr ⟨V, hv, rfl⟩)), ?_⟩
  intro t hf hg
  apply TopologicalSpace.le_generateFrom_iff_subset_isOpen.mpr
  rintro W (⟨U, hu, rfl⟩ | ⟨V, hv, rfl⟩)
  · exact continuous_def.mp hf U hu
  · exact continuous_def.mp hg V hv

theorem mapIn (h : Z → X) :
    Continuous[z, initial f g] h ↔ Continuous (f ∘ h) ∧ Continuous (g ∘ h) := by
  constructor
  · intro hh
    obtain ⟨hf, hg, _⟩ := least f g
    exact ⟨continuous_def.mpr (fun U hu => continuous_def.mp hh _ (continuous_def.mp hf U hu)),
      continuous_def.mpr (fun V hv => continuous_def.mp hh _ (continuous_def.mp hg V hv))⟩
  · rintro ⟨left, right⟩
    apply continuous_def.mpr
    apply safeOpen (demands f g) h
    rintro W (⟨U, hu, rfl⟩ | ⟨V, hv, rfl⟩)
    · exact continuous_def.mp left U hu
    · exact continuous_def.mp right V hv

end Readers

section Entrances
variable (i : A → X) (j : B → X)

/-- Check each closure rule for both entrances. No joint surjectivity. -/
@[instance_reducible] def finalSpace : TopologicalSpace X where
  IsOpen W := IsOpen (i ⁻¹' W) ∧ IsOpen (j ⁻¹' W)
  isOpen_univ := ⟨isOpen_univ, isOpen_univ⟩
  isOpen_inter _ _ hu hv := ⟨hu.1.inter hv.1, hu.2.inter hv.2⟩
  isOpen_sUnion S hs := by
    constructor
    · rw [preimage_sUnion]
      exact isOpen_biUnion (fun U hu => (hs U hu).1)
    · rw [preimage_sUnion]
      exact isOpen_biUnion (fun U hu => (hs U hu).2)

theorem greatest :
    Continuous[a, finalSpace i j] i ∧ Continuous[b, finalSpace i j] j ∧
    ∀ t : TopologicalSpace X, Continuous[a, t] i → Continuous[b, t] j →
      ∀ W, t.IsOpen W → (finalSpace i j).IsOpen W :=
  ⟨continuous_def.mpr (fun _ hw => hw.1), continuous_def.mpr (fun _ hw => hw.2),
   fun _ hi hj W hw => ⟨continuous_def.mp hi W hw, continuous_def.mp hj W hw⟩⟩

theorem mapOut (k : X → Z) :
    Continuous[finalSpace i j, z] k ↔ Continuous (k ∘ i) ∧ Continuous (k ∘ j) := by
  constructor
  · intro hk
    obtain ⟨hi, hj, _⟩ := greatest i j
    exact ⟨continuous_def.mpr (fun U hu => continuous_def.mp hi _ (continuous_def.mp hk U hu)),
      continuous_def.mpr (fun U hu => continuous_def.mp hj _ (continuous_def.mp hk U hu))⟩
  · rintro ⟨left, right⟩
    exact continuous_def.mpr (fun D hd =>
      ⟨continuous_def.mp left D hd, continuous_def.mp right D hd⟩)

end Entrances

section Cards
local instance : TopologicalSpace Bool := Separation.oneWay
local notation "S" => Separation.oneWay

theorem flash : IsOpen[S] {true} := (Separation.readings _).mpr (.inr (.inl rfl))

theorem noBlank : ¬ IsOpen[S] {false} :=
  fun openSet => Bool.noConfusion (show true = false from openSet rfl)

/-- The unplugged reader and every report it produces. -/
theorem alwaysOff (Z : Type*) [TopologicalSpace Z] :
    Continuous (fun _ : Z => false) := by
  apply continuous_def.mpr
  intro U _
  by_cases zero : false ∈ U
  · have full : (fun _ : Z => false) ⁻¹' U = univ := Set.ext fun _ => iff_true_intro zero
    rw [full]
    exact isOpen_univ
  · have empty : (fun _ : Z => false) ⁻¹' U = ∅ := Set.ext fun _ => iff_false_intro zero
    rw [empty]
    exact isOpen_empty

/-- The order on Lean topologies is reversed. Every subset is open at bottom. -/
theorem wrongChoice :
    Continuous[⊥, S] (@id Bool) ∧ Continuous[⊥, S] (fun _ : Bool => false) ∧
    (∀ t : TopologicalSpace Bool, ∀ U, t.IsOpen U → IsOpen[⊥] U) ∧
    Continuous ((@id Bool) ∘ id) ∧ Continuous ((fun _ : Bool => false) ∘ id) ∧
    IsOpen[⊥] ({false} : Set Bool) ∧ id ⁻¹' ({false} : Set Bool) = {false} ∧
    ¬ IsOpen (id ⁻¹' ({false} : Set Bool)) ∧ ¬ Continuous[S, ⊥] (@id Bool) := by
  refine ⟨continuous_bot, continuous_bot, fun _ _ _ => trivial, continuous_id,
    alwaysOff Bool, trivial, rfl, noBlank, ?_⟩
  intro copy
  exact noBlank (continuous_def.mp copy {false} trivial)

/-- The repaired criterion here follows directly from copying, before the general proof. -/
theorem copyTest (h : Z → Bool) :
    (∀ t : TopologicalSpace Bool, Continuous[t, S] id → t.IsOpen {true}) ∧
    Continuous (@id Bool) ∧ Continuous (fun _ : Bool => false) ∧
    (Continuous h ↔ Continuous (id ∘ h) ∧ Continuous ((fun _ : Bool => false) ∘ h)) :=
  ⟨fun _ hf => continuous_def.mp hf {true} flash, continuous_id, alwaysOff Bool,
    fun hh => ⟨hh, alwaysOff Z⟩, fun reports => reports.1⟩

theorem flashSets : (@id Bool) ⁻¹' ({true} : Set Bool) = {true} ∧
    Bool.not ⁻¹' ({true} : Set Bool) = {false} := by
  refine ⟨rfl, Set.ext fun x => ?_⟩
  cases x <;> simp

theorem fourSets (W : Set Bool) :
    W = ∅ ∨ W = {false} ∨ W = {true} ∨ W = univ := by
  by_cases zero : false ∈ W <;> by_cases one : true ∈ W
  · exact .inr (.inr (.inr (Set.ext fun x => by cases x <;> simp [zero, one])))
  · exact .inr (.inl (Set.ext fun x => by cases x <;> simp [zero, one]))
  · exact .inr (.inr (.inl (Set.ext fun x => by cases x <;> simp [zero, one])))
  · exact .inl (Set.ext fun x => by cases x <;> simp [zero, one])

/-- Both singletons occur among the generators. -/
theorem readerSpace : initial (@id Bool) Bool.not = ⊥ := by
  have stamp : IsOpen[initial id Bool.not] {true} :=
    TopologicalSpace.GenerateOpen.basic _ (.inl ⟨{true}, flash, flashSets.1⟩)
  have blank : IsOpen[initial id Bool.not] {false} :=
    TopologicalSpace.GenerateOpen.basic _ (.inr ⟨{true}, flash, flashSets.2⟩)
  apply eq_bot_iff.mpr
  intro W _
  rcases fourSets W with rfl | rfl | rfl | rfl
  · exact @isOpen_empty _ (initial id Bool.not)
  · exact blank
  · exact stamp
  · exact @isOpen_univ _ (initial id Bool.not)

theorem newReaders (h : Z → Bool) :
    Continuous[z, ⊥] h ↔ Continuous (id ∘ h) ∧ Continuous (Bool.not ∘ h) := by
  rw [← readerSpace]
  exact mapIn id Bool.not h

/-- Each singleton fails a different entrance. -/
theorem entranceSpace : finalSpace (@id Bool) Bool.not = ⊤ := by
  have rejected : ¬ IsOpen[finalSpace id Bool.not] {false} := fun h => noBlank h.1
  have veto : ¬ IsOpen[finalSpace id Bool.not] {true} := by
    intro h
    have swapped : IsOpen (Bool.not ⁻¹' ({true} : Set Bool)) := h.2
    rw [flashSets.2] at swapped
    exact noBlank swapped
  apply le_antisymm
  · intro W hw
    rcases (TopologicalSpace.isOpen_top_iff W).mp hw with rfl | rfl
    · exact ⟨isOpen_empty, isOpen_empty⟩
    · exact ⟨isOpen_univ, isOpen_univ⟩
  · intro W hw
    apply (TopologicalSpace.isOpen_top_iff W).mpr
    rcases fourSets W with rfl | rfl | rfl | rfl
    · exact .inl rfl
    · exact (rejected hw).elim
    · exact (veto hw).elim
    · exact .inr rfl

theorem newEntrances (k : Bool → Z) :
    Continuous[⊤, z] k ↔ Continuous (k ∘ id) ∧ Continuous (k ∘ Bool.not) := by
  rw [← entranceSpace]
  exact mapOut id Bool.not k

theorem caught : (Bool.not ∘ id) ⁻¹' ({true} : Set Bool) = {false} ∧
    Continuous ((@id Bool) ∘ id) ∧ ¬ Continuous (Bool.not ∘ (@id Bool)) := by
  refine ⟨flashSets.2, continuous_id, ?_⟩
  intro second
  have pulled : IsOpen (Bool.not ⁻¹' ({true} : Set Bool)) :=
    continuous_def.mp second _ flash
  rw [flashSets.2] at pulled
  exact noBlank pulled

end Cards
end Arche.TwoMaps

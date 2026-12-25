import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.End
import Mathlib.Tactic

/-!
# Tests for homeomorphisms

Certifies `top.nearness.homeomorphism-tests.proof` and `top.nearness.false-bijection.witness`.
Mathlib's `IsHomeomorph` contains openness of the map in its definition, so the definition of
the atom is stated here: a continuous bijection whose inverse function is continuous.
-/

namespace Arche.Lessons.First.W4Topology.HomeomorphismTests

open Function Topology

/-- `f` is continuous and has a two-sided inverse function, which is continuous. -/
def IsHomeo {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y) : Prop :=
  Continuous f ∧ ∃ g : Y → X, LeftInverse g f ∧ RightInverse g f ∧ Continuous g

section
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

omit [TopologicalSpace X] [TopologicalSpace Y] in
/-- Step 1: the inverse image under the inverse function is the image. -/
lemma preimage_inverse {f : X → Y} {g : Y → X} (l : LeftInverse g f) (r : RightInverse g f)
    (U : Set X) : g ⁻¹' U = f '' U := by
  ext y
  constructor
  · intro hy
    exact ⟨g y, hy, r y⟩
  · rintro ⟨x, hx, rfl⟩
    change g (f x) ∈ U
    rwa [l x]

/-- Step 1, open maps. -/
lemma isHomeo_iff_open {f : X → Y} (hc : Continuous f) (hf : Bijective f) :
    IsHomeo f ↔ ∀ U, IsOpen U → IsOpen (f '' U) := by
  constructor
  · rintro ⟨-, g, l, r, hg⟩ U hU
    rw [← preimage_inverse l r]
    exact hU.preimage hg
  · intro h
    obtain ⟨g, l, r⟩ := bijective_iff_has_inverse.1 hf
    refine ⟨hc, g, l, r, continuous_def.2 fun U hU => ?_⟩
    rw [preimage_inverse l r]
    exact h U hU

/-- Step 1, closed maps: continuity of the inverse is read on closed sets. -/
lemma isHomeo_iff_closed {f : X → Y} (hc : Continuous f) (hf : Bijective f) :
    IsHomeo f ↔ ∀ C, IsClosed C → IsClosed (f '' C) := by
  constructor
  · rintro ⟨-, g, l, r, hg⟩ C hC
    rw [← preimage_inverse l r]
    exact continuous_iff_isClosed.1 hg C hC
  · intro h
    obtain ⟨g, l, r⟩ := bijective_iff_has_inverse.1 hf
    refine ⟨hc, g, l, r, continuous_iff_isClosed.2 fun C hC => ?_⟩
    rw [preimage_inverse l r]
    exact h C hC

/-- Step 2. -/
lemma isHomeo_iff_sets {f : X → Y} (hf : Bijective f) :
    IsHomeo f ↔ ∀ U : Set X, IsOpen U ↔ IsOpen (f '' U) := by
  constructor
  · intro h U
    refine ⟨(isHomeo_iff_open h.1 hf).1 h U, fun hU => ?_⟩
    have := hU.preimage h.1
    rwa [Set.preimage_image_eq U hf.1] at this
  · intro h
    have hc : Continuous f := continuous_def.2 fun V hV => by
      rw [h, Set.image_preimage_eq V hf.2]
      exact hV
    exact (isHomeo_iff_open hc hf).2 fun U hU => (h U).1 hU

/-- Step 3. -/
lemma isHomeo_id : IsHomeo (id : X → X) :=
  ⟨continuous_id, id, fun _ => rfl, fun _ => rfl, continuous_id⟩

lemma isHomeo_inverse {f : X → Y} {g : Y → X} (hf : IsHomeo f) (l : LeftInverse g f)
    (r : RightInverse g f) : IsHomeo g := by
  obtain ⟨hc, g', l', _, hg'⟩ := hf
  have : g = g' := funext fun y => by
    have := l' (g y)
    rw [r y] at this
    exact this.symm
  exact ⟨this ▸ hg', f, r, l, hc⟩

lemma isHomeo_comp {f : X → Y} {h : Y → Z} (hf : IsHomeo f) (hh : IsHomeo h) :
    IsHomeo (h ∘ f) := by
  obtain ⟨hc, g, l, r, hg⟩ := hf
  obtain ⟨hc', g', l', r', hg'⟩ := hh
  exact ⟨hc'.comp hc, g ∘ g', l'.comp l, r'.comp r, hg.comp hg'⟩

end

/-- The homeomorphisms of `X` to itself, as a subgroup of the group of all bijections of `X`
under composition. -/
def homeoGroup (X : Type*) [TopologicalSpace X] : Subgroup (Equiv.Perm X) where
  carrier := {e | IsHomeo e}
  one_mem' := isHomeo_id
  mul_mem' := fun {a b} ha hb => by
    change IsHomeo (a ∘ b)
    exact isHomeo_comp hb ha
  inv_mem' := fun {e} he => isHomeo_inverse he e.left_inv e.right_inv

/-- Certifies `top.nearness.homeomorphism-tests.proof`: parts (a), (b), (c). -/
theorem homeomorphism_tests :
    (∀ (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y),
      Continuous f → Bijective f →
        (IsHomeo f ↔ ∀ U, IsOpen U → IsOpen (f '' U)) ∧
        (IsHomeo f ↔ ∀ C, IsClosed C → IsClosed (f '' C))) ∧
    (∀ (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y), Bijective f →
      (IsHomeo f ↔ ∀ U : Set X, IsOpen U ↔ IsOpen (f '' U))) ∧
    (∀ (X : Type*) [TopologicalSpace X], IsHomeo (id : X → X)) ∧
    (∀ (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y) (g : Y → X),
      IsHomeo f → LeftInverse g f → RightInverse g f → IsHomeo g) ∧
    (∀ (X Y Z : Type*) [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
      (f : X → Y) (h : Y → Z), IsHomeo f → IsHomeo h → IsHomeo (h ∘ f)) ∧
    (∀ (X : Type*) [TopologicalSpace X],
      ∃ G : Subgroup (Equiv.Perm X), ∀ e, e ∈ G ↔ IsHomeo e) :=
  ⟨fun _ _ _ _ _ hc hf => ⟨isHomeo_iff_open hc hf, isHomeo_iff_closed hc hf⟩,
    fun _ _ _ _ _ hf => isHomeo_iff_sets hf, fun _ _ => isHomeo_id,
    fun _ _ _ _ _ _ hf l r => isHomeo_inverse hf l r,
    fun _ _ _ _ _ _ _ _ hf hh => isHomeo_comp hf hh,
    fun X _ => ⟨homeoGroup X, fun _ => Iff.rfl⟩⟩

/-- The identity from the discrete to the indiscrete two-point space is a continuous bijection,
and `{0}` is open in the source only, so it is not a homeomorphism. -/
lemma identity_two_points :
    @Continuous (Fin 2) (Fin 2) ⊥ ⊤ id ∧ Bijective (id : Fin 2 → Fin 2) ∧
    IsOpen[(⊥ : TopologicalSpace (Fin 2))] {0} ∧
    ¬ IsOpen[(⊤ : TopologicalSpace (Fin 2))] {0} ∧
    ¬ @Continuous (Fin 2) (Fin 2) ⊤ ⊥ id ∧ ¬ @IsHomeo (Fin 2) (Fin 2) ⊥ ⊤ id := by
  have h0 : ¬ IsOpen[(⊤ : TopologicalSpace (Fin 2))] {0} := by
    rw [TopologicalSpace.isOpen_top_iff]
    rintro (h | h)
    · exact (Set.singleton_nonempty _).ne_empty h
    · have : (1 : Fin 2) ∈ ({0} : Set (Fin 2)) := h ▸ Set.mem_univ _
      simp at this
  have hinv : ¬ @Continuous (Fin 2) (Fin 2) ⊤ ⊥ id := fun h =>
    h0 ((@continuous_def _ _ ⊤ ⊥ _).1 h {0} trivial)
  refine ⟨(@continuous_def _ _ ⊥ ⊤ _).2 fun _ _ => trivial, bijective_id, trivial, h0, hinv, ?_⟩
  rintro ⟨-, g, l, -, hg⟩
  have : g = id := funext l
  exact hinv (this ▸ hg)

/-- Certifies `top.nearness.false-bijection.witness`: the claim is false, and the two
corrections under "What is true" hold. -/
theorem false_bijection :
    (¬ ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y),
      Continuous f → Bijective f → IsHomeo f) ∧
    (∀ (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y),
      Continuous f → Bijective f → (IsOpenMap f ∨ IsClosedMap f) → IsHomeo f) ∧
    (∀ (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X] [T2Space Y]
      (f : X → Y), Continuous f → Bijective f → IsHomeo f) := by
  refine ⟨fun h => ?_, fun X Y _ _ f hc hf h => ?_, fun X Y _ _ _ _ f hc hf => ?_⟩
  · obtain ⟨hc, hb, -, -, -, hn⟩ := identity_two_points
    exact hn (@h (Fin 2) (Fin 2) ⊥ ⊤ id hc hb)
  · exact h.elim (fun h => (isHomeo_iff_open hc hf).2 h) fun h => (isHomeo_iff_closed hc hf).2 h
  · exact (isHomeo_iff_closed hc hf).2 fun C hC => (hC.isCompact.image hc).isClosed

end Arche.Lessons.First.W4Topology.HomeomorphismTests

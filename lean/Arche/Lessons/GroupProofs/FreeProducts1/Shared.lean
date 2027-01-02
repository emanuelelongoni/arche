import Arche.Lessons.GroupProofs.FreeWords1.Confluence
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.Submonoid.BigOperators
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Chain

/-! Sequences over a family of groups, the two shortening steps, reduced sequences, and what it
means that the reduced sequences form a group (`grp.free.free-product`). -/

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.FreeProducts1.Shared

open Relation FreeWords1.Confluence

universe u v
variable {I : Type u} (G : I → Type v) [∀ i, Group (G i)]

/-- A letter is a pair of an index and an element of the group with that index. -/
abbrev Letter := Σ i, G i

/-- A sequence is a finite list of letters. -/
abbrev Sequence := List (Letter G)

variable {G}

/-- The two rules: an identity letter is deleted, and two neighbours of one factor are merged. -/
inductive Rule : Sequence G → Sequence G → Prop
  | del (i : I) : Rule [⟨i, 1⟩] []
  | merge (i : I) (g h : G i) : Rule [⟨i, g⟩, ⟨i, h⟩] [⟨i, g * h⟩]

/-- A step applies one of the rules somewhere in a sequence. -/
inductive Step : Sequence G → Sequence G → Prop
  | mk (p : Sequence G) {a b : Sequence G} (h : Rule a b) (q : Sequence G) :
      Step (p ++ a ++ q) (p ++ b ++ q)

/-- Finitely many steps, possibly none. -/
abbrev Steps : Sequence G → Sequence G → Prop := ReflTransGen Step

/-- A sequence is reduced if no step applies to it. -/
abbrev IsReduced (w : Sequence G) : Prop := Irreducible Step w

/-- A sequence is reduced exactly if it has no identity letter and no two neighbours of the same
factor. -/
theorem isReduced_iff {w : Sequence G} :
    IsReduced w ↔ (∀ l ∈ w, l.2 ≠ 1) ∧ w.IsChain fun a b => a.1 ≠ b.1 := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rintro ⟨i, g⟩ hl (rfl : g = 1)
      obtain ⟨p, q, rfl⟩ := List.append_of_mem hl
      exact h ⟨p ++ q, by simpa using Step.mk p (.del i) q⟩
    · rw [List.isChain_iff_forall_rel_of_append_cons_cons]
      rintro ⟨i, g⟩ ⟨j, k⟩ p q rfl (rfl : i = j)
      exact h ⟨p ++ ⟨i, g * k⟩ :: q, by simpa using Step.mk p (.merge i g k) q⟩
  · rintro ⟨h₁, h₂⟩ ⟨v, hv⟩
    rcases hv with ⟨p, r, q⟩
    rcases r with ⟨i⟩ | ⟨i, g, k⟩
    · exact h₁ ⟨i, 1⟩ (by simp) rfl
    · rw [List.isChain_iff_forall_rel_of_append_cons_cons] at h₂
      exact h₂ (a := ⟨i, g⟩) (b := ⟨i, k⟩) (l₁ := p) (l₂ := q) (by simp) rfl

theorem isReduced_nil : IsReduced ([] : Sequence G) := isReduced_iff.2 (by simp)

theorem isReduced_append {u v : Sequence G} : IsReduced (u ++ v) ↔ IsReduced u ∧ IsReduced v ∧
    ∀ a ∈ u.getLast?, ∀ b ∈ v.head?, a.1 ≠ b.1 := by
  simp only [isReduced_iff, List.isChain_append, List.mem_append]
  grind

/-- Each step shortens a sequence by exactly one letter. -/
theorem Step.length {w v : Sequence G} (h : Step w v) : w.length = v.length + 1 := by
  rcases h with ⟨p, r, q⟩
  rcases r with _ | _ <;> simp <;> omega

/-- There is no infinite chain of steps. -/
theorem terminating : Terminating (Step (G := G)) := by
  rintro ⟨f, hf⟩
  have : ∀ n, (f n).length + n = (f 0).length := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => have := (hf n).length; omega
  have := this ((f 0).length + 1)
  omega

/-- A step on a subword is a step on the word. -/
theorem Step.context {w v : Sequence G} (h : Step w v) (p q : Sequence G) :
    Step (p ++ w ++ q) (p ++ v ++ q) := by
  rcases h with ⟨p', r, q'⟩
  simpa using Step.mk (p ++ p') r (q' ++ q)

theorem Steps.context {w v : Sequence G} (h : Steps w v) (p q : Sequence G) :
    Steps (p ++ w ++ q) (p ++ v ++ q) :=
  ReflTransGen.lift (fun x => p ++ x ++ q) (fun _ _ hs => Step.context hs p q) _ _ h

/-- The formal inverse of a sequence. -/
def formalInv (w : Sequence G) : Sequence G := (w.map fun l => ⟨l.1, l.2⁻¹⟩).reverse

theorem isReduced_formalInv {w : Sequence G} (h : IsReduced w) : IsReduced (formalInv w) := by
  rw [isReduced_iff] at h ⊢
  refine ⟨?_, ?_⟩
  · intro l hl
    simp only [formalInv, List.mem_reverse, List.mem_map] at hl
    obtain ⟨m, hm, rfl⟩ := hl
    simpa using h.1 m hm
  · rw [formalInv, List.isChain_reverse, List.isChain_map]
    exact h.2.imp fun _ _ hab => hab.symm

variable (G) in
/-- The set of reduced sequences. -/
abbrev Red : Type max u v := {w : Sequence G // IsReduced w}

/-- The empty sequence. -/
def Red.nil : Red G := ⟨[], isReduced_nil⟩

theorem isReduced_single {i : I} {g : G i} (h : g ≠ 1) : IsReduced [(⟨i, g⟩ : Letter G)] :=
  isReduced_iff.2 (by simpa using h)

open Classical in
/-- The map of a factor into the reduced sequences: `g` goes to `[g]`, and the identity to `[]`. -/
noncomputable def iota (i : I) (g : G i) : Red G :=
  if h : g = 1 then .nil else ⟨[⟨i, g⟩], isReduced_single h⟩

theorem iota_one (i : I) : iota i (1 : G i) = .nil := by simp [iota]

theorem iota_of_ne {i : I} {g : G i} (h : g ≠ 1) : (iota i g).1 = [⟨i, g⟩] := by simp [iota, h]

/-- `iota i g` is reached from the one-letter sequence, whether or not `g` is the identity. -/
theorem steps_iota (i : I) (g : G i) : Steps [⟨i, g⟩] (iota i g).1 := by
  by_cases h : g = 1
  · subst h
    rw [iota_one]
    change Steps [(⟨i, 1⟩ : Letter G)] []
    exact .single (by simpa using Step.mk (G := G) [] (.del i) [])
  · rw [iota_of_ne h]

/-- Different elements of a factor have different sequences. -/
theorem iota_injective (i : I) : Function.Injective (iota (G := G) i) := by
  intro g h e
  have e' := congrArg Subtype.val e
  by_cases hg : g = 1 <;> by_cases hh : h = 1
  · rw [hg, hh]
  · rw [hg, iota_one, iota_of_ne hh] at e'
    exact absurd e' (by simp [Red.nil])
  · rw [hh, iota_one, iota_of_ne hg] at e'
    exact absurd e' (by simp [Red.nil])
  · rw [iota_of_ne hg, iota_of_ne hh] at e'
    simpa using e'

variable (G) in
/-- Every sequence rewrites to exactly one reduced sequence. -/
def UniqueForms : Prop := ∀ w : Sequence G, ∃! r, IsReduced r ∧ Steps w r

/-- The assertions on the group of reduced sequences, for a given group structure on the set of
reduced sequences: the product of `u` and `v` is the reduced sequence below `uv`, the identity is the
empty sequence, inverses are formal inverses, the maps of the factors are injective homomorphisms,
every reduced sequence is the product of its terms, the images of the factors generate, and the
product is the concatenation if no two letters of one factor meet at the junction. -/
structure IsSequenceGroup (grp : Group (Red G)) : Prop where
  mul : ∀ u v : Red G, Steps (u.1 ++ v.1) (u * v).1
  one : (1 : Red G) = .nil
  inv : ∀ u : Red G, (u⁻¹).1 = formalInv u.1
  iota_mul : ∀ i (g h : G i), iota i (g * h) = iota i g * iota i h
  iota_inj : ∀ i, Function.Injective (iota (G := G) i)
  prod_terms : ∀ u : Red G, (u.1.map fun l => iota l.1 l.2).prod = u
  generate : Subgroup.closure (⋃ i, Set.range (iota (G := G) i)) = ⊤
  concat : ∀ u v : Red G, (∀ a ∈ u.1.getLast?, ∀ b ∈ v.1.head?, a.1 ≠ b.1) →
    (u * v).1 = u.1 ++ v.1

variable (G) in
/-- `grp.free.free-product-reduced-sequences-form-group`, all assertions: reduced forms are unique,
and the reduced sequences form a group with the listed properties. -/
def SequencesFormGroup : Prop :=
  UniqueForms G ∧ ∃ grp : Group (Red G), IsSequenceGroup grp

/-- The images generate as soon as every reduced sequence is the product of its terms. -/
theorem generate_of_prod_terms [Group (Red G)]
    (h : ∀ u : Red G, (u.1.map fun l => iota l.1 l.2).prod = u) :
    Subgroup.closure (⋃ i, Set.range (iota (G := G) i)) = ⊤ := by
  rw [eq_top_iff]
  rintro u -
  rw [← h u]
  refine list_prod_mem fun x hx => ?_
  obtain ⟨l, -, rfl⟩ := List.mem_map.1 hx
  exact Subgroup.subset_closure (Set.mem_iUnion.2 ⟨l.1, l.2, rfl⟩)

/-- If the concatenation of two reduced sequences has no two letters of one factor at the junction,
it is reduced, so it is the reduced sequence below itself. -/
theorem concat_of_unique (uniq : UniqueForms G) {u v : Red G} {t : Sequence G} (ht : IsReduced t)
    (st : Steps (u.1 ++ v.1) t) (h : ∀ a ∈ u.1.getLast?, ∀ b ∈ v.1.head?, a.1 ≠ b.1) :
    t = u.1 ++ v.1 :=
  (uniq (u.1 ++ v.1)).unique ⟨ht, st⟩ ⟨isReduced_append.2 ⟨u.2, v.2, h⟩, .refl⟩

end Arche.Lessons.GroupProofs.FreeProducts1.Shared

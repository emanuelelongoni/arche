import Arche.Lessons.First.W4Topology.Nets
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Set.Countable

set_option autoImplicit false

open Set

namespace Arche.Developments.Stages.Claim5

/-!
Certificate for the claim `m5` of `dev.top.net.recover.stages`, stated in "And back again".

`Stages I` says that `I` with its reflexive and transitive relation is a directed set, `record η` is
the family of all sets that contain `η j` for all `j` from some stage on, and `Proper F` says that
the family `F` is a proper filter. `Mark F` is the set of the pairs `(S, a)` with `S ∈ F` and
`a ∈ S`, where `(T, b)` is later than `(S, a)` if `T ⊆ S`, and `readPoint F` is the net with the
value `a` at the stage `(S, a)`. `reaches F p` says that every open set around `p` belongs to `F`.
-/

open Arche.FilterNet (Stages record Proper Mark readPoint reaches recover index convergence
  wholeProper pointExists)
open Arche.Lessons.First.W4Topology.Nets (Converges)

/-- The members of `F` as stages. -/
structure Member {X : Type*} (F : Set (Set X)) where
  /-- the set -/
  carrier : Set X
  mem : carrier ∈ F

/-- A smaller set is a later stage. -/
instance {X : Type*} (F : Set (Set X)) : Preorder (Member F) where
  le S T := T.carrier ⊆ S.carrier
  le_refl _ := Subset.rfl
  le_trans _ _ _ h k := Subset.trans k h

/-- The set `{1, 2}`. -/
abbrev Two : Type := {n : ℕ // n = 1 ∨ n = 2}

/-- The claim `m5`. -/
theorem certificate :
    -- one point chosen from each member of a proper filter
    (∀ (X : Type*) (F : Set (Set X)), Proper F →
      Stages (Member F) ∧ (∀ S T : Member F, S ≤ T ↔ T.carrier ⊆ S.carrier) ∧
      (∃ x : Member F → X, ∀ S, x S ∈ S.carrier) ∧
      ∀ x : Member F → X, (∀ S, x S ∈ S.carrier) → ∀ S ∈ F, S ∈ record x) ∧
    -- for `X = {1, 2}` and `F = {X}` there is one stage, and whatever is chosen, the record
    -- contains a set with one element, which is not in `F`
    (Proper ({univ} : Set (Set Two)) ∧ (∃! _S : Member ({univ} : Set (Set Two)), True) ∧
      ∀ x : Member ({univ} : Set (Set Two)) → Two, ∃ a : Two,
        {a} ∈ record x ∧ {a} ∉ ({univ} : Set (Set Two))) ∧
    -- the net of the pairs
    (∀ (X : Type*) (F : Set (Set X)), Proper F →
      Stages (Mark F) ∧ (∀ s t : Mark F, s ≤ t ↔ t.patch ⊆ s.patch) ∧
      (∀ s : Mark F, s.patch ∈ F ∧ s.point ∈ s.patch ∧ readPoint F s = s.point) ∧
      record (readPoint F) = F ∧
      -- different stages over the same set are later than each other
      (∀ s t : Mark F, s.patch = t.patch → s.point ≠ t.point → s ≠ t ∧ s ≤ t ∧ t ≤ s) ∧
      -- the filter and its net converge to the same points
      ∀ [TopologicalSpace X] (p : X), reaches F p ↔ Converges (readPoint F) p) ∧
    -- if `X` is not countable, `{X}` is a proper filter and not the record of a sequence: the
    -- values of a sequence are a set of the record other than `X`
    ∀ (X : Type*), ¬ Countable X → Proper ({univ} : Set (Set X)) ∧
      ∀ x : ℕ+ → X, (range x).Countable ∧ range x ∈ record x ∧ range x ≠ univ ∧
        record x ≠ {univ} := by
  refine ⟨fun X F hF => ⟨⟨?_, fun S T => ?_⟩, fun _ _ => Iff.rfl, ?_, fun x hx S hS => ?_⟩,
    ⟨wholeProper ⟨1, .inl rfl⟩, ⟨⟨univ, rfl⟩, trivial, ?_⟩,
      fun x => ⟨x ⟨univ, rfl⟩, ?_, fun h => ?_⟩⟩,
    fun X F hF => ⟨index hF, fun _ _ => Iff.rfl, fun s => ⟨s.listed, s.inside, rfl⟩, recover hF,
      fun s t h hne => ⟨fun e => hne (e ▸ rfl), h.symm.subset, h.subset⟩,
      fun p => (convergence hF p).symm⟩,
    fun X hX => ?_⟩
  · obtain ⟨S, hS⟩ := hF.1.someSet
    exact ⟨⟨S, hS⟩⟩
  · exact ⟨⟨_, hF.1.meet S.mem T.mem⟩, inter_subset_left, inter_subset_right⟩
  · choose x hx using fun S : Member F => pointExists hF S.mem
    exact ⟨x, hx⟩
  · exact ⟨⟨S, hS⟩, fun T hT => (show T.carrier ⊆ S from hT) (hx T)⟩
  · rintro ⟨S, rfl⟩ _
    rfl
  · refine ⟨⟨univ, rfl⟩, ?_⟩
    rintro ⟨S, rfl⟩ _
    rfl
  · have h' : ({x ⟨univ, rfl⟩} : Set Two) = univ := h
    have h1 : (⟨1, .inl rfl⟩ : Two) = x ⟨univ, rfl⟩ := h'.symm.subset (mem_univ _)
    have h2 : (⟨2, .inr rfl⟩ : Two) = x ⟨univ, rfl⟩ := h'.symm.subset (mem_univ _)
    have := congrArg Subtype.val (h1.trans h2.symm)
    simp at this
  · have ne : Nonempty X := by
      by_contra h
      exact hX (have := not_nonempty_iff.1 h; inferInstance)
    refine ⟨wholeProper ne.some, fun x => ?_⟩
    have h1 : range x ∈ record x := ⟨1, fun j _ => mem_range_self j⟩
    have h2 : range x ≠ univ := fun h => hX (countable_univ_iff.1 (h ▸ countable_range x))
    exact ⟨countable_range x, h1, h2, fun h => h2 (h.subset h1)⟩

end Arche.Developments.Stages.Claim5

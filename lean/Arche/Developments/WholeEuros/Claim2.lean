import Arche.Lessons.First.W3Universal.Arrows
import Mathlib.GroupTheory.FreeGroup.Basic

set_option autoImplicit false

namespace Arche.Developments.WholeEuros.Claim2

open CategoryTheory Arche.Lessons.First.W3Universal.Arrows

/-!
Certificate for the claim `m2` of `dev.cat.universal.unique.whole-euros`, stated in the section "One
sentence for all" and in the pause on a set with two elements.

`IsUniversalArrow F A X u` is the definition of the text: every arrow `f : A → F(B)` is `F(h) ∘ u` for
exactly one `h : X → B`. The functor `forget GrpCat` sends each group to the set of its elements. The
groups and sets are those of an arbitrary universe `w`.
-/

universe w

/-- The map of a set `S` to the free group on `S` that sends each element to itself, as a letter. -/
abbrev letters (S : Type w) : S ⟶ (forget GrpCat.{w}).obj (GrpCat.of (FreeGroup S)) :=
  ↾fun s => (FreeGroup.of s : FreeGroup S)

/-- For every set `S` the map to the free group is a universal arrow. -/
theorem free_universal (S : Type w) :
    IsUniversalArrow (forget GrpCat.{w}) S (GrpCat.of (FreeGroup S)) (letters S) := by
  intro B f
  refine ⟨GrpCat.ofHom (FreeGroup.lift fun s => (f s : B)), ?_, fun h hh => ?_⟩
  · ext s
    exact (FreeGroup.lift_apply_of (f := fun s => (f s : B)) (x := s)).symm
  · refine GrpCat.hom_ext (FreeGroup.ext_hom _ _ fun s => ?_)
    have e : (f s : B) = h.hom (FreeGroup.of s) := congrArg (fun k : S ⟶ _ => k s) hh
    exact e.symm.trans (FreeGroup.lift_apply_of (f := fun s => (f s : B)) (x := s)).symm

/-- The claim `m2`. -/
theorem certificate :
    -- the map of a set with one element to the integers with the value `1`
    IsUniversalArrow (forget GrpCat.{w}) PUnit.{w + 1} Z (choose 1) ∧
    -- in elements: for each `b` in a group `B` there is exactly one homomorphism `h` with `h(1) = b`
    (∀ (B : Type w) [Group B] (b : B), ∃! h : Multiplicative ℤ →* B,
      h (Multiplicative.ofAdd 1) = b) ∧
    -- the map of a set with two elements to the free group with these two letters
    (∀ S : Type w, Nat.card S = 2 →
      IsUniversalArrow (forget GrpCat.{w}) S (GrpCat.of (FreeGroup S)) (letters S)) ∧
    -- in elements: for each first and second element of a group `B` there is exactly one homomorphism
    -- that sends the first letter to the first and the second letter to the second
    (∀ (B : Type w) [Group B] (a b : B), ∃! h : FreeGroup (Fin 2) →* B,
      h (FreeGroup.of 0) = a ∧ h (FreeGroup.of 1) = b) := by
  refine ⟨one_universal, fun B _ b => ?_, fun S _ => free_universal S, fun B _ a b => ?_⟩
  · refine ⟨zpowersHom B b, by simp, fun h hh => ?_⟩
    ext
    simpa using hh
  · refine ⟨FreeGroup.lift ![a, b], by simp, fun h hh => ?_⟩
    refine FreeGroup.ext_hom _ _ fun s => ?_
    fin_cases s
    · simpa using hh.1
    · simpa using hh.2

end Arche.Developments.WholeEuros.Claim2

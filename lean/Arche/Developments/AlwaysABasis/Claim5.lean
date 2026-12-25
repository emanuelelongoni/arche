import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Basis.Basic

set_option autoImplicit false

namespace Arche.Developments.AlwaysABasis.Claim5

open Module Submodule

/-!
Certificate for the claim `m5` of `dev.lin.bases.existence.always-a-basis`, stated in the margin on
whole numbers as scalars. The hours of a clock are `ZMod 12`, and the scalars are the integers.
-/

/-- The claim `m5`. -/
theorem certificate :
    -- twelve times every hour is 0
    (∀ x : ZMod 12, (12 : ℤ) • x = 0) ∧
    -- no set with an element in it is independent over the integers
    (∀ s : Set (ZMod 12), s.Nonempty → ¬ LinearIndepOn ℤ id s) ∧
    -- the empty set does not span
    span ℤ (∅ : Set (ZMod 12)) ≠ ⊤ ∧
    -- so no set is a basis, and no family is one
    (¬ ∃ s : Set (ZMod 12), LinearIndepOn ℤ id s ∧ span ℤ s = ⊤) ∧
    (∀ ι : Type*, IsEmpty (Basis ι ℤ (ZMod 12))) := by
  have h12 : ∀ x : ZMod 12, (12 : ℤ) • x = 0 := by decide
  have hs : ∀ s : Set (ZMod 12), s.Nonempty → ¬ LinearIndepOn ℤ id s := by
    rintro s ⟨x, hx⟩ h
    have h1 : LinearIndepOn ℤ id (({x} : Finset (ZMod 12)) : Set (ZMod 12)) :=
      h.mono (by simpa using hx)
    have h2 : (12 : ℤ) = 0 := linearIndepOn_finset_iff.1 h1 (fun _ => 12)
      ((Finset.sum_singleton _ x).trans (h12 x)) x (Finset.mem_singleton_self x)
    exact absurd h2 (by decide)
  have he : span ℤ (∅ : Set (ZMod 12)) ≠ ⊤ := by
    rw [span_empty]
    intro h
    have h1 : (1 : ZMod 12) ∈ (⊥ : Submodule ℤ (ZMod 12)) := h ▸ mem_top
    exact absurd ((mem_bot ℤ).1 h1) (by decide)
  have hn : ¬ ∃ s : Set (ZMod 12), LinearIndepOn ℤ id s ∧ span ℤ s = ⊤ := by
    rintro ⟨s, hi, ht⟩
    rcases s.eq_empty_or_nonempty with rfl | h
    · exact he ht
    · exact hs s h hi
  exact ⟨h12, hs, he, hn, fun ι =>
    ⟨fun b => hn ⟨Set.range b, b.linearIndependent.linearIndepOn_id, b.span_eq⟩⟩⟩

end Arche.Developments.AlwaysABasis.Claim5

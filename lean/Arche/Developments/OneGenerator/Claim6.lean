import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.OneGenerator.Claim6

/-!
Certificate for the claim `m6` of `dev.mod.first.cyclic.one-element`, stated in the section
"The answer". A cyclic abelian group is one in which every element is an integer multiple of a single `x`.
-/

/-- If every `r ≠ 0` has an inverse, only `0` kills an element other than `0`. -/
theorem no_killers {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (inv : ∀ r : R, r ≠ 0 → ∃ s : R, s * r = 1) (r : R) (x : M) (hr : r ≠ 0) (h : r • x = 0) :
    x = 0 := by
  obtain ⟨s, hs⟩ := inv r hr
  rw [← one_smul R x, ← hs, mul_smul, h, smul_zero]

/-- A cyclic abelian group is isomorphic to `ℤ`, or to `ℤ/n` for some `n ≥ 1`. -/
theorem cyclic_group (A : Type*) [AddCommGroup A] (h : ∃ x : A, ∀ a, ∃ k : ℤ, a = k • x) :
    Nonempty (A ≃+ ℤ) ∨ ∃ n : ℕ, 1 ≤ n ∧ Nonempty (A ≃+ ZMod n) := by
  obtain ⟨x, hx⟩ := h
  have hc : IsAddCyclic A :=
    ⟨x, fun a => AddSubgroup.mem_zmultiples_iff.2 ((hx a).imp fun _ => Eq.symm)⟩
  let e : ZMod (Nat.card A) ≃+ A := zmodAddCyclicAddEquiv hc
  rcases Nat.eq_zero_or_pos (Nat.card A) with h0 | h1
  · left
    rw [h0] at e
    exact ⟨e.symm⟩
  · exact Or.inr ⟨Nat.card A, h1, ⟨e.symm⟩⟩

/-- The claim `m6`. -/
theorem certificate :
    -- a cyclic abelian group is isomorphic to `ℤ`, or to `ℤ/n` for some `n ≥ 1`
    (∀ (A : Type*) [AddCommGroup A], (∃ x : A, ∀ a, ∃ k : ℤ, a = k • x) →
      Nonempty (A ≃+ ℤ) ∨ ∃ n : ℕ, 1 ≤ n ∧ Nonempty (A ≃+ ZMod n)) ∧
    -- over a field, `rx = 0` and `r ≠ 0` imply `x = 0`
    (∀ (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (r : K) (x : V),
      r • x = 0 → r ≠ 0 → x = 0) ∧
    -- and over every ring in which each `r ≠ 0` has an inverse
    ∀ (R M : Type*) [Ring R] [AddCommGroup M] [Module R M],
      (∀ r : R, r ≠ 0 → ∃ s : R, s * r = 1 ∧ r * s = 1) →
      ∀ (r : R) (x : M), r • x = 0 → r ≠ 0 → x = 0 := by
  refine ⟨fun A _ h => cyclic_group A h, fun K V _ _ _ r x h hr => ?_, fun R M _ _ _ inv r x h hr => ?_⟩
  · exact no_killers (fun r hr => ⟨r⁻¹, inv_mul_cancel₀ hr⟩) r x hr h
  · exact no_killers (fun r hr => (inv r hr).imp fun _ => And.left) r x hr h

end Arche.Developments.OneGenerator.Claim6

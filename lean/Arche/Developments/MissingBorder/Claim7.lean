import Mathlib.Analysis.Real.Hyperreal

set_option autoImplicit false

namespace Arche.Developments.MissingBorder.Claim7

/-!
Certificate for the claim `m7` of `dev.ana.line.supremum.the-missing-border`, stated in the section
"What else follows", on infinitely large elements.
-/

/-- The claim `m7`. The example is the field of hyperreal numbers. -/
theorem certificate :
    -- there is an ordered field with an element that is larger than every natural number
    (∃ (K : Type) (_ : Field K) (_ : LinearOrder K) (_ : IsStrictOrderedRing K) (c : K),
      ∀ n : ℕ, (n : K) < c) ∧
    -- in every such field the natural numbers are a nonempty set with an upper bound and without a
    -- least one
    ∀ {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K],
      (∃ c : K, ∀ n : ℕ, (n : K) < c) →
      (Set.range (Nat.cast : ℕ → K)).Nonempty ∧ BddAbove (Set.range (Nat.cast : ℕ → K)) ∧
        ¬ ∃ s, IsLUB (Set.range (Nat.cast : ℕ → K)) s := by
  refine ⟨⟨Hyperreal, inferInstance, inferInstance, inferInstance, Hyperreal.omega, fun n => ?_⟩, ?_⟩
  · exact_mod_cast Hyperreal.coe_lt_omega (n : ℝ)
  · rintro K _ _ _ ⟨c, hc⟩
    refine ⟨⟨_, 0, rfl⟩, ⟨c, ?_⟩, ?_⟩
    · rintro _ ⟨n, rfl⟩
      exact (hc n).le
    · rintro ⟨s, h1, h2⟩
      -- `s - 1` is not an upper bound, so some `n` is above it, and `n + 1` is above `s`
      have : s - 1 ∉ upperBounds (Set.range (Nat.cast : ℕ → K)) := fun h => by linarith [h2 h]
      simp only [mem_upperBounds, Set.forall_mem_range, not_forall, not_le] at this
      obtain ⟨n, hn⟩ := this
      have := h1 ⟨n + 1, rfl⟩
      push_cast at this
      linarith

end Arche.Developments.MissingBorder.Claim7

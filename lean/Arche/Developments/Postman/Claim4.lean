import Arche.Lessons.First.W1Numbers.Recursion

set_option autoImplicit false

namespace Arche.Developments.Postman.Claim4

/-!
Certificate for the claim `m4` of `dev.set.numbers.recursion.postman`, stated in the sections "What all
journeys have in common" and "There is only one such town".
-/

open Function Arche.Lessons.First.W1Numbers.Recursion

/-- The claim `m4`. -/
theorem certificate :
    -- a town: a set `Y` with a first house `c` and signs `g`
    (∀ (Y : Type*) (c : Y) (g : Y → Y),
      -- there is exactly one walk
      (∃! r : ℕ → Y, r 0 = c ∧ ∀ n, r (n + 1) = g (r n)) ∧
      ∀ r : ℕ → Y, (r 0 = c ∧ ∀ n, r (n + 1) = g (r n)) →
        -- after a second visit it repeats itself
        (∀ m n, r m = r n → ∀ k, r (m + k) = r (n + k)) ∧
        -- in a finite town some house is visited twice
        (Finite Y → ∃ m n, m < n ∧ r m = r n) ∧
        -- if nothing is left over, every house is visited
        (SubsetInduction c g → Surjective r)) ∧
    -- between two towns with the postulates there is exactly one structure preserving map, and it is
    -- bijective
    (∀ (N M : Type*) (zero : N) (s : N → N) (e : M) (t : M → M), Postulates zero s → Postulates e t →
      (∃! φ : N → M, φ zero = e ∧ ∀ n, φ (s n) = t (φ n)) ∧
      ∀ φ : N → M, (φ zero = e ∧ ∀ n, φ (s n) = t (φ n)) → Bijective φ) := by
  refine ⟨fun Y c g => ⟨iteration nat_postulates c g, ?_⟩, ?_⟩
  · rintro r ⟨h0, hs⟩
    refine ⟨fun m n e k => ?_, fun _ => ?_, fun ind y => ?_⟩
    · induction k with
      | zero => exact e
      | succ k ih => rw [← Nat.add_assoc, ← Nat.add_assoc, hs, hs, ih]
    · obtain ⟨m, n, hne, e⟩ := Finite.exists_ne_map_eq_of_infinite r
      rcases Nat.lt_or_gt_of_ne hne with h | h
      exacts [⟨m, n, h, e⟩, ⟨n, m, h, e.symm⟩]
    · refine ind.prop (P := fun y => ∃ n, r n = y) ⟨0, h0⟩ ?_ y
      rintro _ ⟨n, rfl⟩
      exact ⟨n + 1, hs n⟩
  · intro N M zero s e t hN hM
    obtain ⟨φ, hφ, bij, uniq⟩ := unique_system hN hM
    exact ⟨⟨φ, hφ, uniq⟩, fun φ' h' => uniq φ' h' ▸ bij⟩

end Arche.Developments.Postman.Claim4

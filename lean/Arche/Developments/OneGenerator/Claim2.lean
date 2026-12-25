import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.OneGenerator.Claim2

/-!
Certificate for the claim `m2` of `dev.mod.first.cyclic.one-element`, stated in the section
"Everything that must be there". The pairs of hours of two clocks are `ZMod m × ZMod n`.
-/

/-- The claim `m2`. -/
theorem certificate :
    -- the integer multiples of `(1, 1)` are all of `ℤ/2 × ℤ/3`, which has six elements
    ((∀ q : ZMod 2 × ZMod 3, ∃ k : ℤ, q = k • ((1, 1) : ZMod 2 × ZMod 3)) ∧
      Nat.card (ZMod 2 × ZMod 3) = 6) ∧
    -- in `ℤ/2 × ℤ/2` they are `(0, 0)` and `(1, 1)` only
    {q : ZMod 2 × ZMod 2 | ∃ k : ℤ, q = k • ((1, 1) : ZMod 2 × ZMod 2)} = {(0, 0), (1, 1)} ∧
    -- and no element generates `ℤ/2 × ℤ/2`
    ¬ ∃ p : ZMod 2 × ZMod 2, ∀ q, ∃ k : ℤ, q = k • p := by
  have two : ∀ (p : ZMod 2 × ZMod 2) (k : ℤ), k • p = 0 ∨ k • p = p := fun p k => by
    have h2 : (2 : ℤ) • p = 0 := by revert p; decide
    rcases Int.even_or_odd' k with ⟨c, rfl | rfl⟩
    · left; rw [mul_comm, mul_smul, h2, smul_zero]
    · right; rw [add_smul, mul_comm, mul_smul, h2, smul_zero, zero_add, one_smul]
  refine ⟨⟨fun q => ?_, by simp⟩, Set.ext fun q => ⟨?_, ?_⟩, ?_⟩
  · have h : ∀ q : ZMod 2 × ZMod 3, ∃ k : Fin 6, q = (k : ℕ) • ((1, 1) : ZMod 2 × ZMod 3) := by
      decide
    obtain ⟨k, hk⟩ := h q
    exact ⟨(k : ℕ), by rw [natCast_zsmul]; exact hk⟩
  · rintro ⟨k, rfl⟩
    exact two _ k
  · rintro (rfl | rfl)
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
  · rintro ⟨p, hp⟩
    have h : ∀ p : ZMod 2 × ZMod 2, ∃ q, q ≠ 0 ∧ q ≠ p := by decide
    obtain ⟨q, h0, h1⟩ := h p
    obtain ⟨k, rfl⟩ := hp q
    exact (two p k).elim h0 h1

end Arche.Developments.OneGenerator.Claim2

import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.OneGenerator.Claim3

/-!
Certificate for the claim `m3` of `dev.mod.first.cyclic.one-element`, stated in the section
"The ring as a module", with the division of its footnote.
-/

/-- The claim `m3`: a subset of `ℤ` that contains `0` and is closed under sums and under multiplication
by all integers is `nℤ` for some `n ≥ 0`. Such an `n` is unique, and every `nℤ` has these properties. -/
theorem certificate :
    (∀ I : Set ℤ, 0 ∈ I → (∀ a ∈ I, ∀ b ∈ I, a + b ∈ I) → (∀ r : ℤ, ∀ a ∈ I, r * a ∈ I) →
      ∃! n : ℕ, I = {a | ∃ k : ℤ, a = k * n}) ∧
    ∀ n : ℕ, let I : Set ℤ := {a | ∃ k : ℤ, a = k * n}
      0 ∈ I ∧ (∀ a ∈ I, ∀ b ∈ I, a + b ∈ I) ∧ ∀ r : ℤ, ∀ a ∈ I, r * a ∈ I := by
  have unique : ∀ m n : ℕ, ({a | ∃ k : ℤ, a = k * m} : Set ℤ) = {a | ∃ k : ℤ, a = k * n} →
      m = n := fun m n h => by
    obtain ⟨k, hk⟩ : (m : ℤ) ∈ ({a | ∃ k : ℤ, a = k * n} : Set ℤ) := h ▸ ⟨1, (one_mul _).symm⟩
    obtain ⟨l, hl⟩ : (n : ℤ) ∈ ({a | ∃ k : ℤ, a = k * m} : Set ℤ) := h ▸ ⟨1, (one_mul _).symm⟩
    exact Nat.dvd_antisymm (Int.natCast_dvd_natCast.1 ⟨l, by rw [hl, mul_comm]⟩)
      (Int.natCast_dvd_natCast.1 ⟨k, by rw [hk, mul_comm]⟩)
  refine ⟨fun I h0 add mul => ?_, fun n => ⟨⟨0, by simp⟩, ?_, ?_⟩⟩
  · suffices h : ∃ n : ℕ, I = {a | ∃ k : ℤ, a = k * n} by
      obtain ⟨n, hn⟩ := h
      exact ⟨n, hn, fun m hm => unique m n (hm.symm.trans hn)⟩
    by_cases hz : ∀ a ∈ I, a = 0
    · refine ⟨0, Set.ext fun a => ⟨fun ha => ⟨0, by simp [hz a ha]⟩, ?_⟩⟩
      rintro ⟨k, rfl⟩
      simpa using h0
    · push Not at hz
      obtain ⟨a, ha, ha0⟩ := hz
      -- with `a` also `-a` lies in `I`, so `I` has a positive element; take the least one
      have pos : ∃ n : ℕ, 0 < n ∧ (n : ℤ) ∈ I := by
        refine ⟨a.natAbs, Int.natAbs_pos.2 ha0, ?_⟩
        rcases Int.natAbs_eq a with h | h
        · rw [← h]; exact ha
        · have := mul (-1) a ha
          rwa [show ((a.natAbs : ℕ) : ℤ) = -1 * a by omega]
      classical
      obtain ⟨n0, hn⟩ := Nat.find_spec pos
      refine ⟨Nat.find pos, Set.ext fun b => ⟨fun hb => ?_, ?_⟩⟩
      · -- the remainder of `b` lies in `I` and is less than `n`, so it is `0`
        have hpos : (0 : ℤ) < Nat.find pos := by exact_mod_cast n0
        have r0 := Int.emod_nonneg b hpos.ne'
        have r1 := Int.emod_lt_of_pos b hpos
        have rI : b % (Nat.find pos : ℤ) ∈ I := by
          have := add b hb _ (mul (-(b / (Nat.find pos : ℤ))) _ hn)
          rwa [show b + -(b / (Nat.find pos : ℤ)) * (Nat.find pos : ℤ) =
            b % (Nat.find pos : ℤ) by rw [Int.emod_def]; ring] at this
        have rz : b % (Nat.find pos : ℤ) = 0 := by
          by_contra hne
          have hlt : (b % (Nat.find pos : ℤ)).toNat < Nat.find pos := by omega
          exact Nat.find_min pos hlt ⟨by omega, by rwa [Int.toNat_of_nonneg r0]⟩
        exact ⟨b / (Nat.find pos : ℤ), (Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero rz)).symm⟩
      · rintro ⟨k, rfl⟩
        exact mul k _ hn
  · rintro _ ⟨k, rfl⟩ _ ⟨l, rfl⟩
    exact ⟨k + l, (add_mul _ _ _).symm⟩
  · rintro r _ ⟨k, rfl⟩
    exact ⟨r * k, (mul_assoc _ _ _).symm⟩

end Arche.Developments.OneGenerator.Claim3

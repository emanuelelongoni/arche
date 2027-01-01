import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.OneGenerator.Claim1

/-!
Certificate for the claim `m1` of `dev.mod.first.cyclic.one-element`, stated in the opening and in the
section "What the walk forgets". The clock with `n ≥ 1` hours is `ZMod n`.
-/

/-- The integer multiples of `x` in `ℤ/n`. -/
def multiples {n : ℕ} (x : ZMod n) : Set (ZMod n) := {h | ∃ r : ℤ, h = r • x}

/-- A multiple depends only on the class of the integer modulo `n`. -/
theorem mem_multiples {n : ℕ} (x h : ZMod n) : h ∈ multiples x ↔ ∃ r : ZMod n, h = r * x := by
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨r, zsmul_eq_mul _ _⟩
  · rintro ⟨r, rfl⟩
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective r
    exact ⟨k, (zsmul_eq_mul _ _).symm⟩

theorem kills_eight (r : ℤ) : r • (8 : ZMod 12) = 0 ↔ 3 ∣ r := by
  have h : r • (8 : ZMod 12) = ((r * 8 : ℤ) : ZMod 12) := by rw [zsmul_eq_mul]; push_cast; rfl
  rw [h, ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; omega

theorem kills_forty (r : ℤ) : r • (40 : ZMod 60) = 0 ↔ 3 ∣ r := by
  have h : r • (40 : ZMod 60) = ((r * 40 : ℤ) : ZMod 60) := by rw [zsmul_eq_mul]; push_cast; rfl
  rw [h, ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; omega

/-- The claim `m1`. -/
theorem certificate :
    -- the multiples of `8` and of `40`, and the walks: `0`, `1`, `2`, `3` steps
    (multiples (8 : ZMod 12) = {0, 8, 4} ∧ multiples (40 : ZMod 60) = {0, 40, 20}) ∧
    (((1 : ℤ) • (8 : ZMod 12) = 8 ∧ (2 : ℤ) • (8 : ZMod 12) = 4 ∧ (3 : ℤ) • (8 : ZMod 12) = 0) ∧
      (1 : ℤ) • (40 : ZMod 60) = 40 ∧ (2 : ℤ) • (40 : ZMod 60) = 20 ∧
      (3 : ℤ) • (40 : ZMod 60) = 0) ∧
    -- what kills them
    ((∀ r : ℤ, r • (8 : ZMod 12) = 0 ↔ 3 ∣ r) ∧ ∀ r : ℤ, r • (40 : ZMod 60) = 0 ↔ 3 ∣ r) ∧
    -- when two numbers of steps lead to the same place
    ((∀ r s : ℤ, r • (8 : ZMod 12) = s • (8 : ZMod 12) ↔ 3 ∣ r - s) ∧
      ∀ r s : ℤ, 3 ∣ r - s ↔ r • (40 : ZMod 60) = s • (40 : ZMod 60)) ∧
    -- `9` has four multiples, and `5` has twelve
    ((multiples (9 : ZMod 12)).ncard = 4 ∧ (multiples (5 : ZMod 12)).ncard = 12) := by
  have h9 : multiples (9 : ZMod 12) = (({0, 9, 6, 3} : Finset (ZMod 12)) : Set (ZMod 12)) := by
    ext h
    rw [mem_multiples, Finset.mem_coe]
    revert h; decide
  have h5 : multiples (5 : ZMod 12) = ((Finset.univ : Finset (ZMod 12)) : Set (ZMod 12)) := by
    ext h
    rw [mem_multiples, Finset.mem_coe]
    revert h; decide
  refine ⟨⟨?_, ?_⟩, by decide, ⟨kills_eight, kills_forty⟩, ⟨fun r s => ?_, fun r s => ?_⟩, ?_, ?_⟩
  · ext h
    rw [mem_multiples]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    revert h; decide
  · ext h
    rw [mem_multiples]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    revert h; decide +kernel
  · rw [← kills_eight, sub_smul, sub_eq_zero]
  · rw [← kills_forty, sub_smul, sub_eq_zero]
  · rw [h9, Set.ncard_coe_finset]; decide
  · rw [h5, Set.ncard_coe_finset]; decide

end Arche.Developments.OneGenerator.Claim1

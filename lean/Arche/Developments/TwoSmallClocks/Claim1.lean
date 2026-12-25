import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Arche.Developments.TwoSmallClocks.Claim1

/-!
Certificate for the claim `m1` of `dev.mod.sequences.sections.two-small-clocks`, stated in the opening
and in the section "Look for a way back".
-/

open Function

/-- The remainder modulo `d` of an hour on the clock with `n` hours, if `d` divides `n`. -/
abbrev rem {n : ℕ} (d : ℕ) (h : d ∣ n) : ZMod n →+* ZMod d := ZMod.castHom h (ZMod d)

/-- What the clocks with four and with three hours show at one of twelve hours. -/
def twelve (x : ZMod 12) : ZMod 4 × ZMod 3 := (rem 4 (by norm_num) x, rem 3 (by norm_num) x)

/-- What the clocks with four and with two hours show at one of eight hours. -/
def eight (x : ZMod 8) : ZMod 4 × ZMod 2 := (rem 4 (by norm_num) x, rem 2 (by norm_num) x)

/-- The claim `m1`. -/
theorem certificate :
    -- the two maps are the remainders
    (∀ x : ℤ, twelve (x : ZMod 12) = ((x : ZMod 4), (x : ZMod 3))) ∧
    (∀ x : ℤ, eight (x : ZMod 8) = ((x : ZMod 4), (x : ZMod 2))) ∧
    -- the first is a bijection, and `11`, and no other hour, goes to `(3, 2)`
    Bijective twelve ∧ twelve 11 = (3, 2) ∧ (∀ x, twelve x = (3, 2) → x = 11) ∧
    -- the second is not injective: whenever the clock with four hours shows `1`, the other shows `1`
    ¬ Injective eight ∧ (∀ x, (eight x).1 = 1 → (eight x).2 = 1) ∧
    -- each of the twelve hours is a sum from `{0, 3, 6, 9}` and `{0, 4, 8}` in exactly one way
    (∀ x : ZMod 12, ∃! p : ZMod 12 × ZMod 12, p.1 ∈ ({0, 3, 6, 9} : Finset (ZMod 12)) ∧
      p.2 ∈ ({0, 4, 8} : Finset (ZMod 12)) ∧ x = p.1 + p.2) ∧
    -- `2b = 0` among eight hours
    ∀ b : ZMod 8, 2 * b = 0 ↔ b = 0 ∨ b = 4 := by
  have sums : ∀ x : ZMod 12, ∃ a ∈ ({0, 3, 6, 9} : Finset (ZMod 12)),
      ∃ c ∈ ({0, 4, 8} : Finset (ZMod 12)), x = a + c ∧
        ∀ a' ∈ ({0, 3, 6, 9} : Finset (ZMod 12)), ∀ c' ∈ ({0, 4, 8} : Finset (ZMod 12)),
          x = a' + c' → a' = a ∧ c' = c := by decide
  refine ⟨fun x => by simp [twelve], fun x => by simp [eight],
    ⟨by unfold Injective; decide, by unfold Surjective; decide⟩, by decide, by decide,
    by unfold Injective; decide, by decide, fun x => ?_, by decide⟩
  obtain ⟨a, ha, c, hc, e, uniq⟩ := sums x
  exact ⟨(a, c), ⟨ha, hc, e⟩, fun p hp => Prod.ext_iff.2 (uniq _ hp.1 _ hp.2.1 hp.2.2)⟩

end Arche.Developments.TwoSmallClocks.Claim1

import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.GlueThreeWays.Claim1

/-!
Certificate for the claim `m1` of `dev.ring.spec.glue.three-ways`, stated in the opening.
-/

/-- The rational number `r` is an integer. -/
def Whole (r : ℚ) : Prop := ∃ n : ℤ, r = n

/-- A rational number is an integer exactly if its denominator in lowest terms is `1`. -/
theorem whole_iff {r : ℚ} : Whole r ↔ r.den = 1 :=
  ⟨by rintro ⟨n, rfl⟩; exact Rat.den_intCast n, fun h => ⟨r.num, ((Rat.den_eq_one_iff r).1 h).symm⟩⟩

/-- The claim `m1`. -/
theorem certificate :
    -- the formula, and that `r` is an integer
    (∀ (r : ℚ) (a b c : ℤ), (a : ℚ) = 36 * r → (b : ℚ) = 100 * r → (c : ℚ) = 225 * r →
      r = b + c - 9 * a ∧ Whole r) ∧
    -- no two of the three conditions are enough
    ((Whole (36 * (1 / 4)) ∧ Whole (100 * (1 / 4)) ∧ ¬ Whole (1 / 4)) ∧
      (Whole (36 * (1 / 9)) ∧ Whole (225 * (1 / 9)) ∧ ¬ Whole (1 / 9)) ∧
      (Whole (100 * (1 / 25)) ∧ Whole (225 * (1 / 25)) ∧ ¬ Whole (1 / 25))) ∧
    -- `6`, `10`, `15` are enough
    (∀ r : ℚ, r = 6 * r + 10 * r - 15 * r ∧
      (Whole (6 * r) → Whole (10 * r) → Whole (15 * r) → Whole r)) ∧
    -- `6`, `10`, `14` are not
    (Whole (6 * (1 / 2)) ∧ Whole (10 * (1 / 2)) ∧ Whole (14 * (1 / 2)) ∧ ¬ Whole (1 / 2)) := by
  refine ⟨fun r a b c ha hb hc => ?_, ?_, fun r => ⟨by ring, ?_⟩, ?_⟩
  · have h : r = b + c - 9 * a := by rw [ha, hb, hc]; ring
    exact ⟨h, b + c - 9 * a, by push_cast; exact h⟩
  · simp only [whole_iff]
    norm_num
  · rintro ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩
    exact ⟨a + b - c, by push_cast; linarith⟩
  · simp only [whole_iff]
    norm_num

end Arche.Developments.GlueThreeWays.Claim1

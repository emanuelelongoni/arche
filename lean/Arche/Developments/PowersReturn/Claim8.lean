import Arche.Developments.PowersReturn.Claim1
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum.Prime

set_option autoImplicit false

namespace Arche.Developments.PowersReturn.Claim8

/-!
Certificate for the claim `m8` of `dev.grp.cosets.fermat-euler.what-powers-do`, stated in the
problem "When all shuffles are needed". Packs and the shuffle are those of `Claim1`.
-/

open Claim1

universe u

/-- The claim `m8`. A pack is any list of pairwise different cards. -/
theorem certificate :
    -- a pack of `2 r` cards, `r ≥ 2`
    (∀ (α : Type u) (r : ℕ), 2 ≤ r → ∀ l : List α, l.length = 2 * r → l.Nodup →
      -- it is back in its first order after `φ(2 r - 1)` shuffles, and this number is at least 1
      -- and at most `2 r - 2`
      (shuffle^[(2 * r - 1).totient] l = l ∧ 1 ≤ (2 * r - 1).totient ∧
        (2 * r - 1).totient ≤ 2 * r - 2) ∧
      -- if the least number of shuffles that brings it back is `2 r - 2`, then `2 r - 1` is prime
      (IsLeast {k | 1 ≤ k ∧ shuffle^[k] l = l} (2 * r - 2) → (2 * r - 1).Prime)) ∧
    -- the converse is false: for `r = 4` the number 7 is prime, and the least number is 3, not 6
    (2 * 4 - 1 = 7 ∧ Nat.Prime 7 ∧ ∀ (α : Type u) (l : List α), l.length = 2 * 4 → l.Nodup →
      IsLeast {k | 1 ≤ k ∧ shuffle^[k] l = l} 3 ∧
      ¬ IsLeast {k | 1 ≤ k ∧ shuffle^[k] l = l} (2 * 4 - 2)) := by
  refine ⟨fun α r hr l hl hd => ?_, by norm_num, by norm_num, fun α l hl hd => ?_⟩
  · have hback : shuffle^[(2 * r - 1).totient] l = l := by
      rw [back_iff hr hl hd]
      refine Nat.ModEq.pow_totient ?_
      rw [Nat.coprime_two_left]
      exact ⟨r - 1, by omega⟩
    have hpos : 1 ≤ (2 * r - 1).totient := Nat.totient_pos.2 (by omega)
    have hlt : (2 * r - 1).totient < 2 * r - 1 := Nat.totient_lt _ (by omega)
    refine ⟨⟨hback, hpos, by omega⟩, fun hleast => ?_⟩
    have := hleast.2 ⟨hpos, hback⟩
    exact (Nat.totient_eq_iff_prime (by omega)).1 (by omega)
  · have h3 := (Claim1.certificate.2 α l hd).2.2 hl
    exact ⟨h3, fun h6 => absurd (h6.unique h3) (by norm_num)⟩

end Arche.Developments.PowersReturn.Claim8

import Arche.Developments.OneNumber.Claim1

set_option autoImplicit false

namespace Arche.Developments.OneNumber.Claim8

/-!
Certificate for the claim `m8` of `dev.cat.pairing.cantor.one-number-two-answers`, stated in the answer to "A
whole book". `cantor` is the pairing `c` by diagonals, and `a :: l` is the list that begins with `a` and
has the rest `l`.
-/

open Arche.Lessons.Category.PairingSchemes (cantor cantorScheme)
open Arche.Developments.OneNumber.Claim1 (cantor_eq cantor_inj two_triangle)

/-- The number of a list: `0` for the empty list, and `1 + c(a, r)` for a list that begins with `a` and
whose rest has the number `r`. -/
def L : List ℕ → ℕ
  | [] => 0
  | a :: l => 1 + cantor a (L l)

/-- `r ≤ c(a, r)`, by the argument of the text: `c(a, r) ≥ d(d + 1)/2 ≥ d ≥ r` for `d = a + r`. -/
theorem le_cantor (a r : ℕ) : r ≤ cantor a r := by
  have h := cantor_eq a r
  have t := two_triangle (a + r)
  have s : 2 * (a + r) ≤ (a + r) * (a + r + 1) := by
    rcases Nat.eq_zero_or_pos (a + r) with z | p
    · rw [z]
    · rw [mul_comm]
      exact Nat.mul_le_mul_left _ (by omega)
  omega

/-- Every number belongs to exactly one list, by induction on the number. -/
theorem one_list (N : ℕ) : ∃! l, L l = N := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    rcases N with _ | N
    · refine ⟨[], rfl, fun l hl => ?_⟩
      cases l with
      | nil => rfl
      | cons a l =>
        have : 1 + cantor a (L l) = 0 := hl
        omega
    · obtain ⟨⟨a, r⟩, hp, _⟩ := cantorScheme.2.2.1 N
      have hp : cantor a r = N := hp
      have small := le_cantor a r
      obtain ⟨l, hl, only⟩ := ih r (by omega)
      refine ⟨a :: l, ?_, fun l' hl' => ?_⟩
      · change 1 + cantor a (L l) = N + 1
        rw [hl, hp, add_comm]
      · cases l' with
        | nil => exact absurd hl' (Nat.succ_ne_zero N).symm
        | cons a' l' =>
          have e : 1 + cantor a' (L l') = N + 1 := hl'
          obtain ⟨rfl, h⟩ := cantor_inj (show cantor a' (L l') = cantor a r by omega)
          rw [only l' h]

/-- The claim `m8`. -/
theorem certificate :
    (L [] = 0 ∧ ∀ a l, L (a :: l) = 1 + cantor a (L l)) ∧
    Function.Bijective L ∧
    (∀ a r, r ≤ cantor a r) ∧
    L [0] = 1 ∧ ∀ l, L l = 5 ↔ l = [1, 0] := by
  have bij : Function.Bijective L := Function.bijective_iff_existsUnique L |>.2 one_list
  refine ⟨⟨rfl, fun _ _ => rfl⟩, bij, le_cantor, by decide, fun l => ⟨fun h => ?_, ?_⟩⟩
  · exact bij.1 (h.trans (by decide : 5 = L [1, 0]))
  · rintro rfl
    decide

end Arche.Developments.OneNumber.Claim8

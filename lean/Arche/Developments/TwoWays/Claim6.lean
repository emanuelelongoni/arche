import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.TwoWays.Claim6

/-!
Certificate for the claim `m6` of `dev.comb.tally.double-count.two-ways`, stated in the section "When
the table does not end".

Rows and columns are numbered `0, 1, 2, …`. The row `r` lies in the group of four with the number
`r / 4`, rounded down, and the column `c` in the group of seven with the number `c / 7`, rounded down.
-/

/-- The table: the row `r` and the column `c` are marked if their groups have the same number. -/
def R (r c : ℕ) : Prop := r / 4 = c / 7

/-- The group of `d` with the number `q` has exactly `d` members. -/
lemma card_group {d : ℕ} (hd : 0 < d) (q : ℕ) : Nat.card {n // n / d = q} = d := by
  have e : {n | n / d = q} = ↑(Finset.Ico (q * d) (q * d + d)) := by
    ext n
    rw [Set.mem_ofPred_eq, Finset.coe_Ico, Set.mem_Ico, Nat.div_eq_iff hd]
    omega
  change Nat.card ({n | n / d = q} : Set ℕ) = d
  rw [e, Nat.card_coe_set_eq, Set.ncard_coe_finset, Nat.card_Ico, Nat.add_sub_cancel_left]

/-- The claim `m6`: exactly `7` marks in every row and exactly `4` marks in every column. -/
theorem certificate :
    (∀ r, Nat.card {c // R r c} = 7) ∧ ∀ c, Nat.card {r // R r c} = 4 := by
  refine ⟨fun r => ?_, fun c => card_group (by norm_num) (c / 7)⟩
  simpa only [R, eq_comm] using card_group (d := 7) (by norm_num) (r / 4)

end Arche.Developments.TwoWays.Claim6

import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Tactic.Abel

set_option autoImplicit false

namespace Arche.Developments.RingCrtPairWhichRemaindersOccur.Claim5

/-!
Certificate for the claim `m5` of `dev.ring.crt.pair.which-remainders-occur`, stated in the section
"What did we use?": for two subgroups `I` and `J` of any abelian group, the pairs of remainders
that occur are the same as for ideals.

The argument is the one that the text gives for ideals. It only adds and subtracts.
-/

universe u

/-- The claim `m5`. -/
theorem certificate (A : Type u) [AddCommGroup A] (I J : AddSubgroup A) (r s : A) :
    (∃ x : A, x - r ∈ I ∧ x - s ∈ J) ↔ ∃ i ∈ I, ∃ j ∈ J, r - s = i + j := by
  constructor
  · -- `r - s = (x - s) - (x - r)`
    rintro ⟨x, hr, hs⟩
    exact ⟨-(x - r), neg_mem hr, x - s, hs, by abel⟩
  · -- `x = r - i = s + j`
    rintro ⟨i, hi, j, hj, h⟩
    have e : r - i = s + j := by rw [sub_eq_iff_eq_add, add_assoc, add_comm j i, ← h]; abel
    refine ⟨r - i, ?_, ?_⟩
    · rw [sub_sub_cancel_left]
      exact neg_mem hi
    · rw [e, add_sub_cancel_left]
      exact hj

end Arche.Developments.RingCrtPairWhichRemaindersOccur.Claim5

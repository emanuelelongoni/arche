import Arche.Lessons.First.W8Division.Coins

set_option autoImplicit false

namespace Arche.Developments.ReachedFromTwo.Claim1

open Arche.Lessons.First.W8Division.Coins

/-!
Certificate for the claim `m1` of `dev.nt.division.linear-equation.reached-from-two`, stated in the
opening and in the section "Without change".

`Payable a b n` says that `n = a x + b y` with integers `x, y ≥ 0`.
-/

/-- The claim `m1`. -/
theorem certificate :
    -- coins of 3 and 5, without change: among the integers `n ≥ 0` exactly 1, 2, 4, 7 cannot be paid
    {n : ℤ | 0 ≤ n ∧ ¬Payable 3 5 n} = {1, 2, 4, 7} ∧
    -- with change every integer is `3x + 5y`
    (∀ n : ℤ, ∃ x y : ℤ, n = 3 * x + 5 * y) ∧
    -- coins of 97 and 101: the largest integer that cannot be paid is 9599
    IsGreatest {n : ℤ | ¬Payable 97 101 n} 9599 ∧
    -- exactly 4800 integers `n ≥ 0` cannot be paid
    {n : ℤ | 0 ≤ n ∧ ¬Payable 97 101 n}.ncard = 4800 ∧
    -- 5000 cannot be paid
    ((5000 : ℤ) = 97 * 63 - 101 * 11 ∧ ¬Payable 97 101 5000) ∧
    -- its partner 4599 can, with 37 coins of 97 and 10 coins of 101
    ((4599 : ℤ) = 97 * 37 + 101 * 10 ∧ Payable 97 101 4599) := by
  have h : Int.gcd 97 101 = 1 := by decide
  refine ⟨three_five, fun n => ⟨2 * n, -n, by ring⟩, ⟨?_, fun n hn => ?_⟩, ?_,
    ⟨by norm_num, ?_⟩, by norm_num, 37, 10, by norm_num⟩
  · have := partner_not_payable (a := 97) (b := 101) (by norm_num) (by norm_num) h
    norm_num at this
    exact this
  · by_contra hlt
    exact hn (large_payable (by norm_num) (by norm_num) h (by omega))
  · have := (count (a := 97) (b := 101) (by norm_num) (by norm_num) h).2
    omega
  · rw [payable_iff (x := 63) (y := -11) (by norm_num) (by norm_num) h ⟨by norm_num, by norm_num⟩]
    norm_num

end Arche.Developments.ReachedFromTwo.Claim1

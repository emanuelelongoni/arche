import Arche.Developments.DistancesAlone.Basic

set_option autoImplicit false

namespace Arche.Developments.DistancesAlone.Claim11

/-!
Certificate for the claim `m11` of `dev.ana.near.limits.distances-alone`, stated in
the problem "Sums and limits together".
-/

open Filter Topology
open Arche.Lessons.First.W5Near.PowersOfTwo Arche.Lessons.First.W5Near.SameLimits

/-- The argument of the solution. It uses the continuity at 0 only. -/
theorem of_contAt_zero (f : ℤ → ℝ) (cont : ContAt d line f 0)
    (add : ∀ m n, f (m + n) = f m + f n) : ∀ n, f n = 0 := by
  have zero : f 0 = 0 := by
    have := add 0 0
    rw [add_zero] at this
    linarith
  have mul (n : ℕ) : f n = n * f 1 := by
    induction n with
    | zero => simp [zero]
    | succ n ih => push_cast; rw [add, ih]; ring
  have two : Lim d (fun n => 2 ^ n) 0 := by
    simpa only [Lim, d, sub_zero, size_two_pow] using inv_pow_lim (b := 2) (by norm_num)
  have lim := cont.lim isDistance_d isDistance_line two
  have one : f 1 = 0 := by
    have low (n : ℕ) : |f 1| ≤ line (f (2 ^ n)) (f 0) := by
      have e : f (2 ^ n) = 2 ^ n * f 1 := by
        have := mul (2 ^ n)
        push_cast at this
        exact this
      rw [line, zero, sub_zero, e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ n)]
      exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ one_le_two)
    exact abs_nonpos_iff.1 (ge_of_tendsto' lim low)
  have nat (n : ℕ) : f n = 0 := by rw [mul, one, mul_zero]
  intro n
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · exact nat k
  · have := add (-k) k
    rw [neg_add_cancel, zero, nat, add_zero] at this
    exact this.symm

/-- The claim `m11`: a continuous map from the integers with the halving distance to the real line that
respects sums is 0 everywhere. -/
theorem certificate (f : ℤ → ℝ) (cont : ∀ p, ContAt d line f p)
    (add : ∀ m n, f (m + n) = f m + f n) : ∀ n, f n = 0 :=
  of_contAt_zero f (cont 0) add

end Arche.Developments.DistancesAlone.Claim11

import Mathlib.Tactic

namespace Arche.Lessons.Diophantine.Jumping

/-- Step 1: the second root is positive when `k` is not a square. -/
lemma secondRoot {a b k : ℤ} (hb : 0 < b) (hk : 0 < k)
    (h : a ^ 2 + b ^ 2 = k * (a * b + 1)) (ns : ¬ IsSquare k) :
    (k * b - a) ^ 2 - k * b * (k * b - a) + b ^ 2 - k = 0 ∧ 0 < k * b - a := by
  have e : (k * b - a) ^ 2 - k * b * (k * b - a) + b ^ 2 - k = 0 := by linear_combination h
  refine ⟨e, ?_⟩
  set c := k * b - a
  rcases lt_trichotomy c 0 with n | z | p
  · exfalso
    have kb : k ≤ k * b := le_mul_of_one_le_right hk.le hb
    have : k ≤ -(k * b * c) := by nlinarith
    nlinarith [sq_nonneg c, pow_pos hb 2]
  · exfalso
    rw [z] at e
    exact ns ⟨b, by linarith⟩
  · exact p

/-- x.nt.diophantine.jumping.solution -/
theorem jumping (a b : ℤ) (ha : 0 < a) (hb : 0 < b) (h : a * b + 1 ∣ a ^ 2 + b ^ 2) :
    ∃ s : ℤ, (a ^ 2 + b ^ 2) / (a * b + 1) = s ^ 2 := by
  have pos : 0 < a * b + 1 := by positivity
  obtain ⟨k, hk⟩ := h
  rw [hk, Int.mul_ediv_cancel_left _ pos.ne']
  have k0 : 0 < k := by
    have : 0 < (a * b + 1) * k := by rw [← hk]; positivity
    exact (mul_pos_iff_of_pos_left pos).mp this
  by_contra ns
  have ns' : ¬ IsSquare k := fun ⟨s, hs⟩ => ns ⟨s, by rw [hs]; ring⟩
  clear ns
  -- a pair with this quotient and the smallest sum
  induction hn : (a + b).toNat using Nat.strong_induction_on generalizing a b with
  | _ n ih =>
    wlog le : b ≤ a generalizing a b
    · exact this b a hb ha (by positivity) (by linear_combination hk)
        (by rw [add_comm, hn]) (by omega)
    obtain ⟨e, c0⟩ := secondRoot hb k0 (a := a) (by linear_combination hk) ns'
    -- Step 2
    have prod : a * (k * b - a) = b ^ 2 - k := by linear_combination -hk
    have lt : k * b - a < a := by
      have : a * (k * b - a) < a * a := by nlinarith
      exact lt_of_mul_lt_mul_left this ha.le
    exact ih _ (by omega) (k * b - a) b c0 hb (by positivity) (by linear_combination e) rfl

end Arche.Lessons.Diophantine.Jumping

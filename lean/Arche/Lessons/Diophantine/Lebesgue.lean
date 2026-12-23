import Arche.Lessons.Reciprocity.MinusOne
import Mathlib.Tactic

namespace Arche.Lessons.Diophantine.Lebesgue

/-- Step 1. -/
lemma odd_x {x y : ℤ} (h : y ^ 2 = x ^ 3 + 7) : Odd x := by
  by_contra k
  obtain ⟨m, rfl⟩ := (Int.not_odd_iff_even.mp k).two_dvd
  have : y ^ 2 % 8 = 7 := by rw [h]; ring_nf; omega
  have r : y % 8 = 0 ∨ y % 8 = 1 ∨ y % 8 = 2 ∨ y % 8 = 3 ∨ y % 8 = 4 ∨ y % 8 = 5 ∨
      y % 8 = 6 ∨ y % 8 = 7 := by omega
  rcases r with r | r | r | r | r | r | r | r <;> simp [pow_two, Int.mul_emod, r] at this

/-- A product of primes that are `1` modulo `4` is `1` modulo `4`, so an odd number that is `3`
modulo `4` has a prime divisor that is `3` modulo `4`. -/
lemma primeDivisor (n : ℕ) (h : n % 4 = 3) : ∃ q, q.Prime ∧ q ∣ n ∧ q % 4 = 3 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have n1 : n ≠ 1 := by omega
    have hp := Nat.minFac_prime n1
    obtain ⟨m, hm⟩ := Nat.minFac_dvd n
    set p := n.minFac
    have po : p % 4 = 1 ∨ p % 4 = 3 := by
      have : p % 2 = 1 := by
        by_contra k
        have : 2 ∣ n := (show 2 ∣ p by omega).trans (Nat.minFac_dvd n)
        omega
      omega
    rcases po with e | e
    · have m3 : m % 4 = 3 := by
        rw [hm, Nat.mul_mod, e] at h; omega
      have lt : m < n := by
        rw [hm]; exact lt_mul_of_one_lt_left (by omega) hp.one_lt
      obtain ⟨q, a, b, c⟩ := ih m lt m3
      exact ⟨q, a, b.trans ⟨p, by rw [hm, mul_comm]⟩, c⟩
    · exact ⟨p, hp, Nat.minFac_dvd n, e⟩

/-- x.nt.diophantine.lebesgue.solution -/
theorem lebesgue : ¬ ∃ x y : ℤ, y ^ 2 = x ^ 3 + 7 := by
  rintro ⟨x, y, h⟩
  obtain ⟨k, hk⟩ := odd_x h
  have e : y ^ 2 + 1 = (x + 2) * (x ^ 2 - 2 * x + 4) := by linear_combination h
  have sq : x ^ 2 - 2 * x + 4 = (x - 1) ^ 2 + 3 := by ring
  have m4 : x ^ 2 - 2 * x + 4 = 4 * k ^ 2 + 3 := by rw [sq, hk]; ring
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ x ^ 2 - 2 * x + 4 by
    rw [sq]; positivity)
  obtain ⟨q, hq, dvd, q3⟩ := primeDivisor n (by omega)
  have : Fact q.Prime := ⟨hq⟩
  have d : (q : ℤ) ∣ y ^ 2 + 1 := by
    rw [e, hn]; exact (Int.natCast_dvd_natCast.mpr dvd).mul_left _
  have z := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr d
  push_cast at z
  have s : IsSquare (-1 : ZMod q) := ⟨y, by linear_combination -z⟩
  have := (Reciprocity.MinusOne.byEuler (p := q) (Nat.odd_iff.mpr (by omega))).2.mp s
  omega

end Arche.Lessons.Diophantine.Lebesgue

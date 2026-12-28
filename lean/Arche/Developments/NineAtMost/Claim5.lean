import Arche.Lessons.Next.N1Cancel.FiniteRings
import Mathlib.Algebra.Field.ZMod

set_option autoImplicit false

namespace Arche.Developments.NineAtMost.Claim5

/-!
Certificate for the claim `m5` of `dev.ring.cancel.few-divisors.nine-at-most`, stated in the section
"The clocks". The clock with `n` hours is `ZMod n`.
-/

open Arche.Lessons.Next.N1Cancel.FiniteRings

/-- If `gcd(a, n) > 1`, then `n / gcd(a, n)` is not `0` on the clock, and `a` kills it. -/
theorem killed {n a : ℕ} (hn : 0 < n) (h : 1 < a.gcd n) :
    ((n / a.gcd n : ℕ) : ZMod n) ≠ 0 ∧ (a : ZMod n) * ((n / a.gcd n : ℕ) : ZMod n) = 0 := by
  have dn := Nat.gcd_dvd_right a n
  obtain ⟨c, hc⟩ := Nat.gcd_dvd_left a n
  constructor
  · rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h0 => (Nat.div_lt_self hn h).not_ge
      (Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hn dn) (by omega)) h0)
  · rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    refine ⟨c, ?_⟩
    calc a * (n / a.gcd n) = a.gcd n * c * (n / a.gcd n) := by rw [← hc]
      _ = a.gcd n * (n / a.gcd n) * c := by ring
      _ = n * c := by rw [Nat.mul_div_cancel' dn]

/-- The hour `a` with `0 < a < n` is a zero divisor exactly if `gcd(a, n) > 1`. -/
theorem divisor_iff {n a : ℕ} (ha : 0 < a) (hlt : a < n) :
    IsLeftZeroDivisor (a : ZMod n) ↔ 1 < a.gcd n := by
  constructor
  · intro h
    by_contra hg
    have hg1 : a.gcd n = 1 := by have := Nat.gcd_pos_of_pos_left n ha; omega
    exact unit_not_left ((ZMod.isUnit_iff_coprime a n).mpr hg1) h
  · intro h
    refine ⟨?_, _, killed (by omega) h⟩
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h0 => hlt.not_ge (Nat.le_of_dvd ha h0)

/-- The claim `m5`. -/
theorem certificate :
    -- the hour `a` is a zero divisor if and only if `gcd(a, n) > 1`, and otherwise it is a unit
    (∀ n a : ℕ, 2 ≤ n → 0 < a → a < n →
      (IsLeftZeroDivisor (a : ZMod n) ↔ 1 < a.gcd n) ∧
      (IsRightZeroDivisor (a : ZMod n) ↔ 1 < a.gcd n) ∧
      (¬ 1 < a.gcd n → IsUnit (a : ZMod n)) ∧
      -- the witness in the text
      (1 < a.gcd n → ((n / a.gcd n : ℕ) : ZMod n) ≠ 0 ∧
        (a : ZMod n) * ((n / a.gcd n : ℕ) : ZMod n) = 0)) ∧
    -- the ring `ℤ/n` is a field if and only if `n` is a prime
    (∀ n : ℕ, 1 ≤ n → (IsField (ZMod n) ↔ n.Prime)) := by
  refine ⟨fun n a _ ha hlt => ⟨divisor_iff ha hlt, ?_, fun h => ?_, killed (by omega)⟩,
    fun n hn => ⟨fun hF => ?_, fun hp => ?_⟩⟩
  · rw [← divisor_iff ha hlt]
    simp only [IsLeftZeroDivisor, IsRightZeroDivisor, mul_comm (a : ZMod n)]
  · refine (ZMod.isUnit_iff_coprime a n).mpr ?_
    have := Nat.gcd_pos_of_pos_left n ha
    change a.gcd n = 1
    omega
  · have hn1 : n ≠ 1 := by
      rintro rfl
      obtain ⟨x, y, h⟩ := hF.exists_pair_ne
      exact h (Subsingleton.elim _ _)
    refine Nat.prime_def_lt.mpr ⟨by omega, fun m hm hd => ?_⟩
    have mp := Nat.pos_of_dvd_of_pos hd hn
    by_contra h
    obtain ⟨h0, x, hx, hax⟩ := (divisor_iff mp hm).mpr (by rw [Nat.gcd_eq_left hd]; omega)
    obtain ⟨y, hy⟩ := hF.mul_inv_cancel h0
    exact unit_not_left (IsUnit.of_mul_eq_one y hy) ⟨h0, x, hx, hax⟩
  · have : Fact n.Prime := ⟨hp⟩
    exact Field.toIsField _

end Arche.Developments.NineAtMost.Claim5

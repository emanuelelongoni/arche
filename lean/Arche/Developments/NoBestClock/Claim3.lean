import Arche.Developments.NoBestClock.Claim1
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace Arche.Developments.NoBestClock.Claim3

/-!
Certificate for the claim `m3` of `dev.cat.universal.best-quotient.no-best-clock`, stated in the problem
"A number that only the clocks know". The proof is the one of the solution.
-/

open Finset Nat
open Arche.Developments.NoBestClock.Claim1

/-- `1! + 2! + … + n!`. -/
def total (n : ℕ) : ℕ := ∑ k ∈ Icc 1 n, k !

theorem total_succ (n : ℕ) : total (n + 1) = total n + (n + 1)! :=
  sum_Icc_succ_top (by omega) _

/-- The hand position `a n` in `ℤ/n` is the class of `1! + 2! + … + n!`. -/
def a : Clocks := fun n => (total n : ZMod n)

/-- `k` reduced modulo `m`, for a divisor `m` of `n`: the homomorphism `ℤ/n → ℤ/m` that sends the class
of `z` to the class of `z`. -/
abbrev reduce {m n : ℕ+} (h : (m : ℕ) ∣ n) : ZMod n →+* ZMod m := ZMod.castHom h (ZMod m)

/-- If `n ≥ m`, then the terms after `m!` are `0` modulo `m`. -/
theorem total_mod {m n : ℕ} (hm : 1 ≤ m) (h : m ≤ n + 1) :
    ∀ d, ((total (n + d) : ℕ) : ZMod m) = (total n : ZMod m)
  | 0 => rfl
  | d + 1 => by
    have zero : (((n + d + 1)! : ℕ) : ZMod m) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).2 (Nat.dvd_factorial hm (by omega))
    rw [← Nat.add_assoc, total_succ, Nat.cast_add, zero, add_zero, total_mod hm h d]

/-- The positions agree. -/
theorem agree {m n : ℕ+} (h : (m : ℕ) ∣ n) : reduce h (a n) = a m := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.le_of_dvd n.pos h)
  change reduce h ((total n : ℕ) : ZMod n) = _
  rw [map_natCast, hd]
  exact total_mod m.pos (Nat.le_succ _) d

/-- `s_N < N!` for `N = M + 1 ≥ 2`. -/
theorem total_lt : ∀ {M : ℕ}, 1 ≤ M → total M < (M + 1)!
  | 1, _ => by decide
  | M + 2, _ => by
    have ih := total_lt (M := M + 1) (by omega)
    have e : (M + 2 + 1)! = (M + 3) * (M + 2)! := Nat.factorial_succ _
    have : (M + 1 + 1)! = (M + 2)! := rfl
    rw [total_succ, e]
    nlinarith

/-- In the clock with `N!` hours the hand stands at `s_N`, for `N = M + 1`. -/
theorem position (M : ℕ) : a ⟨(M + 1)!, Nat.factorial_pos _⟩ = (total M : ZMod (M + 1)!) := by
  have le : M ≤ (M + 1)! := (Nat.le_succ M).trans (Nat.self_le_factorial _)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le le
  have key : ∀ d, ((total (M + d) : ℕ) : ZMod (M + 1)!) = (total M : ZMod (M + 1)!) := by
    intro d
    induction d with
    | zero => rfl
    | succ d ih =>
      have zero : (((M + d + 1)! : ℕ) : ZMod (M + 1)!) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).2 (Nat.factorial_dvd_factorial (by omega))
      rw [← Nat.add_assoc, total_succ, Nat.cast_add, zero, add_zero, ih]
  change ((total (M + 1)! : ℕ) : ZMod (M + 1)!) = _
  exact (congrArg (fun t => ((total t : ℕ) : ZMod (M + 1)!)) hd).trans (key d)

/-- An integer that gives the family is `s_N` or `s_N - N!` for all large `N = M + 1`. -/
theorem two_values {z : ℤ} (hz : ∀ n : ℕ+, (z : ZMod n) = a n) {M : ℕ} (h1 : 1 ≤ M)
    (hM : z.natAbs < (M + 1)!) :
    (0 ≤ z → z = total M) ∧ (z < 0 → z = total M - ((M + 1)! : ℕ)) := by
  have e := (hz ⟨(M + 1)!, Nat.factorial_pos _⟩).trans (position M)
  have dvd : (((M + 1)! : ℕ) : ℤ) ∣ z - total M := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact sub_eq_zero.2 e
  have lt := total_lt h1
  clear e
  generalize (M + 1)! = F at *
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := Int.eq_zero_of_abs_lt_dvd dvd (by rw [abs_lt]; omega)
    omega
  · have := Int.eq_zero_of_abs_lt_dvd (dvd.add (dvd_refl _)) (by rw [abs_lt]; omega)
    omega

/-- No integer gives the family. -/
theorem no_integer : ¬ ∃ z : ℤ, ∀ n : ℕ+, (z : ZMod n) = a n := by
  rintro ⟨z, hz⟩
  have large : ∀ M, z.natAbs ≤ M → z.natAbs < (M + 1)! := fun M h =>
    (Nat.lt_succ_of_le h).trans_le (Nat.self_le_factorial _)
  have h1 := two_values hz (M := z.natAbs + 1) (by omega) (large _ (by omega))
  have h2 := two_values hz (M := z.natAbs + 2) (by omega) (large _ (by omega))
  have s : total (z.natAbs + 2) = total (z.natAbs + 1) + (z.natAbs + 2)! := total_succ _
  have pos : 0 < (z.natAbs + 2)! := Nat.factorial_pos _
  have f : (z.natAbs + 2 + 1)! = (z.natAbs + 3) * (z.natAbs + 2)! := Nat.factorial_succ _
  have big : 3 * (z.natAbs + 2)! ≤ (z.natAbs + 2 + 1)! := by
    rw [f]
    exact Nat.mul_le_mul_right _ (by omega)
  have same : (z.natAbs + 1 + 1)! = (z.natAbs + 2)! := rfl
  rw [same] at h1
  generalize (z.natAbs + 2 + 1)! = F at *
  generalize (z.natAbs + 2)! = E at *
  rcases le_or_gt 0 z with h | h
  · have := h1.1 h
    have := h2.1 h
    omega
  · have := h1.2 h
    have := h2.2 h
    omega

/-- The claim `m3`. -/
theorem certificate :
    -- `a n` is the class of `1! + 2! + … + n!`
    (∀ n : ℕ+, a n = ((∑ k ∈ Icc 1 (n : ℕ), k ! : ℕ) : ZMod n)) ∧
    -- reducing modulo a divisor `m` of `n` sends the class of `z` to the class of `z`
    (∀ (m n : ℕ+) (h : (m : ℕ) ∣ n) (z : ℤ), reduce h (z : ZMod n) = (z : ZMod m)) ∧
    -- the `a n` agree
    (∀ (m n : ℕ+) (h : (m : ℕ) ∣ n), reduce h (a n) = a m) ∧
    -- and no integer gives them
    ¬ ∃ z : ℤ, ∀ n : ℕ+, (z : ZMod n) = a n :=
  ⟨fun _ => rfl, fun _ _ h z => map_intCast (reduce h) z, fun _ _ h => agree h, no_integer⟩

end Arche.Developments.NoBestClock.Claim3

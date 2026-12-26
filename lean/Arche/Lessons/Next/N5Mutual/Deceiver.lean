import Mathlib
import Arche.Lessons.Next.N5Mutual.ByDifference
import Arche.Lessons.Reciprocity.LocalGlobal

/-!
# A number that passes for a square for a long time

One more than the product of all primes up to `N` is a square modulo each of these primes, and it is
not a square. This is `x.nt.mutual.deceiver.solution`.
-/

namespace Arche.Lessons.Next.N5Mutual.Deceiver
open Finset

/-- The product of all primes up to `N`. -/
def P (N : ℕ) : ℕ := ∏ p ∈ Icc 1 N with p.Prime, p

/-- `2` divides the product exactly once. -/
lemma P_mod {N : ℕ} (hN : 2 ≤ N) : P N % 4 = 2 := by
  have mem : 2 ∈ (Icc 1 N).filter Nat.Prime := by simp [hN, Nat.prime_two]
  have rest : Odd (∏ p ∈ ((Icc 1 N).filter Nat.Prime).erase 2, p) :=
    Finset.prod_induction _ Odd (fun _ _ => Odd.mul) odd_one fun p hp => by
      rw [mem_erase, mem_filter] at hp
      exact hp.2.2.odd_of_ne_two hp.1
  rw [P, ← mul_prod_erase _ _ mem]
  obtain ⟨m, hm⟩ := rest
  rw [hm]
  omega

/-- Step 1. `P + 1` leaves `3` modulo `4`, and a square leaves `0` or `1`. -/
theorem step1 {N : ℕ} (hN : 2 ≤ N) : ¬∃ b : ℤ, ((P N + 1 : ℕ) : ℤ) = b ^ 2 := by
  rintro ⟨b, h⟩
  have e := P_mod hN
  have sq : b ^ 2 % 4 = 0 ∨ b ^ 2 % 4 = 1 := by
    rcases Int.even_or_odd' b with ⟨c, rfl | rfl⟩
    · left; ring_nf; omega
    · right; ring_nf; omega
  omega

/-- Step 2. Modulo a prime `p ≤ N` the number is `1 = 1²`. -/
theorem step2 {N p : ℕ} (hp : p.Prime) (h : p ≤ N) :
    ((P N + 1 : ℕ) : ZMod p) = 1 ^ 2 := by
  have d : p ∣ P N := dvd_prod_of_mem (fun p => p)
    (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.one_le, h⟩, hp⟩)
  rw [Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).mpr d]
  simp

local instance : Fact (Nat.Prime 19) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 3) := ⟨by norm_num⟩

lemma P7 : P 7 = 210 := by decide +kernel
lemma P11 : P 11 = 2310 := by decide +kernel

/-- Modulo `19` the number `2311` is `12`, and `(12/19) = (3/19) = -(19/3) = -1`. -/
theorem nineteen : (2311 : ZMod 19) = 12 ∧ legendreSym 19 12 = legendreSym 19 3 ∧
    legendreSym 19 3 = -legendreSym 3 19 ∧ legendreSym 3 19 = 1 ∧
    ¬IsSquare (2311 : ZMod 19) := by
  have c : (2311 : ZMod 19) = 12 := by decide
  have f : legendreSym 19 12 = legendreSym 19 3 := by
    simpa using ByDifference.four (p := 19) (by decide) 3
  have o : legendreSym 3 19 = 1 := by
    rw [ByDifference.class_eq (p := 3) (x := 19) (y := 1) (by norm_num)]
    exact legendreSym.at_one 3
  have l := ByDifference.law (p := 3) (q := 19) (by decide) (by decide) (by norm_num)
  have r : legendreSym 19 3 = -legendreSym 3 19 := by
    rw [show ((3 : ℕ) : ℤ) = 3 from rfl, show ((19 : ℕ) : ℤ) = 19 from rfl, o, mul_one] at l
    rw [o, l]
    decide
  refine ⟨c, f, r, o, ?_⟩
  rw [c]
  have n := (legendreSym.eq_neg_one_iff 19 (a := 12)).mp (by rw [f, r, o])
  simpa using n

/-- Step 3 for `N = 7`: the first prime for which `211` is not a square is `11`. -/
theorem seven : IsLeast {p : ℕ | p.Prime ∧ ¬IsSquare ((P 7 + 1 : ℕ) : ZMod p)} 11 := by
  constructor
  · refine ⟨by norm_num, ?_⟩
    rw [P7, show ((210 + 1 : ℕ) : ZMod 11) = 2 by decide]
    decide
  · rintro p ⟨hp, no⟩
    by_contra lt
    have lt : p < 11 := by omega
    have : p ≤ 7 := by
      interval_cases p <;> first | omega | (exfalso; revert hp; norm_num)
    exact no ⟨1, by rw [step2 hp this]; ring⟩

/-- Step 3 for `N = 11`: the first prime for which `2311` is not a square is `19`. -/
theorem eleven : IsLeast {p : ℕ | p.Prime ∧ ¬IsSquare ((P 11 + 1 : ℕ) : ZMod p)} 19 := by
  constructor
  · refine ⟨by norm_num, ?_⟩
    rw [P11]
    exact_mod_cast nineteen.2.2.2.2
  · rintro p ⟨hp, no⟩
    by_contra lt
    have lt : p < 19 := by omega
    have : p ≤ 11 ∨ p = 13 ∨ p = 17 := by
      interval_cases p <;> first | omega | (exfalso; revert hp; norm_num)
    rcases this with h | rfl | rfl
    · exact no ⟨1, by rw [step2 hp h]; ring⟩
    · exact no ⟨6, by rw [P11]; decide⟩
    · exact no ⟨4, by rw [P11]; decide⟩

/-- `x.nt.mutual.deceiver.solution`: all three parts, with the numbers of the third step. -/
theorem deceiver :
    (∀ N : ℕ, 2 ≤ N → (¬∃ b : ℤ, ((P N + 1 : ℕ) : ℤ) = b ^ 2) ∧
      ∀ p : ℕ, p.Prime → p ≤ N → IsSquare ((P N + 1 : ℕ) : ZMod p)) ∧
    (P 7 + 1 = 211 ∧ IsLeast {p : ℕ | p.Prime ∧ ¬IsSquare ((P 7 + 1 : ℕ) : ZMod p)} 11) ∧
    (P 11 + 1 = 2311 ∧ IsLeast {p : ℕ | p.Prime ∧ ¬IsSquare ((P 11 + 1 : ℕ) : ZMod p)} 19) ∧
    (¬∃ a : ℤ, (¬∃ b : ℤ, a = b ^ 2) ∧ ∀ p : ℕ, p.Prime → ∃ x : ℤ, (x : ZMod p) ^ 2 = a) ∧
    (211 = 19 * 11 + 2 ∧
      (∀ x : ZMod 11, x ≠ 0 ∧ IsSquare x ↔ x = 1 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 9) ∧
      ((2311 : ZMod 13) = 10 ∧ (10 : ZMod 13) = 6 ^ 2) ∧
      ((2311 : ZMod 17) = 16 ∧ (16 : ZMod 17) = 4 ^ 2) ∧ (2311 : ZMod 19) = 12) := by
  refine ⟨fun N hN => ⟨step1 hN, fun p hp h => ⟨1, by rw [step2 hp h]; ring⟩⟩,
    ⟨by rw [P7], seven⟩, ⟨by rw [P11], eleven⟩, ?_, by norm_num, by decide, by decide, by decide,
    nineteen.1⟩
  rintro ⟨a, no, h⟩
  exact no ((Reciprocity.LocalGlobal.localGlobal a).mp h)

end Arche.Lessons.Next.N5Mutual.Deceiver

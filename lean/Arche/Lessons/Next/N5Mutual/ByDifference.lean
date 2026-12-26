import Mathlib
import Arche.Lessons.Next.N5Mutual.EulerForm
import Arche.Lessons.Reciprocity.Squares
import Arche.Lessons.Reciprocity.MinusOne

/-!
# Quadratic reciprocity from the sum or the difference of the two primes

If `p - q = 4a` or `p + q = 4a`, both symbols are, up to a sign, symbols of `a`, and Euler's form
(`nt.mutual.euler-form`) compares them. Mathlib's reciprocity law is not used.
-/

namespace Arche.Lessons.Next.N5Mutual.ByDifference
open Reciprocity

variable {p q a : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]

/-- The symbol respects products, `nt.reciprocity.half`. -/
lemma mul (ho : Odd p) (x y : ℤ) : legendreSym p (x * y) = legendreSym p x * legendreSym p y :=
  (Squares.half ho).2.2.2 x y

/-- The symbol depends only on the class. -/
lemma class_eq {x y : ℤ} (h : (p : ℤ) ∣ x - y) : legendreSym p x = legendreSym p y := by
  have e : (x : ZMod p) = y := by
    rw [← sub_eq_zero, ← Int.cast_sub]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
  rw [legendreSym, legendreSym, e]

lemma sq_symbol {x : ℤ} (h : ¬(p : ℤ) ∣ x) : legendreSym p x * legendreSym p x = 1 := by
  have h : (x : ZMod p) ≠ 0 := by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  rcases legendreSym.eq_one_or_neg_one p h with e | e <;> simp [e]

/-- The square `4` can be left out. -/
lemma four (ho : Odd p) (x : ℤ) : legendreSym p (4 * x) = legendreSym p x := by
  have n2 : ¬(p : ℤ) ∣ 2 := by
    intro h
    have h : p ∣ 2 := by exact_mod_cast h
    have := (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp h
    subst this
    exact absurd ho (by decide)
  rw [mul ho, show (4 : ℤ) = 2 * 2 by norm_num, mul ho, sq_symbol n2, one_mul]

/-- Step 1. Neither prime divides `a`. -/
theorem step1 (d : p ≠ q) (h : p = q + 4 * a ∨ p + q = 4 * a) : ¬p ∣ a ∧ ¬q ∣ a := by
  have npq : ¬p ∣ q := fun h => d ((Nat.prime_dvd_prime_iff_eq hp.out hq.out).mp h)
  have nqp : ¬q ∣ p := fun h => d ((Nat.prime_dvd_prime_iff_eq hq.out hp.out).mp h).symm
  constructor
  · intro e
    have e := e.mul_left 4
    rcases h with h | h
    · exact npq ((Nat.dvd_add_left e).mp (h ▸ dvd_rfl))
    · exact npq ((Nat.dvd_add_right dvd_rfl).mp (h ▸ e))
  · intro e
    have e := e.mul_left 4
    rcases h with h | h
    · exact nqp (h ▸ (dvd_rfl.add e))
    · exact nqp ((Nat.dvd_add_left dvd_rfl).mp (h ▸ e))

/-- Step 2. If `p - q = 4a`, the product of the symbols is `(-1/p)`. -/
theorem step2 (hop : Odd p) (hoq : Odd q) (d : p ≠ q) (ha : 1 ≤ a) (h : p = q + 4 * a) :
    legendreSym q p = legendreSym q a ∧
    legendreSym p q = legendreSym p (-1) * legendreSym p a ∧
    legendreSym q p * legendreSym p q = legendreSym p (-1) := by
  obtain ⟨npa, nqa⟩ := step1 d (Or.inl h)
  have hz : (p : ℤ) = q + 4 * a := by exact_mod_cast h
  have one : legendreSym q p = legendreSym q a := by
    rw [← four hoq a]
    exact class_eq ⟨1, by linarith⟩
  have two : legendreSym p q = legendreSym p (-1) * legendreSym p a := by
    rw [← four hop a, ← mul hop]
    exact class_eq ⟨1, by linarith⟩
  have same : legendreSym p a = legendreSym q a :=
    EulerForm.eulerForm ha hop hoq npa nqa
      (Or.inl (Int.modEq_iff_dvd.mpr ⟨1, by linarith⟩))
  refine ⟨one, two, ?_⟩
  rw [one, two, ← same, mul_left_comm, sq_symbol (by exact_mod_cast npa), mul_one]

/-- Step 3. If `p + q = 4a`, the product of the symbols is `1`. -/
theorem step3 (hop : Odd p) (hoq : Odd q) (d : p ≠ q) (ha : 1 ≤ a) (h : p + q = 4 * a) :
    legendreSym q p = legendreSym q a ∧ legendreSym p q = legendreSym p a ∧
    legendreSym q p * legendreSym p q = 1 := by
  obtain ⟨npa, nqa⟩ := step1 d (Or.inr h)
  have hz : (p : ℤ) + q = 4 * a := by exact_mod_cast h
  have one : legendreSym q p = legendreSym q a := by
    rw [← four hoq a]
    exact class_eq ⟨-1, by linarith⟩
  have two : legendreSym p q = legendreSym p a := by
    rw [← four hop a]
    exact class_eq ⟨-1, by linarith⟩
  have same : legendreSym p a = legendreSym q a :=
    EulerForm.eulerForm ha hop hoq npa nqa
      (Or.inr (Int.modEq_iff_dvd.mpr ⟨-1, by linarith⟩))
  refine ⟨one, two, ?_⟩
  rw [one, two, ← same, sq_symbol (by exact_mod_cast npa)]

/-- The exponent is odd exactly if both primes are `3` modulo `4`. -/
theorem exponent {p q : ℕ} (hop : Odd p) (hoq : Odd q) :
    Odd ((p - 1) / 2 * ((q - 1) / 2)) ↔ p % 4 = 3 ∧ q % 4 = 3 := by
  rw [Nat.odd_iff] at hop hoq
  rw [Nat.odd_mul, Nat.odd_iff, Nat.odd_iff]
  omega

/-- Step 4 for `p > q`. -/
theorem step4 (hop : Odd p) (hoq : Odd q) (lt : q < p) :
    legendreSym q p * legendreSym p q = (-1) ^ ((p - 1) / 2 * ((q - 1) / 2)) := by
  have op := Nat.odd_iff.mp hop
  have oq := Nat.odd_iff.mp hoq
  have ex := exponent hop hoq
  by_cases c : p % 4 = q % 4
  · obtain ⟨a, h⟩ : ∃ a, p = q + 4 * a := ⟨(p - q) / 4, by omega⟩
    rw [(step2 hop hoq lt.ne' (by omega) h).2.2]
    have m := (MinusOne.byEuler hop).1
    rw [m]
    by_cases t : p % 4 = 3
    · rw [(ex.mpr ⟨t, by omega⟩).neg_one_pow]
      exact Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))
    · rw [(Nat.not_odd_iff_even.mp (mt ex.mp (by omega))).neg_one_pow]
      exact Even.neg_one_pow (Nat.even_iff.mpr (by omega))
  · obtain ⟨a, h⟩ : ∃ a, p + q = 4 * a := ⟨(p + q) / 4, by omega⟩
    rw [(step3 hop hoq lt.ne' (by omega) h).2.2,
      (Nat.not_odd_iff_even.mp (mt ex.mp (by omega))).neg_one_pow]

/-- The law for two different odd primes. -/
theorem law (hop : Odd p) (hoq : Odd q) (d : p ≠ q) :
    legendreSym q p * legendreSym p q = (-1) ^ ((p - 1) / 2 * ((q - 1) / 2)) := by
  rcases lt_or_gt_of_ne d with h | h
  · rw [mul_comm, mul_comm ((p - 1) / 2)]
    exact step4 hoq hop h
  · exact step4 hop hoq h

/-- Parts (a) and (b) of the law. -/
theorem parts (hop : Odd p) (hoq : Odd q) (d : p ≠ q) :
    ((p % 4 = 1 ∨ q % 4 = 1) → (IsSquare (p : ZMod q) ↔ IsSquare (q : ZMod p))) ∧
    ((p % 4 = 3 ∧ q % 4 = 3) → ((IsSquare (p : ZMod q) ∧ ¬IsSquare (q : ZMod p)) ∨
      (IsSquare (q : ZMod p) ∧ ¬IsSquare (p : ZMod q)))) := by
  have np : ((p : ℤ) : ZMod q) ≠ 0 := by
    rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => d ((Nat.prime_dvd_prime_iff_eq hq.out hp.out).mp h).symm
  have nq : ((q : ℤ) : ZMod p) ≠ 0 := by
    rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => d ((Nat.prime_dvd_prime_iff_eq hp.out hq.out).mp h)
  have l := law hop hoq d
  have ex := exponent hop hoq
  have ep := legendreSym.eq_one_iff q np
  have eq := legendreSym.eq_one_iff p nq
  rw [Int.cast_natCast] at ep eq
  rw [← ep, ← eq]
  have cp := legendreSym.eq_one_or_neg_one q np
  have cq := legendreSym.eq_one_or_neg_one p nq
  constructor
  · intro h
    rw [(Nat.not_odd_iff_even.mp (mt ex.mp (by omega))).neg_one_pow] at l
    rcases cp with x | x <;> rcases cq with y | y <;> rw [x, y] at l ⊢ <;>
      first | (norm_num; done) | norm_num at l
  · intro h
    rw [(ex.mpr h).neg_one_pow] at l
    rcases cp with x | x <;> rcases cq with y | y <;> rw [x, y] at l ⊢ <;>
      first | (norm_num; done) | norm_num at l

local instance : Fact (Nat.Prime 107) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 103) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 13) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-- The remarks: `107 - 103 = 4`, with `a = 1`, and `13 + 7 = 20`, with `a = 5`. -/
theorem remarks :
    (legendreSym 103 107 = 1 ∧ legendreSym 107 103 = legendreSym 107 (-1) ∧
      legendreSym 107 (-1) = -1) ∧
    (legendreSym 7 13 = legendreSym 7 5 ∧ legendreSym 13 7 = legendreSym 13 5) := by
  have o107 : Odd 107 := by decide
  have o103 : Odd 103 := by decide
  have s := step2 (p := 107) (q := 103) (a := 1) o107 o103 (by norm_num) le_rfl (by norm_num)
  have t := step3 (p := 13) (q := 7) (a := 5) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num)
  have m := (MinusOne.byEuler (p := 107) o107).1
  refine ⟨⟨?_, ?_, ?_⟩, by exact_mod_cast t.1, by exact_mod_cast t.2.1⟩
  · simpa using s.1
  · simpa using s.2.1
  · rw [m]; norm_num

/-- `nt.reciprocity.reciprocity.proof-by-difference`: the law, the meaning of the exponent, parts
(a) and (b), the examples of the statement and the remarks of the proof. -/
theorem certificate :
    (∀ (p q : ℕ) [Fact p.Prime] [Fact q.Prime], Odd p → Odd q → p ≠ q →
      legendreSym q p * legendreSym p q = (-1) ^ ((p - 1) / 2 * ((q - 1) / 2)) ∧
      (Odd ((p - 1) / 2 * ((q - 1) / 2)) ↔ p % 4 = 3 ∧ q % 4 = 3) ∧
      ((p % 4 = 1 ∨ q % 4 = 1) → (IsSquare (p : ZMod q) ↔ IsSquare (q : ZMod p))) ∧
      ((p % 4 = 3 ∧ q % 4 = 3) → ((IsSquare (p : ZMod q) ∧ ¬IsSquare (q : ZMod p)) ∨
      (IsSquare (q : ZMod p) ∧ ¬IsSquare (p : ZMod q))))) ∧
    ((5 : ZMod 11) = 4 ^ 2 ∧ (11 : ZMod 5) = 1 ^ 2 ∧ (7 : ZMod 3) = 1 ^ 2 ∧
      ¬IsSquare (3 : ZMod 7)) ∧
    (legendreSym 103 107 = 1 ∧ legendreSym 107 103 = legendreSym 107 (-1) ∧
      legendreSym 107 (-1) = -1) ∧
    (legendreSym 7 13 = legendreSym 7 5 ∧ legendreSym 13 7 = legendreSym 13 5) :=
  ⟨fun _ _ _ _ hp hq d => ⟨law hp hq d, exponent hp hq, parts hp hq d⟩,
    by decide, remarks.1, remarks.2⟩

end Arche.Lessons.Next.N5Mutual.ByDifference

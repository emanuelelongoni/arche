import Arche.Lessons.First.W8Digits.Matrix

/-!
Leap years, for the atom `x.nt.digits.calendar.solution`.
-/

namespace Arche.Lessons.First.W8Digits.Calendar

open Arche.Lessons.First.W8Digits.Finite
open Arche.Lessons.First.W8Division.Euclid (Run FirstZero)
open Arche.Lessons.ContinuedFractions.EverySequence (P Q)

noncomputable section

/-- The remainders of Euclid's algorithm for `1211` and `5000`. -/
def rem : ℕ → ℤ
  | 0 => 1211 | 1 => 5000 | 2 => 1211 | 3 => 156 | 4 => 119 | 5 => 37 | 6 => 8 | 7 => 5 | 8 => 3
  | 9 => 2 | 10 => 1 | _ => 0

/-- The quotients; the first one has the index `1`. -/
def quo : ℕ → ℤ
  | 1 => 0 | 2 => 4 | 3 => 7 | 4 => 1 | 5 => 3 | 6 => 4 | 7 => 1 | 8 => 1 | 9 => 1 | 10 => 2 | _ => 1

/-- The digits, counted from `0`; those after the tenth are not used. -/
def dig (k : ℕ) : ℤ := quo (k + 1)

lemma dig_pos (k : ℕ) : 1 ≤ dig (k + 1) := by
  unfold dig quo; split <;> omega

/-- Step 1: the ten divisions are Euclid's algorithm. -/
theorem run : Run 1211 5000 quo rem where
  zero := rfl
  one := rfl
  step i h := by
    have : i < 10 := by
      by_contra hc
      exact h 10 (by omega) rfl
    interval_cases i <;> simp [quo, rem]

theorem first_zero : FirstZero rem 10 :=
  ⟨rfl, fun j hj => by interval_cases j <;> simp [rem]⟩

/-- Step 1: the convergents with small denominators, and the next denominator. -/
theorem convergents : (P dig 1, Q dig 1) = (0, 1) ∧ (P dig 2, Q dig 2) = (1, 4) ∧
    (P dig 3, Q dig 3) = (7, 29) ∧ (P dig 4, Q dig 4) = (8, 33) ∧
    (P dig 5, Q dig 5) = (31, 128) ∧ Q dig 6 = 545 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [P, Q, dig, quo]

/-- Step 1: from there on the denominators are larger than `200`. -/
theorem large_denominators (k : ℕ) : 545 ≤ Q dig (k + 6) := by
  induction k with
  | zero => exact convergents.2.2.2.2.2.ge
  | succ k ih =>
    have h := Arche.Lessons.ContinuedFractions.EverySequence.Q_rec dig_pos (k + 5)
    have h0 := (Arche.Lessons.ContinuedFractions.EverySequence.Q_pos dig_pos (k + 4)).2
    change Q dig (k + 6) + Q dig (k + 5) ≤ Q dig (k + 7) at h
    change 1 ≤ Q dig (k + 5) at h0
    change 545 ≤ Q dig (k + 7)
    omega

/-- Step 2: a fraction strictly between the two neighbours has a denominator of at least `128`. -/
theorem no_room {p q : ℤ} (hq : 1 ≤ q) (h1 : (23 / 95 : ℝ) < p / q) (h2 : (p / q : ℝ) < 8 / 33) :
    128 ≤ q := by
  have q0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  rw [div_lt_div_iff₀ (by norm_num) q0] at h1
  rw [div_lt_div_iff₀ q0 (by norm_num)] at h2
  have a1 : 23 * q < p * 95 := by exact_mod_cast h1
  have a2 : p * 33 < 8 * q := by exact_mod_cast h2
  have e : q = 33 * (95 * p - 23 * q) + 95 * (8 * q - 33 * p) := by ring
  omega

/-- Step 3: the two distances. -/
theorem distances : (0.2422 - 23 / 95 : ℝ) = 45 / 475000 ∧ (45 / 475000 : ℝ) < 0.0001 ∧
    (8 / 33 - 0.2422 : ℝ) = 37 / 165000 ∧ (0.0002 : ℝ) < 37 / 165000 := by norm_num

/-- Step 3: `23/95` is the closest fraction. -/
theorem closest {p q : ℤ} (h1 : 1 ≤ q) (h2 : q ≤ 100) (hne : (p, q) ≠ (23, 95)) :
    |(0.2422 : ℝ) - 23 / 95| < |(0.2422 : ℝ) - p / q| := by
  have q0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  obtain ⟨d1, d2, d3, d4⟩ := distances
  rw [d1, abs_of_pos (by norm_num)]
  rcases lt_trichotomy (p / q : ℝ) (23 / 95) with h | h | h
  · rw [abs_of_pos (by linarith)]; linarith
  · exfalso
    rw [div_eq_div_iff q0.ne' (by norm_num)] at h
    have e : p * 95 = 23 * q := by exact_mod_cast h
    exact hne (Prod.ext (by simp only; omega) (by simp only; omega))
  · have : (8 / 33 : ℝ) ≤ p / q := by
      by_contra hc
      have := no_room h1 h (not_le.mp hc)
      omega
    rw [abs_sub_comm, abs_of_pos (by linarith)]
    linarith

/-- x.nt.digits.calendar.solution. (a) The digits, by Euclid's algorithm, and all convergents with a
denominator of at most `200` (`p_k = P dig (k+1)`, `q_k = Q dig (k+1)`, for the ten digits `k ≤ 9`).
(b) `23/95` is closer than every other fraction. (c) The rule `8/33`, and `23/95` again. -/
theorem calendar :
    ((0.2422 : ℝ) = 1211 / 5000 ∧ (0.2422 : ℝ) = value 0 [4, 7, 1, 3, 4, 1, 1, 1, 2] ∧
      (0.2422 : ℝ) = P dig 10 / Q dig 10 ∧
      (List.range 10).map dig = [0, 4, 7, 1, 3, 4, 1, 1, 1, 2] ∧
      (List.range 5).map (fun k => (P dig (k + 1), Q dig (k + 1))) =
        [(0, 1), (1, 4), (7, 29), (8, 33), (31, 128)] ∧
      ∀ k, Q dig (k + 1) ≤ 200 ↔ k ≤ 4) ∧
    (∀ p q : ℤ, 1 ≤ q → q ≤ 100 → (p, q) ≠ (23, 95) →
      |(0.2422 : ℝ) - 23 / 95| < |(0.2422 : ℝ) - p / q|) ∧
    ((97 / 400 - 0.2422 : ℝ) = 0.0003 ∧ (8 / 33 - 0.2422 : ℝ) = 37 / 165000 ∧
      (37 / 165000 : ℝ) < 0.00023 ∧
      |(0.2422 : ℝ) - 8 / 33| < |(0.2422 : ℝ) - 97 / 400| ∧ (33 : ℕ) < 400 ∧
      |(0.2422 : ℝ) - 23 / 95| < |(0.2422 : ℝ) - 8 / 33|) := by
  have V : (0.2422 : ℝ) = value 0 [4, 7, 1, 3, 4, 1, 1, 1, 2] := by
    have := (euclid.1 1211 5000 _ _ 10 (by norm_num) run first_zero (by norm_num)).1.1
    push_cast at this
    exact (by norm_num : (0.2422 : ℝ) = 1211 / 5000).trans this
  obtain ⟨c1, c2, c3, c4, c5, -⟩ := convergents
  refine ⟨⟨by norm_num, V, V.trans ((Matrix.matrix dig_pos).2.2.1 9).1, rfl, ?_, fun k => ?_⟩,
    fun p q h1 h2 h => closest h1 h2 h, by norm_num, by norm_num, by norm_num, ?_, by norm_num,
    ?_⟩
  · simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons,
      List.map_nil, List.cons_append, zero_add, Nat.reduceAdd, c1, c2, c3, c4, c5]
  · constructor
    · intro h
      by_contra hc
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show 5 ≤ k by omega)
      have := large_denominators j
      change Q dig (j + 6) ≤ 200 at h
      omega
    · intro h
      simp only [Prod.mk.injEq] at c1 c2 c3 c4 c5
      interval_cases k <;> simp only [zero_add, Nat.reduceAdd] <;> omega
  · rw [abs_sub_comm, abs_sub_comm (0.2422 : ℝ)]; norm_num [abs_of_pos]
  · have := closest (p := 8) (q := 33) (by norm_num) (by norm_num) (by simp)
    push_cast at this
    exact this

end
end Arche.Lessons.First.W8Digits.Calendar

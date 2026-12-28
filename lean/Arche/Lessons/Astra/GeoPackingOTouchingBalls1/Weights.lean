import Arche.Lessons.Astra.GeoPackingOTouchingBalls1.Shared

set_option autoImplicit false
namespace Arche.Lessons.Astra.GeoPackingOTouchingBalls1.Weights
open Arche.Lessons.Approximation.Legendre
open Polynomial

noncomputable def total (f : ℝ → ℝ) : ℝ :=
  40 * f 1 + 11 * f (-1) + 10 * f (-19/20) + 31 * f (-9/10) +
  12 * f (-17/20) + 63 * f (-1/2) + 58 * f (-9/20) + 19 * f (-1/4) +
  54 * f (-1/5) + 29 * f (-3/20) + 194 * f (1/2)

/-- Adjacent terms after clearing the denominator 20^k k! in the recursion. -/
private def pair (r : ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, r)
  | n+1 =>
    let p := pair r n
    (p.2, (2*n+3 : ℤ) * r * p.2 - 400 * (n+1 : ℤ)^2 * p.1)

private noncomputable def scale (n : ℕ) : ℝ := 20 ^ n * (n.factorial : ℝ)

private lemma nextTerm (n : ℕ) : scale (n+1) = scale n * 20 * (n+1 : ℝ) := by
  unfold scale
  rw [pow_succ, Nat.factorial_succ]
  push_cast
  ring

private lemma scaled (r : ℤ) (n : ℕ) :
    ((pair r n).1 : ℝ) = scale n * (P n).eval ((r:ℝ)/20) ∧
    ((pair r n).2 : ℝ) = scale (n+1) * (P (n+1)).eval ((r:ℝ)/20) := by
  induction n with
  | zero =>
    simp [pair, scale, Shared.p0, Shared.p1]
    <;> ring
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    rw [pair]
    dsimp only
    push_cast
    rw [ih.1, ih.2, nextTerm (n+1), nextTerm n]
    have h := Shared.step (n+1) (by omega) ((r:ℝ)/20)
    rw [Nat.add_sub_cancel] at h
    push_cast at h
    linear_combination -400 * scale n * (n+1) * h

private def sum (n : ℕ) : ℤ :=
  40 * (pair 20 n).1 + 11 * (pair (-20) n).1 + 10 * (pair (-19) n).1 +
  31 * (pair (-18) n).1 + 12 * (pair (-17) n).1 + 63 * (pair (-10) n).1 +
  58 * (pair (-9) n).1 + 19 * (pair (-5) n).1 + 54 * (pair (-4) n).1 +
  29 * (pair (-3) n).1 + 194 * (pair 10 n).1

private lemma sum_eq (n : ℕ) : (sum n : ℝ) = scale n * total (fun t => (P n).eval t) := by
  unfold sum total
  have hs (r : ℤ) := (scaled r n).1
  simp only [Int.cast_add, Int.cast_mul, hs]
  norm_num
  ring

private def check : ℕ → Bool
  | 0 => true
  | n+1 => check n && decide (0 < sum n)

private lemma ok (n : ℕ) (h : check n = true) (k : ℕ) (hk : k < n) : 0 < sum k := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [check, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases (Nat.le_of_lt_succ hk).eq_or_lt with rfl | lt
    · exact h.2
    exact ih h.1 lt

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 10000 in
private theorem computed : check 700 = true := by decide +kernel

theorem finite (k : ℕ) (hk : k < 700) : 0 < total (fun t => (P k).eval t) := by
  have h : (0 : ℝ) < sum k := by exact_mod_cast ok 700 computed k hk
  rw [sum_eq] at h
  exact pos_of_mul_pos_right h (by unfold scale; positivity)

end Arche.Lessons.Astra.GeoPackingOTouchingBalls1.Weights

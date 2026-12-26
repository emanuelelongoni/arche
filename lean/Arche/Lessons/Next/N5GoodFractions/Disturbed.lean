import Arche.Lessons.Next.N5GoodFractions.SameEnd

/-!
A short disturbance (`nt.good-fractions.eg-disturbed`): two matrices with the determinant 1 and one
with the determinant 2. `t x k` is the complete quotient `α_k` and `a x k` the partial quotient.
-/

namespace Arche.Lessons.Next.N5GoodFractions.Disturbed

open Arche.Lessons.Approximation.ContinuedFraction
open Arche.Lessons.ContinuedFractions.EverySequence (P Q)
open Arche.Lessons.NumberFieldUnits.Periodic (tail tailDigit)
open Recognise (digits_of_matrix toSeq toSeq_pos)

noncomputable section

local notation "φ" => ((1 + √5)/2 : ℝ)

/-- One step of the rule for the partial quotients. -/
lemma digit {x : ℝ} {k : ℕ} {y : ℝ} (z : ℝ) (c : ℤ) (h : t x k = y) (h1 : c < y) (h2 : y < c + 1)
    (h3 : (y - c)*z = 1) : a x k = c ∧ t x (k+1) = z := by
  have F : ⌊y⌋ = c := Int.floor_eq_iff.mpr ⟨h1.le, h2⟩
  refine ⟨by rw [a, h, F], ?_⟩
  rw [t, h, F, div_eq_iff (by linarith)]
  linarith

lemma golden : φ^2 = φ + 1 ∧ 1 < φ ∧ φ < 2 := by
  have S := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have R := Real.sqrt_nonneg 5
  have L : 2 < √5 := by nlinarith
  have U : √5 < 3 := by nlinarith
  exact ⟨by linear_combination S/4, by linarith, by linarith⟩

/-- `φ = [1; 1, 1, …]`, and every complete quotient is `φ`. -/
lemma goldenDigits (k : ℕ) : t φ k = φ ∧ a φ k = 1 := by
  obtain ⟨S, L, U⟩ := golden
  have T : t φ k = φ := by
    induction k with
    | zero => rfl
    | succ k ih => exact (digit φ 1 ih (by simpa using L) (by push_cast; linarith)
        (by push_cast; linear_combination S)).2
  exact ⟨T, (digit φ 1 T (by simpa using L) (by push_cast; linarith)
    (by push_cast; linear_combination S)).1⟩

lemma two : √2^2 = 2 ∧ 1.4 < √2 ∧ √2 < 1.5 := by
  have S := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have R := Real.sqrt_nonneg 2
  exact ⟨S, by nlinarith, by nlinarith⟩

/-- Three given digits before a number `ω > 1`. -/
lemma three {b0 b1 b2 : ℤ} (h1 : 1 ≤ b1) (h2 : 1 ≤ b2) {ω x : ℝ} (hω : 1 < ω)
    (e : x = ((b2*(b1*b0+1)+b0 : ℤ)*ω + (b1*b0+1 : ℤ))/((b2*b1+1 : ℤ)*ω + (b1 : ℤ))) :
    a x 0 = b0 ∧ a x 1 = b1 ∧ a x 2 = b2 ∧ ∀ n, a x (3+n) = a ω n := by
  have al : First.W8Digits.Finite.Allowed [b1, b2] := by
    intro d hd; simp at hd; rcases hd with rfl | rfl <;> assumption
  obtain ⟨D, T, -⟩ := digits_of_matrix (b := toSeq b0 [b1, b2]) (n := 2) (toSeq_pos al) hω (α := x)
    (by rw [e]; simp [P, Q, toSeq])
  refine ⟨D 0 (by norm_num), D 1 (by norm_num), D 2 (by norm_num), fun n => ?_⟩
  rw [← tailDigit, T]

/-- The digits `2; 1, 4, 1, 4, …` of `2√2`. -/
lemma doubled : a (2*√2) 0 = 2 ∧ ∀ k, a (2*√2) (2*k+1) = 1 ∧ a (2*√2) (2*k+2) = 4 := by
  obtain ⟨S, L, U⟩ := two
  obtain ⟨a0, t1⟩ := digit (x := 2*√2) (k := 0) (y := 2*√2) ((√2+1)/2) 2 rfl (by push_cast; linarith)
    (by push_cast; linarith) (by push_cast; linear_combination S)
  have one {k : ℕ} (h : t (2*√2) k = (√2+1)/2) := digit (2*(√2+1)) 1 h (by push_cast; linarith)
    (by push_cast; linarith) (by push_cast; linear_combination S)
  have four {k : ℕ} (h : t (2*√2) k = 2*(√2+1)) := digit ((√2+1)/2) 4 h (by push_cast; linarith)
    (by push_cast; linarith) (by push_cast; linear_combination S)
  have T (k : ℕ) : t (2*√2) (2*k+1) = (√2+1)/2 := by
    induction k with
    | zero => exact t1
    | succ k ih => exact (four (one ih).2).2
  exact ⟨a0, fun k => ⟨(one (T k)).1, (four (one (T k)).2).1⟩⟩

/-- nt.good-fractions.eg-disturbed. The digits of `φ`, `√2`, of their images under the matrices with
the rows `3, 7 | 2, 5` and `3, 1 | 2, 1`, which have the determinant 1, and of `2√2`, the image of
`√2` under a matrix with the determinant 2. The numbers `√2` and `2√2` have different ends, so no
integer matrix with the determinant `±1` carries one to the other. -/
theorem disturbed :
    ((∀ k, a φ k = 1) ∧ (3*5 - 7*2 : ℤ) = 1 ∧
      a ((3*φ + 7)/(2*φ + 5)) 0 = 1 ∧ a ((3*φ + 7)/(2*φ + 5)) 1 = 2 ∧
      a ((3*φ + 7)/(2*φ + 5)) 2 = 3 ∧ ∀ n, a ((3*φ + 7)/(2*φ + 5)) (3+n) = 1) ∧
    ((a √2 0 = 1 ∧ ∀ k, a √2 (k+1) = 2) ∧ (3*1 - 1*2 : ℤ) = 1 ∧
      a ((3*√2 + 1)/(2*√2 + 1)) 0 = 1 ∧ a ((3*√2 + 1)/(2*√2 + 1)) 1 = 2 ∧
      a ((3*√2 + 1)/(2*√2 + 1)) 2 = 1 ∧ ∀ n, a ((3*√2 + 1)/(2*√2 + 1)) (3+n) = 2) ∧
    ((2*1 - 0*0 : ℤ) = 2 ∧ 2*√2 = (2*√2 + 0)/(0*√2 + 1) ∧
      a (2*√2) 0 = 2 ∧ (∀ k, a (2*√2) (2*k+1) = 1 ∧ a (2*√2) (2*k+2) = 4) ∧
      (¬∃ r s, t √2 r = t (2*√2) s) ∧
      ¬∃ a b c d : ℤ, (a*d - b*c = 1 ∨ a*d - b*c = -1) ∧ 2*√2 = (a*√2 + b)/(c*√2 + d)) := by
  obtain ⟨G, L, -⟩ := golden
  obtain ⟨S, L2, U2⟩ := two
  have A := three (b0 := 1) (b1 := 2) (b2 := 3) (by norm_num) (by norm_num) L
    (x := (3*φ + 7)/(2*φ + 5)) (by
      push_cast
      rw [div_eq_div_iff (by linarith) (by linarith)]
      linear_combination G)
  have B := three (b0 := 1) (b1 := 2) (b2 := 1) (by norm_num) (by norm_num)
    (show (1:ℝ) < √2 + 1 by linarith) (x := (3*√2 + 1)/(2*√2 + 1)) (by
      push_cast
      rw [div_eq_div_iff (by linarith) (by linarith)]
      linear_combination S)
  have E (n : ℕ) : a (√2 + 1) n = 2 := by
    have T : t √2 1 = √2 + 1 := (digits.2 0).1
    rw [← T, tailDigit, add_comm]; exact (digits.2 n).2
  have ends : ¬∃ r s, t √2 r = t (2*√2) s := by
    rintro ⟨r, s, e⟩
    have H : a √2 (r+1) = a (2*√2) (s+1) := by rw [← tailDigit, ← tailDigit, e]
    rw [(digits.2 r).2] at H
    rcases Nat.even_or_odd' s with ⟨k, rfl | rfl⟩
    · rw [(doubled.2 k).1] at H; norm_num at H
    · rw [(doubled.2 k).2] at H; norm_num at H
  have I : Irrational (2*√2) := by
    have := irrational_sqrt_two.natCast_mul (m := 2) (by norm_num)
    exact_mod_cast this
  exact ⟨⟨fun k => (goldenDigits k).2, by norm_num, A.1, A.2.1, A.2.2.1, fun n =>
      (A.2.2.2 n).trans (goldenDigits n).2⟩,
    ⟨⟨digits.1, fun k => (digits.2 k).2⟩, by norm_num, B.1, B.2.1, B.2.2.1, fun n =>
      (B.2.2.2 n).trans (E n)⟩,
    by norm_num, by ring, doubled.1, doubled.2, ends,
    fun H => ends ((SameEnd.same_end irrational_sqrt_two I).1.mpr H)⟩

end
end Arche.Lessons.Next.N5GoodFractions.Disturbed

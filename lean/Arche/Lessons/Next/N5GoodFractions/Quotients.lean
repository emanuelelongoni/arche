import Arche.Lessons.ContinuedFractions.EverySequence

/-! Two lemmas that several proofs of this folder need: a chain of complete quotients gives the
partial quotients, and one gap does no harm to a sum of two intervals. -/

namespace Arche.Lessons.Next.N5GoodFractions.Quotients

open Arche.Lessons.Approximation.ContinuedFraction

/-- Euclid's algorithm on integers: a rational number cannot begin an endless chain
`X n = s n + 1 / X (n+1)` with `X (n+1) > 1`, because the denominators decrease. -/
lemma endless {X : ℕ → ℝ} {s : ℕ → ℤ} (h : ∀ n, X n = s n + 1 / X (n+1))
    (h1 : ∀ n, 1 < X (n+1)) (N : ℕ) : ∀ (n : ℕ) (u v : ℤ), 0 < v → v ≤ N → X n * v ≠ u := by
  induction N with
  | zero => intro n u v hv hN; omega
  | succ N ih =>
    intro n u v hv hN e
    have V : (0:ℝ) < v := by exact_mod_cast hv
    have X1 := h1 n
    have X0 : 0 < X (n+1) := by linarith
    have E : X (n+1) * ((u - s n * v : ℤ) : ℝ) = v := by
      push_cast
      rw [← e, h n]
      field_simp
      ring
    have R : (0:ℝ) < ((u - s n * v : ℤ) : ℝ) := by
      by_contra c
      nlinarith
    have L : ((u - s n * v : ℤ) : ℝ) < v := by
      nlinarith
    have R' : 0 < u - s n * v := by exact_mod_cast R
    have L' : u - s n * v < v := by exact_mod_cast L
    exact ih (n+1) v (u - s n * v) R' (by push_cast at hN; omega) (by rw [E])

/-- If `X n = s n + 1 / X (n+1)` and `X (n+1) > 1` for all `n`, then `X 0` is irrational, the
`X n` are its complete quotients and the `s n` its partial quotients. -/
theorem chain {X : ℕ → ℝ} {s : ℕ → ℤ} (h : ∀ n, X n = s n + 1 / X (n+1))
    (h1 : ∀ n, 1 < X (n+1)) :
    Irrational (X 0) ∧ ∀ n, t (X 0) n = X n ∧ a (X 0) n = s n := by
  have fl (n : ℕ) : ⌊X n⌋ = s n := by
    have p := h1 n
    have i0 : 0 < 1 / X (n+1) := by positivity
    have i1 : 1 / X (n+1) < 1 := (div_lt_one (by linarith)).mpr p
    rw [Int.floor_eq_iff]
    constructor <;> linarith [h n]
  have T (n : ℕ) : t (X 0) n = X n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [t, ih, fl n]
      nth_rw 1 [h n]
      rw [add_sub_cancel_left, one_div_one_div]
  refine ⟨?_, fun n => ⟨T n, by rw [a, T, fl]⟩⟩
  rintro ⟨r, hr⟩
  refine endless h h1 r.den 0 r.num r.den (by exact_mod_cast r.den_pos) le_rfl ?_
  rw [← hr]
  exact_mod_cast Rat.mul_den_eq_num r

/-- One gap does no harm. The interval from `m` to `m'` is taken out of the interval from `a` to
`a'`, and it is not longer than the interval `[b, b']`. Then every sum `z` is still a sum. -/
theorem gap_sum {a m m' a' b b' z : ℝ} (h2 : m' - m ≤ b' - b)
    (lo : a + b ≤ z) (hi : z ≤ a' + b') :
    (a + b ≤ z ∧ z ≤ m + b') ∨ (m' + b ≤ z ∧ z ≤ a' + b') := by
  rcases le_total z (m + b') with h | h
  · exact Or.inl ⟨lo, h⟩
  · exact Or.inr ⟨by linarith, hi⟩

end Arche.Lessons.Next.N5GoodFractions.Quotients

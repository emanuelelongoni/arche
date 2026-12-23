import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic

/-! The numbers `2 cos (2πk/n)`, for the polygons with 5 and with 17 sides. -/

noncomputable section
namespace Arche.Lessons.Constructions.CosineSums

/-- `2 cos (2πk/n)`. -/
def c (n : ℕ) (k : ℤ) : ℝ := 2 * Real.cos (2 * Real.pi * k / n)

lemma c_neg (n : ℕ) (k : ℤ) : c n (-k) = c n k := by
  unfold c
  rw [← Real.cos_neg]; congr 2; push_cast; ring

/-- The number depends only on `k` up to sign and up to multiples of `n`. -/
lemma c_eq (n : ℕ) [NeZero n] (j k m : ℤ) (h : j = k + m * n ∨ j = -k + m * n) :
    c n j = c n k := by
  have shift (i : ℤ) : c n (i + m * n) = c n i := by
    unfold c
    have : (n : ℝ) ≠ 0 := NeZero.ne _
    rw [← Real.cos_add_int_mul_two_pi (2 * Real.pi * i / n) m]
    congr 2; push_cast; field_simp
  obtain rfl | rfl := h
  · exact shift k
  · rw [shift, c_neg]

lemma c_mul (n : ℕ) (j k : ℤ) : c n j * c n k = c n (j + k) + c n (j - k) := by
  unfold c
  have h := Real.cos_add (2 * Real.pi * j / n) (2 * Real.pi * k / n)
  have h' := Real.cos_sub (2 * Real.pi * j / n) (2 * Real.pi * k / n)
  rw [show 2 * Real.pi * ((j + k : ℤ) : ℝ) / n = 2 * Real.pi * j / n + 2 * Real.pi * k / n by
    push_cast; ring, show 2 * Real.pi * ((j - k : ℤ) : ℝ) / n =
    2 * Real.pi * j / n - 2 * Real.pi * k / n by push_cast; ring, h, h']
  ring

/-- The real parts of the `n` roots of unity have the sum 0. -/
lemma c_sum (n : ℕ) (hn : 1 < n) : ∑ k ∈ Finset.range n, c n k = 0 := by
  have h := (Complex.isPrimitiveRoot_exp n (by omega)).geom_sum_eq_zero hn
  have re := congrArg Complex.re h
  rw [Complex.re_sum, Complex.zero_re] at re
  have term (k : ℕ) : c n k = 2 * (Complex.exp (2 * Real.pi * Complex.I / n) ^ k).re := by
    rw [← Complex.exp_natCast_mul, show (k : ℂ) * (2 * Real.pi * Complex.I / n) =
      ((2 * Real.pi * k / n : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re]
    simp [c]
  simp only [term, ← Finset.mul_sum, re, mul_zero]

end Arche.Lessons.Constructions.CosineSums

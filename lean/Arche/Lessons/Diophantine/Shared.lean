import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic

/-! Auxiliary steps of the two descents. -/

namespace Arche.Lessons.Diophantine.Shared

lemma two_coprime {n : ℤ} (h : Odd n) : IsCoprime 2 n := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨-k, 1, by ring⟩

lemma three_coprime {n : ℤ} (h : ¬ (3 : ℤ) ∣ n) : IsCoprime 3 n :=
  Int.prime_three.coprime_iff_not_dvd.mpr h

/-- Coprime factors of a cube are cubes. -/
lemma cubes2 {A B s : ℤ} (h : IsCoprime A B) (e : A * B = s ^ 3) :
    (∃ x, A = x ^ 3) ∧ ∃ y, B = y ^ 3 :=
  Int.eq_pow_of_mul_eq_pow_odd h (by decide) e

lemma cubes3 {A B C s : ℤ} (h1 : IsCoprime A B) (h2 : IsCoprime A C) (h3 : IsCoprime B C)
    (e : A * B * C = s ^ 3) : (∃ x, A = x ^ 3) ∧ (∃ y, B = y ^ 3) ∧ ∃ z, C = z ^ 3 := by
  obtain ⟨⟨t, ht⟩, c⟩ := cubes2 (h2.mul_left h3) e
  obtain ⟨a, b⟩ := cubes2 h1 ht
  exact ⟨a, b, c⟩

/-- `p` and `p² + 3q²` are coprime. -/
lemma coprime_form {p q : ℤ} (hc : IsCoprime p q) (h3 : ¬ (3 : ℤ) ∣ p) :
    IsCoprime p (p ^ 2 + 3 * q ^ 2) := by
  have : IsCoprime p (3 * q ^ 2) := (three_coprime h3).symm.mul_right hc.pow_right
  have := this.add_mul_left_right p
  convert this using 1; ring

lemma odd_form {p q : ℤ} (h : Odd (p + q)) : Odd (p ^ 2 + 3 * q ^ 2) := by
  have : p ^ 2 + 3 * q ^ 2 = (p + q) ^ 2 + 2 * (q ^ 2 - p * q) := by ring
  rw [this]; exact h.pow.add_even (even_two_mul _)

/-- `a`, `a - 3b`, `a + 3b` are coprime in pairs. -/
lemma pairs_a {a b : ℤ} (hc : IsCoprime a b) (ho : Odd (a + b)) (h3 : ¬ (3 : ℤ) ∣ a) :
    IsCoprime a (a - 3 * b) ∧ IsCoprime a (a + 3 * b) ∧ IsCoprime (a - 3 * b) (a + 3 * b) ∧
      Odd (a - 3 * b) ∧ Odd (a + 3 * b) := by
  have c3 := (three_coprime h3).symm.mul_right hc
  have p1 : IsCoprime a (a + 3 * b) := by
    convert c3.add_mul_left_right 1 using 1; ring
  have p2 : IsCoprime a (a - 3 * b) := by
    convert c3.neg_right.add_mul_left_right 1 using 1; ring
  have o1 : Odd (a - 3 * b) := by
    have : a - 3 * b = (a + b) + 2 * (-2 * b) := by ring
    rw [this]; exact ho.add_even (even_two_mul _)
  have o2 : Odd (a + 3 * b) := by
    have : a + 3 * b = (a + b) + 2 * b := by ring
    rw [this]; exact ho.add_even (even_two_mul _)
  refine ⟨p2, p1, ?_, o1, o2⟩
  have q3 : IsCoprime (a - 3 * b) (2 * (3 * b)) := by
    refine (two_coprime o1).symm.mul_right ?_
    have := (c3.symm.add_mul_left_right (-1)).symm
    convert this using 1; ring
  convert q3.add_mul_left_right 1 using 1; ring

/-- `b`, `a - b`, `a + b` are coprime in pairs. -/
lemma pairs_b {a b : ℤ} (hc : IsCoprime a b) (ho : Odd (a + b)) :
    IsCoprime b (a - b) ∧ IsCoprime b (a + b) ∧ IsCoprime (a - b) (a + b) ∧
      Odd (a - b) := by
  have p1 : IsCoprime b (a + b) := by
    convert hc.symm.add_mul_left_right 1 using 1; ring
  have p2 : IsCoprime b (a - b) := by
    convert hc.symm.add_mul_left_right (-1) using 1; ring
  have o1 : Odd (a - b) := by
    have : a - b = (a + b) + 2 * (-b) := by ring
    rw [this]; exact ho.add_even (even_two_mul _)
  refine ⟨p2, p1, ?_, o1⟩
  have q3 : IsCoprime (a - b) (2 * b) := (two_coprime o1).symm.mul_right p2.symm
  convert q3.add_mul_left_right 1 using 1; ring

lemma one_lt_form {p q : ℤ} (h : q ≠ 0) : 1 < p ^ 2 + 3 * q ^ 2 := by
  have := sq_pos_of_ne_zero h
  nlinarith [sq_nonneg p]

lemma smaller {u z m : ℤ} (hu : u ≠ 0) (hm : 1 < m) (h : z ^ 3 = u ^ 3 * m) : |u| < |z| := by
  have h' : |z| ^ 3 = |u| ^ 3 * m := by
    rw [← abs_pow, h, abs_mul, abs_pow, abs_of_pos (by omega : 0 < m)]
  have : 0 < |u| ^ 3 := by positivity
  refine lt_of_pow_lt_pow_left₀ 3 (abs_nonneg z) ?_
  rw [h']; nlinarith

lemma parity {p q : ℤ} (h : Odd (p + q)) :
    (Even p ∧ ¬ Even q) ∨ (¬ Even p ∧ Even q) := by
  rw [← Int.not_even_iff_odd, Int.even_add] at h; tauto

lemma odd_of_parity {p q : ℤ} (h : (Even p ∧ ¬ Even q) ∨ (¬ Even p ∧ Even q)) :
    Odd (p + q) := by
  rw [← Int.not_even_iff_odd, Int.even_add]; tauto

/-- Half sum and half difference of two coprime odd numbers. -/
lemma halves {x y : ℤ} (hc : IsCoprime x y) (hx : Odd x) (hy : Odd y) :
    ∃ p q, x = p + q ∧ y = p - q ∧ IsCoprime p q ∧ Odd (p + q) := by
  obtain ⟨k, rfl⟩ := hx
  obtain ⟨l, rfl⟩ := hy
  obtain ⟨s, t, e⟩ := hc
  exact ⟨k + l + 1, k - l, by ring, by ring, ⟨s + t, s - t, by linear_combination e⟩,
    ⟨k, by ring⟩⟩

end Arche.Lessons.Diophantine.Shared

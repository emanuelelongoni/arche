import Arche.Lessons.Next.N5GoodFractions.Backwards

/-!
Solutions modulo every number do not give a solution with minus one
(`nt.good-fractions.false-minus-one`). The example is `d = 34`.
-/

namespace Arche.Lessons.Next.N5GoodFractions.FalseMinusOne

open Arche.Lessons.NumberFieldUnits.PellFraction (Period)

/-- The Chinese remainder theorem for two coprime moduli. -/
lemma chinese {A B : ℤ} (h : IsCoprime A B) (u v : ℤ) : ∃ x, A ∣ x - u ∧ B ∣ x - v := by
  obtain ⟨s, r, e⟩ := h
  exact ⟨v*(s*A) + u*(r*B), ⟨(v-u)*s, by linear_combination u*e⟩,
    ⟨(u-v)*r, by linear_combination v*e⟩⟩

/-- Congruent pairs give congruent values. -/
lemma carry {A x y u v : ℤ} (hx : A ∣ x - u) (hy : A ∣ y - v) (h : A ∣ u^2 - 34*v^2 + 1) :
    A ∣ x^2 - 34*y^2 + 1 := by
  have : x^2 - 34*y^2 + 1 = (x-u)*(x+u) - (y-v)*(34*(y+v)) + (u^2 - 34*v^2 + 1) := by ring
  rw [this]
  exact dvd_add (dvd_sub (hx.mul_right _) (hy.mul_right _)) h

/-- There is a solution modulo every number. -/
theorem modulo (m : ℕ) (hm : 1 ≤ m) : ∃ x y : ℤ, x^2 - 34*y^2 ≡ -1 [ZMOD m] := by
  obtain ⟨n, m', hm', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := m) (by omega) 3 (by norm_num)
  have c3 : IsCoprime (3:ℤ) m' :=
    Nat.isCoprime_iff_coprime.mpr ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr hm')
  have c5 : IsCoprime (5:ℤ) (3^n) := IsCoprime.pow_right (by norm_num)
  -- the inverse `u` of 3 modulo `m'` and the inverse `v` of 5 modulo `3^n`
  obtain ⟨u, r, hu⟩ := c3
  obtain ⟨v, s, hv⟩ := c5
  have c : IsCoprime ((m':ℕ):ℤ) (3^n) := (IsCoprime.pow_left ⟨u, r, hu⟩).symm
  obtain ⟨x, x1, x2⟩ := chinese c (5*u) (3*v)
  obtain ⟨y, y1, y2⟩ := chinese c u v
  have A := carry x1 y1 ⟨r*(1 + 3*u), by linear_combination (-(1+3*u))*hu⟩
  have B := carry x2 y2 ⟨s*(1 + 5*v), by linear_combination (-(1+5*v))*hv⟩
  refine ⟨x, y, (Int.modEq_iff_dvd.mpr ?_).symm⟩
  rw [sub_neg_eq_add]
  push_cast
  exact c.symm.mul_dvd B A

/-- There is no solution in integers, because the least period of `√34` is 4. -/
theorem none : ¬∃ x y : ℤ, x^2 - 34*y^2 = -1 := by
  have C := NumberFieldUnits.PellFraction.certificate (d := 34) (by norm_num)
    (Backwards.notSquare 5 (by norm_num) (by norm_num))
  have := (C.2 4 Backwards.root34.1).2.2
  intro h
  exact absurd (this.mp h) (by decide)

/-- nt.good-fractions.false-minus-one.witness. For `d = 34` there are two solutions in fractions,
a solution modulo every `m ≥ 1`, the least period 4 of the digits of `√34`, and no solution in
integers. So the claim is false. -/
theorem false_minus_one :
    ((5/3 : ℚ)^2 - 34*(1/3)^2 = -1 ∧ (3/5 : ℚ)^2 - 34*(1/5)^2 = -1) ∧
    (∀ m : ℕ, 1 ≤ m → ∃ x y : ℤ, x^2 - 34*y^2 ≡ -1 [ZMOD m]) ∧
    IsLeast {l | Period 34 l} 4 ∧
    (¬∃ x y : ℤ, x^2 - 34*y^2 = -1) ∧
    ¬∀ d : ℕ, 2 ≤ d → ¬IsSquare d →
      (∀ m : ℕ, 1 ≤ m → ∃ x y : ℤ, x^2 - d*y^2 ≡ -1 [ZMOD m]) → ∃ x y : ℤ, x^2 - d*y^2 = -1 :=
  ⟨by norm_num, modulo, Backwards.root34.1, none, fun H =>
    none (H 34 (by norm_num) (Backwards.notSquare 5 (by norm_num) (by norm_num)) modulo)⟩

end Arche.Lessons.Next.N5GoodFractions.FalseMinusOne

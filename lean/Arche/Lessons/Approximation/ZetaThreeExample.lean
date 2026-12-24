import Mathlib
import Arche.Lessons.Approximation.ZetaThreeIntegrals

/-! The first fractions for `ζ(3)`. -/

namespace Arche.Lessons.Approximation.ZetaThreeExample
open Finset ZetaThreeIntegrals

/-- The finite sums for `a_n` and `b_n`; the member for `n = 6` only serves to compute `ζ(3)`. -/
lemma numbers :
    (a 1 = 10 ∧ b 1 = 12) ∧ (a 2 = 146 ∧ b 2 = 351 / 2) ∧ (a 3 = 2890 ∧ b 3 = 62531 / 18) ∧
    (a 4 = 66002 ∧ b 4 = 11424695 / 144) ∧ (a 6 = 42921650 ∧ b 6 = 20637706271 / 400) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- `I_1` from the formulas for monomials. -/
lemma first : I 1 = J 0 0 - 4 * J 1 0 + 4 * J 1 1 ∧ J 0 0 = 2 * zeta3 ∧ J 1 0 = 1 ∧
    J 1 1 = 2 * (zeta3 - 1) := by
  have j00 : J 0 0 = 2 * zeta3 := by simpa using J_diag 0
  have j10 : J 1 0 = 1 := by have := J_off 1 0 one_pos; simpa using this
  have j11 : J 1 1 = 2 * (zeta3 - 1) := by simpa using J_diag 1
  refine ⟨?_, j00, j10, j11⟩
  rw [combination]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, J_symm 0 1]
  norm_num [c]; ring

/-- The bounds for `ζ(3)` that the sixth integral gives. -/
lemma zeta_bounds : (20637706271 / 17168660000 : ℝ) < zeta3 ∧
    zeta3 < 20637706271 / 17168660000 + 1 / 10 ^ 15 := by
  obtain ⟨⟨a1, b1⟩, -, -, -, a6, b6⟩ := numbers
  have s1 := size 1
  have s6 := size 6
  rw [value, a1, b1] at s1
  rw [value, a6, b6] at s6
  norm_num at s1 s6 ⊢
  constructor <;> linarith [s1.1, s1.2, s6.1, s6.2]

/-- `d_n` is multiplied by `p` if `n` is a power of the prime `p`, and unchanged otherwise. -/
lemma growth (n : ℕ) (hn : 2 ≤ n) :
    (∀ p k : ℕ, p.Prime → n = p ^ k → d n = p * d (n - 1)) ∧ (¬ IsPrimePow n → d n = d (n - 1)) := by
  have fac (m q : ℕ) (hq : q.Prime) : (d m).factorization q = q.log m := Nat.factorization_lcmUpto m hq
  have ne (m : ℕ) : d m ≠ 0 := Nat.lcmUpto_ne_zero m
  -- the logarithm to the base `q` grows only at the powers of `q`
  have stay (q : ℕ) (hq : q.Prime) (h : ∀ k, n ≠ q ^ k) : q.log n = q.log (n - 1) := by
    refine le_antisymm ?_ (Nat.log_mono_right (by omega))
    refine (Nat.le_log_iff_pow_le hq.one_lt (by omega)).mpr ?_
    have := Nat.pow_log_le_self q (show n ≠ 0 by omega)
    have := h (q.log n)
    omega
  constructor
  · rintro p k hp rfl
    have k0 : k ≠ 0 := by rintro rfl; simp at hn
    refine Nat.eq_of_factorization_eq (ne _) (mul_ne_zero hp.ne_zero (ne _)) fun q => ?_
    by_cases hq : q.Prime
    · rw [Nat.factorization_mul hp.ne_zero (ne _), add_apply, fac _ _ hq, fac _ _ hq,
        hp.factorization]
      by_cases e : q = p
      · subst e
        have : q.log (q ^ k - 1) = k - 1 := by
          refine Nat.log_eq_of_pow_le_of_lt_pow ?_ ?_
          · have := Nat.pow_lt_pow_right hq.one_lt (show k - 1 < k by omega)
            omega
          · rw [Nat.sub_add_cancel (by omega)]; omega
        rw [Nat.log_pow hq.one_lt, this, Finsupp.single_eq_same]; omega
      · rw [Finsupp.single_eq_of_ne e, zero_add]
        refine stay q hq fun j hj => e ?_
        have : p ∣ q ^ j := hj ▸ dvd_pow_self p k0
        exact ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow this)).symm
    · rw [Nat.factorization_eq_zero_of_not_prime _ hq, Nat.factorization_eq_zero_of_not_prime _ hq]
  · intro h
    refine Nat.eq_of_factorization_eq (ne _) (ne _) fun q => ?_
    by_cases hq : q.Prime
    · rw [fac _ _ hq, fac _ _ hq]
      refine stay q hq fun j hj => h ?_
      rw [hj]
      exact hq.isPrimePow.pow (by rintro rfl; simp at hj; omega)
    · rw [Nat.factorization_eq_zero_of_not_prime _ hq, Nat.factorization_eq_zero_of_not_prime _ hq]

/-- A decimal value that is correct after rounding: the distance is at most half a unit of the last
digit. -/
def Rounds (x v e : ℝ) : Prop := |x - v| ≤ e / 2

/-- nt.approx.eg-zeta-three. The values of `n = 1`, the table with its rounded columns, the integers
`A`, `B` for `n = 1, 2`, and the growth of `d_n`. -/
theorem example_ :
    (∀ x, P 1 x = 1 - 2 * x) ∧
    (I 1 = J 0 0 - 4 * J 1 0 + 4 * J 1 1 ∧ I 1 = 2 * zeta3 - 4 + 8 * (zeta3 - 1) ∧
      I 1 = 10 * zeta3 - 12) ∧
    ((a 1 = 10 ∧ b 1 = 12 ∧ b 1 / a 1 = 6 / 5) ∧ (a 2 = 146 ∧ b 2 = 351 / 2 ∧ b 2 / a 2 = 351 / 292) ∧
      (a 3 = 2890 ∧ b 3 = 62531 / 18 ∧ b 3 / a 3 = 62531 / 52020) ∧
      (a 4 = 66002 ∧ b 4 = 11424695 / 144 ∧ b 4 / a 4 = 11424695 / 9504288)) ∧
    (∀ n, I n = a n * zeta3 - b n) ∧
    (Rounds (zeta3 - (b 1 / a 1 : ℚ)) 2.1e-3 1e-4 ∧ Rounds (zeta3 - (b 2 / a 2 : ℚ)) 2.1e-6 1e-7 ∧
      Rounds (zeta3 - (b 3 / a 3 : ℚ)) 2.0e-9 1e-10 ∧ Rounds (zeta3 - (b 4 / a 4 : ℚ)) 1.8e-12 1e-13) ∧
    (Rounds (d 1 ^ 3 * I 1) 0.021 1e-3 ∧ Rounds (d 2 ^ 3 * I 2) 0.0025 1e-4 ∧
      Rounds (d 3 ^ 3 * I 3) 0.0012 1e-4 ∧ Rounds (d 4 ^ 3 * I 4) 0.0002 1e-4) ∧
    (∀ n, ∃ A B : ℤ, d n ^ 3 * I n = A * zeta3 - B) ∧
    (d 1 ^ 3 * I 1 = 10 * zeta3 - 12 ∧ d 2 ^ 3 * I 2 = 1168 * zeta3 - 1404) ∧
    ∀ n, 2 ≤ n → (∀ p k : ℕ, p.Prime → n = p ^ k → d n = p * d (n - 1)) ∧
      (¬ IsPrimePow n → d n = d (n - 1)) := by
  obtain ⟨⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩, -⟩ := numbers
  obtain ⟨z1, z2⟩ := zeta_bounds
  obtain ⟨f, j0, j1, j2⟩ := first
  have d1 : d 1 = 1 := by decide
  have d2 : d 2 = 2 := by decide
  have d3 : d 3 = 6 := by decide
  have d4 : d 4 = 12 := by decide
  refine ⟨fun x => ?_, ⟨f, ?_, ?_⟩, ?_, value, ?_, ?_, fun n => ?_, ?_, growth⟩
  · simp [P, c, Finset.sum_range_succ]; ring
  · rw [f, j0, j1, j2]; ring
  · rw [f, j0, j1, j2]; ring
  · rw [a1, b1, a2, b2, a3, b3, a4, b4]; norm_num
  · rw [a1, b1, a2, b2, a3, b3, a4, b4]
    simp only [Rounds, abs_le]
    norm_num at z1 z2 ⊢
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · rw [d1, d2, d3, d4, value, value, value, value, a1, b1, a2, b2, a3, b3, a4, b4]
    simp only [Rounds, abs_le]
    norm_num at z1 z2 ⊢
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · obtain ⟨m, hm⟩ := denominators n
    have hm' : (d n : ℝ) ^ 3 * b n = m := by exact_mod_cast hm
    refine ⟨a n * d n ^ 3, m, ?_⟩
    rw [value, ← hm']; push_cast; ring
  · rw [d1, d2, value, value, a1, b1, a2, b2]
    push_cast; constructor <;> ring

end Arche.Lessons.Approximation.ZetaThreeExample


import Arche.Lessons.NumberFieldUnits.SharedA

/-!
Legendre's criterion: a fraction nearer to `x` than half the inverse square of its denominator is a
convergent. The convergents are those of `Approximation.ContinuedFraction`, where `p x (k+1)` and
`q x (k+1)` are the numbers `p_k` and `q_k` of the prose.
-/

namespace Arche.Lessons.NumberFieldUnits.HalfSquare

open Arche.Lessons.Approximation.ContinuedFraction SharedA

variable {x : ℝ}

/-- The error `δ_k = q_k x - p_k`. -/
noncomputable def δ (x : ℝ) (k : ℕ) : ℝ := q x (k+1) * x - p x (k+1)

/-- Consecutive errors have opposite signs. -/
lemma opposite (h : Irrational x) (k : ℕ) : δ x k * δ x (k+1) < 0 := by
  have key (n : ℕ) : (Even n → 0 < δ x n) ∧ (Odd n → δ x n < 0) := by
    have Q : (0:ℝ) < q x (n+1) := by exact_mod_cast (pos h n).2
    obtain ⟨-, -, -, -, e, o⟩ := convergents h n
    refine ⟨fun H => ?_, fun H => ?_⟩
    · have := (div_lt_iff₀ Q).mp (e H)
      unfold δ; linarith
    · have := (lt_div_iff₀ Q).mp (o H)
      unfold δ; linarith
  rcases Nat.even_or_odd k with H | H
  · exact mul_neg_of_pos_of_neg ((key k).1 H) ((key (k+1)).2 H.add_one)
  · exact mul_neg_of_neg_of_pos ((key k).2 H) ((key (k+1)).1 H.add_one)

/-- There is a last denominator `q_k ≤ b`. -/
lemma lastDenominator (h : Irrational x) {b : ℤ} (hb : 1 ≤ b) :
    ∃ k, q x (k+1) ≤ b ∧ b < q x (k+2) := by
  by_contra! H
  have all (k : ℕ) : q x (k+1) ≤ b := by
    induction k with
    | zero => simpa [q] using hb
    | succ k ih => exact H k ih
  have := (growth h (b.toNat+1)).trans (all _)
  push_cast at this
  omega

/-- Step 1. A denominator below `q_{k+1}` does not give a smaller error than `q_k`. -/
theorem best (h : Irrational x) (k : ℕ) (a b : ℤ) (hb : 0 < b) (hk : b < q x (k+2)) :
    |δ x k| ≤ |b * x - a| := by
  have D := det x (k+1)
  have S : ((-1:ℤ)^(k+1))^2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  obtain ⟨u, v, ha, hbuv⟩ : ∃ u v : ℤ, a = u * p x (k+1) + v * p x (k+2) ∧
      b = u * q x (k+1) + v * q x (k+2) := by
    refine ⟨-(-1)^(k+1) * (b * p x (k+2) - a * q x (k+2)),
      -(-1)^(k+1) * (a * q x (k+1) - b * p x (k+1)), ?_, ?_⟩
    · linear_combination (-1)^(k+1) * a * D - a * S
    · linear_combination (-1)^(k+1) * b * D - b * S
  have Q := (pos h k).2
  have Q' := (pos h (k+1)).2
  have hu : u ≠ 0 := by
    rintro rfl
    rcases le_or_gt v 0 with hv | hv <;> nlinarith
  have hu1 : (1:ℝ) ≤ |(u:ℝ)| := by exact_mod_cast Int.one_le_abs hu
  have hsum : (b:ℝ) * x - a = u * δ x k + v * δ x (k+1) := by
    rw [ha, hbuv]; unfold δ; push_cast; ring
  have hsign : 0 ≤ (u * δ x k) * (v * δ x (k+1)) := by
    have uv : u * v ≤ 0 := by
      rcases lt_trichotomy v 0 with hv | rfl | hv
      · have : 0 < u := by by_contra! H; nlinarith
        exact mul_nonpos_of_nonneg_of_nonpos this.le hv.le
      · simp
      · have : u < 0 := by by_contra! H; nlinarith
        exact mul_nonpos_of_nonpos_of_nonneg this.le hv.le
    have : ((u:ℝ) * v) ≤ 0 := by exact_mod_cast uv
    nlinarith [opposite h k]
  calc |δ x k| ≤ |(u:ℝ)| * |δ x k| := le_mul_of_one_le_left (abs_nonneg _) hu1
    _ ≤ |(u:ℝ)| * |δ x k| + |(v:ℝ)| * |δ x (k+1)| := by
        linarith [mul_nonneg (abs_nonneg (v:ℝ)) (abs_nonneg (δ x (k+1)))]
    _ = |u * δ x k + v * δ x (k+1)| := by
        rw [← abs_mul, ← abs_mul, eq_comm, abs_add_eq_add_abs_iff]
        exact mul_nonneg_iff.mp hsign
    _ = |b * x - a| := by rw [hsum]

/-- Step 2. The good fraction and the convergent with the last denominator `q_k ≤ b` are equal. -/
theorem twoClose (h : Irrational x) (k : ℕ) (a b : ℤ) (hb : 1 ≤ b) (hk : q x (k+1) ≤ b)
    (hk' : b < q x (k+2)) (near : |x - a / b| < 1 / (2 * (b:ℝ)^2)) :
    a * q x (k+1) = p x (k+1) * b := by
  by_contra ne
  have B : (0:ℝ) < b := by exact_mod_cast hb
  have Q : (0:ℝ) < q x (k+1) := by exact_mod_cast (pos h k).2
  have apart : 1 / ((b:ℝ) * q x (k+1)) ≤ |(a:ℝ) / b - p x (k+1) / q x (k+1)| := by
    have one : (1:ℝ) ≤ |(a:ℝ) * q x (k+1) - b * p x (k+1)| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr (by rwa [mul_comm b]))
    rw [div_sub_div _ _ B.ne' Q.ne', abs_div, abs_of_pos (mul_pos B Q)]
    gcongr
  have errB : |(b:ℝ) * x - a| < 1 / (2 * b) := by
    have : (b:ℝ) * x - a = b * (x - a / b) := by field_simp
    rw [this, abs_mul, abs_of_pos B]
    calc _ < (b:ℝ) * (1 / (2 * (b:ℝ)^2)) := mul_lt_mul_of_pos_left near B
      _ = _ := by field_simp
  have errQ : |x - p x (k+1) / q x (k+1)| < 1 / (2 * b * q x (k+1)) := by
    have : x - p x (k+1) / (q x (k+1):ℝ) = δ x k / q x (k+1) := by unfold δ; field_simp
    rw [this, abs_div, abs_of_pos Q, ← div_div]
    exact div_lt_div_of_pos_right ((best h k a b hb hk').trans_lt errB) Q
  have tri : |(a:ℝ) / b - p x (k+1) / q x (k+1)| ≤
      |x - a / b| + |x - p x (k+1) / q x (k+1)| := by
    rw [abs_sub_comm x (a / b)]; exact abs_sub_le _ _ _
  have total : 1 / ((b:ℝ) * q x (k+1)) < 1 / (2 * (b:ℝ)^2) + 1 / (2 * b * q x (k+1)) := by
    linarith
  have : (b:ℝ) < q x (k+1) := by
    field_simp at total
    nlinarith
  exact absurd (by exact_mod_cast this : b < q x (k+1)) (not_lt.mpr hk)

/-- nt.units.half-square.proof. A fraction in lowest terms with `|x - a/b| < 1/(2b²)` is a
convergent, and numerator and denominator are those of the recursion. -/
theorem certificate (h : Irrational x) (a b : ℤ) (hb : 1 ≤ b) (co : IsCoprime a b)
    (near : |x - a / b| < 1 / (2 * (b:ℝ)^2)) :
    ∃ k, (a:ℝ) / b = p x (k+1) / q x (k+1) ∧ a = p x (k+1) ∧ b = q x (k+1) := by
  obtain ⟨k, hk, hk'⟩ := lastDenominator h hb
  have E := twoClose h k a b hb hk hk' near
  have co' := (convergents h k).2.1
  have Q := (pos h k).2
  have eb : b = q x (k+1) := by
    refine Int.dvd_antisymm (by omega) Q.le ?_ ?_
    · exact co.symm.dvd_of_dvd_mul_left ⟨p x (k+1), by rw [E]; ring⟩
    · exact co'.symm.dvd_of_dvd_mul_left ⟨a, by rw [← E]; ring⟩
  have ea : a = p x (k+1) := by
    rw [← eb] at E
    exact mul_right_cancel₀ (by omega) E
  exact ⟨k, by rw [← ea, ← eb], ea, eb⟩

end Arche.Lessons.NumberFieldUnits.HalfSquare

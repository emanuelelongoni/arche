import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Arche.Developments.MissedPoints.Claim4

/-!
Certificate for the claim `m4` of `dev.lin.nearest.best.three-points`, stated in the problem
"The line of the best fit".
-/

variable {n : ℕ}

/-- The sum of the squares of the errors of the line `y = c + d x` at the points `(x i, y i)`. -/
def cost (x y : Fin n → ℝ) (c d : ℝ) : ℝ := ∑ i, (y i - c - d * x i) ^ 2

/-- The line `y = c + d x` is best: no other pair has a smaller sum. -/
def Best (x y : Fin n → ℝ) (c d : ℝ) : Prop := ∀ c' d', cost x y c d ≤ cost x y c' d'

/-- The average of `n` numbers. -/
noncomputable def avg (x : Fin n → ℝ) : ℝ := (∑ i, x i) / n

/-- The sum of the products of the deviations from the averages. -/
noncomputable def dev (x y : Fin n → ℝ) : ℝ := ∑ i, (x i - avg x) * (y i - avg y)

theorem sum_dev (hn : 1 ≤ n) (x : Fin n → ℝ) : ∑ i, (x i - avg x) = 0 := by
  have h : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    avg, mul_div_cancel₀ _ h, sub_self]

/-- The sum of the squares, with the origin moved to the point of the averages. -/
theorem cost_eq (hn : 1 ≤ n) (x y : Fin n → ℝ) (c d : ℝ) :
    cost x y c d = n * (avg y - c - d * avg x) ^ 2 + dev y y - 2 * d * dev x y
      + d ^ 2 * dev x x := by
  have h : ∀ i, (y i - c - d * x i) ^ 2 =
      (avg y - c - d * avg x) ^ 2
      + 2 * (avg y - c - d * avg x) * (y i - avg y)
      - 2 * (avg y - c - d * avg x) * d * (x i - avg x)
      + (y i - avg y) * (y i - avg y) - 2 * d * ((x i - avg x) * (y i - avg y))
      + d ^ 2 * ((x i - avg x) * (x i - avg x)) := fun i => by ring
  simp only [cost, h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, sum_dev hn, sum_dev hn]
  simp [dev]

/-- The first part: each best line goes through the point of the averages. -/
theorem through (hn : 1 ≤ n) {x y : Fin n → ℝ} {c d : ℝ} (h : Best x y c d) :
    avg y = c + d * avg x := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := h (avg y - d * avg x) d
  rw [cost_eq hn, cost_eq hn] at h1
  have h2 : (n : ℝ) * (avg y - c - d * avg x) ^ 2 ≤ 0 := by nlinarith
  have h3 : (avg y - c - d * avg x) ^ 2 = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right h2 hn0) (sq_nonneg _)
  linarith [pow_eq_zero_iff two_ne_zero |>.1 h3]

/-- The second part, with the best pair written out. -/
theorem best_iff (hn : 1 ≤ n) {x : Fin n → ℝ} (y : Fin n → ℝ) (hx : ¬ ∀ i j, x i = x j) (c d : ℝ) :
    Best x y c d ↔ d = dev x y / dev x x ∧ c = avg y - d * avg x := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h0 : 0 < dev x x := by
    refine (Finset.sum_nonneg fun i _ => mul_self_nonneg _).lt_of_ne' fun h => hx ?_
    rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg _] at h
    have h1 : ∀ i, x i = avg x := fun i =>
      sub_eq_zero.1 (mul_self_eq_zero.1 (h i (Finset.mem_univ i)))
    exact fun i j => (h1 i).trans (h1 j).symm
  have hsq : ∀ c d, cost x y c d = n * (avg y - c - d * avg x) ^ 2 +
      dev x x * (d - dev x y / dev x x) ^ 2 + (dev y y - dev x y ^ 2 / dev x x) := by
    intro c d
    rw [cost_eq hn]
    field_simp
    ring
  constructor
  · intro h
    have hc := through hn h
    refine ⟨?_, by linarith⟩
    have h1 := h (avg y - dev x y / dev x x * avg x) (dev x y / dev x x)
    rw [hsq, hsq] at h1
    have h2 : dev x x * (d - dev x y / dev x x) ^ 2 ≤ 0 := by
      nlinarith [mul_nonneg hn0.le (sq_nonneg (avg y - c - d * avg x))]
    have h3 : (d - dev x y / dev x x) ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right h2 h0) (sq_nonneg _)
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3)
  · rintro ⟨hd, hc⟩ c' d'
    have e1 : avg y - c - d * avg x = 0 := by rw [hc]; ring
    have e2 : d - dev x y / dev x x = 0 := sub_eq_zero.2 hd
    rw [hsq c d, hsq c' d', e1, e2]
    nlinarith [mul_nonneg hn0.le (sq_nonneg (avg y - c' - d' * avg x)),
      mul_nonneg h0.le (sq_nonneg (d' - dev x y / dev x x))]

/-- The claim `m4`. -/
theorem certificate :
    (∀ (n : ℕ), 1 ≤ n → ∀ x y : Fin n → ℝ,
      -- each best line goes through the point of the averages
      (∀ c d, Best x y c d → avg y = c + d * avg x) ∧
      -- if the `x i` are not all equal, there is exactly one best pair, with the slope as stated
      ((¬ ∀ i j, x i = x j) → (∃! p : ℝ × ℝ, Best x y p.1 p.2) ∧
        ∀ c d, Best x y c d →
          d = (∑ i, (x i - avg x) * (y i - avg y)) / ∑ i, (x i - avg x) ^ 2) ∧
      -- if all `x i` are equal, the best pairs are those that go through the averages
      ((∀ i j, x i = x j) → ∀ c d, Best x y c d ↔ avg y = c + d * avg x)) ∧
    -- the three points: the best line is `y = 1/6 + x/2`, and with the coordinates exchanged
    -- it is `x = 0 + (3/2) y`
    (∀ c d, Best ![0, 1, 2] ![0, 1, 1] c d ↔ d = 1 / 2 ∧ c = 1 / 6) ∧
    (∀ c d, Best ![0, 1, 1] ![0, 1, 2] c d ↔ d = 3 / 2 ∧ c = 0) := by
  refine ⟨fun n hn x y => ⟨fun c d => through hn, fun hx => ⟨?_, fun c d h => ?_⟩,
    fun hx c d => ⟨through hn, fun h c' d' => ?_⟩⟩, fun c d => ?_, fun c d => ?_⟩
  · refine ⟨(avg y - dev x y / dev x x * avg x, dev x y / dev x x),
      (best_iff hn y hx _ _).2 ⟨rfl, rfl⟩, ?_⟩
    rintro ⟨c, d⟩ h
    obtain ⟨h1, h2⟩ := (best_iff hn y hx _ _).1 h
    simp only at h1 h2
    rw [h2, h1]
  · rw [((best_iff hn y hx _ _).1 h).1]
    simp only [dev, sq]
  · have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 : ∀ i, x i - avg x = 0 := fun i => by
      have h2 : ∑ j, (x j - avg x) = ∑ _j : Fin n, (x i - avg x) :=
        Finset.sum_congr rfl fun j _ => by rw [hx j i]
      rw [sum_dev hn, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
      exact (mul_eq_zero.1 h2.symm).resolve_left hn0.ne'
    have h3 : dev x x = 0 := by simp [dev, h1]
    have h4 : dev x y = 0 := by simp [dev, h1]
    have h5 : avg y - c - d * avg x = 0 := by linarith
    rw [cost_eq hn, cost_eq hn, h3, h4, h5]
    nlinarith [mul_nonneg hn0.le (sq_nonneg (avg y - c' - d' * avg x))]
  · rw [best_iff (by norm_num) _ fun h => by simpa using h 0 1]
    have e1 : dev ![0, 1, 2] ![0, 1, 1] / dev ![0, 1, 2] ![0, 1, 2] = 1 / 2 := by
      norm_num [dev, avg, Fin.sum_univ_three]
    have e2 : avg ![0, 1, 1] = 2 / 3 := by norm_num [avg, Fin.sum_univ_three]
    have e3 : avg ![0, 1, 2] = 1 := by norm_num [avg, Fin.sum_univ_three]
    rw [e1, e2, e3]
    refine and_congr_right fun h => ?_
    rw [h]
    norm_num
  · rw [best_iff (by norm_num) _ fun h => by simpa using h 0 1]
    have e1 : dev ![0, 1, 1] ![0, 1, 2] / dev ![0, 1, 1] ![0, 1, 1] = 3 / 2 := by
      norm_num [dev, avg, Fin.sum_univ_three]
    have e2 : avg ![0, 1, 1] = 2 / 3 := by norm_num [avg, Fin.sum_univ_three]
    have e3 : avg ![0, 1, 2] = 1 := by norm_num [avg, Fin.sum_univ_three]
    rw [e1, e2, e3]
    refine and_congr_right fun h => ?_
    rw [h]
    norm_num

end Arche.Developments.MissedPoints.Claim4

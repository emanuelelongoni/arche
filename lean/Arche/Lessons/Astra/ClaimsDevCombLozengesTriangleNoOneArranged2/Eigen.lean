import Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.HahnDefs

namespace Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Eigen

open Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.HahnDefs
open Finset Polynomial
open Matrix hiding J

noncomputable section

variable {n m : ℕ} {w : ℕ → ℝ}

private lemma B_nonneg (hm : m ≤ n) {y : ℕ} (hy : y < n + m) : 0 ≤ B n m y := by
  have a : (y : ℝ) + 1 ≤ n + (m : ℝ) := by exact_mod_cast hy
  have b : (y : ℝ) + 1 ≤ 2 * (n : ℝ) := by
    exact_mod_cast (show y + 1 ≤ 2 * n by omega)
  exact mul_nonneg (by linarith) (by linarith)

private lemma E_nonneg (hm : m ≤ n) (y : ℕ) : 0 ≤ E n m y :=
  mul_nonneg (by positivity) (add_nonneg (sub_nonneg.mpr (by exact_mod_cast hm)) (by positivity))

private lemma balance {a b p q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : p * a = q * b) :
    Real.sqrt (a * b) * Real.sqrt q = a * Real.sqrt p := by
  have e : a * b * q = a ^ 2 * p := by
    calc
      _ = a * (q * b) := by ring
      _ = _ := by rw [← h]; ring
  rw [← Real.sqrt_mul (mul_nonneg ha hb), e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha]

private lemma upper (y : Fin (n + m)) (f : ℕ → ℝ) :
    (∑ z : Fin (n + m), if y.val + 1 = z.val then B n m y.val * f z.val else 0) =
      B n m y.val * f (y.val + 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun z => if y.val + 1 = z then B n m y.val * f z else 0),
    sum_ite_eq]
  simp only [mem_range]
  split
  · rfl
  · have e : (n : ℝ) + m = (y.val : ℝ) + 1 := by
      exact_mod_cast (show n + m = y.val + 1 by omega)
    have h : B n m y.val = 0 := by unfold B; rw [e]; ring
    simp [h]

private lemma lower (y : Fin (n + m)) (f : ℕ → ℝ) :
    (∑ z : Fin (n + m), if z.val + 1 = y.val then E n m y.val * f z.val else 0) =
      E n m y.val * f (y.val - 1) := by
  by_cases h : y.val = 0
  · simp [h, E]
  have iff (z : Fin (n + m)) : z.val + 1 = y.val ↔ z.val = y.val - 1 := by omega
  simp only [iff]
  rw [Fin.sum_univ_eq_sum_range (fun z => if z = y.val - 1 then E n m y.val * f z else 0),
    sum_ite_eq', ite_eq_left (mem_range.mpr (by omega))]

/-- Detailed balance conjugates the weighted three-term difference operator
to J. The endpoint coefficients B(N−1) and E(0) vanish. -/
theorem apply_weighted (hm : m ≤ n)
    (hr : ∀ i, i + 1 < n + m → w i * B n m i = w (i + 1) * E n m (i + 1))
    (f : ℕ → ℝ) (y : Fin (n + m)) :
    (J n m *ᵥ fun z => f z.val * Real.sqrt (w z.val)) y =
      (B n m y.val * (f y.val - f (y.val + 1)) + E n m y.val * (f y.val - f (y.val - 1))) *
        Real.sqrt (w y.val) := by
  have entry (z : Fin (n + m)) :
      J n m y z * (f z.val * Real.sqrt (w z.val)) =
        ((if y = z then (B n m y.val + E n m y.val) * f z.val else 0) -
        (if y.val + 1 = z.val then B n m y.val * f z.val else 0) -
        (if z.val + 1 = y.val then E n m y.val * f z.val else 0)) * Real.sqrt (w y.val) := by
    by_cases h : y = z
    · subst z; simp [J, mul_assoc]
    by_cases hz : y.val + 1 = z.val
    · have h' : z.val + 1 ≠ y.val := by omega
      have he : w y.val * B n m y.val = w z.val * E n m z.val := by
        rw [← hz]; exact hr _ (by omega)
      have e := balance (B_nonneg hm y.isLt) (E_nonneg hm z.val) he
      simp only [J, of_apply, h, hz, h', ↓reduceIte]
      rw [neg_mul, mul_left_comm, e]
      ring
    by_cases hy : z.val + 1 = y.val
    · have he : w y.val * E n m y.val = w z.val * B n m z.val := by
        rw [← hy]; exact (hr _ (by omega)).symm
      have e := balance (E_nonneg hm y.val) (B_nonneg hm z.isLt) he
      rw [mul_comm (E n m y.val)] at e
      simp only [J, of_apply, h, hz, hy, ↓reduceIte]
      rw [neg_mul, mul_left_comm, e]
      ring
    simp [J, h, hz, hy]
  simp only [mulVec, dotProduct, entry, ← sum_mul, sum_sub_distrib,
    Fintype.sum_ite_eq, upper, lower]
  ring

/-- The falling factorials give a triangular difference rule with only one
lower term. The row U k is their evaluation multiplied by the square root
of the weight. -/
def fall (k y : ℕ) : ℝ := (descPochhammer ℝ k).eval y

def U (n m : ℕ) (w : ℕ → ℝ) (k : ℕ) (y : Fin (n + m)) : ℝ :=
  fall k y.val * Real.sqrt (w y.val)

def lowerCoeff (n m k : ℕ) : ℝ := (k : ℝ) * (n + (m : ℝ) - k) * (2 * (n : ℝ) - k)

theorem lowerCoeff_pos (hm : m ≤ n) {k : ℕ} (hk : k + 1 < n + m) :
    0 < lowerCoeff n m (k + 1) := by
  have a : ((k + 1 : ℕ) : ℝ) < n + (m : ℝ) := by exact_mod_cast hk
  have b : ((k + 1 : ℕ) : ℝ) < 2 * (n : ℝ) := by
    exact_mod_cast (show k + 1 < 2 * n by omega)
  exact mul_pos (mul_pos (by positivity) (sub_pos.mpr a)) (sub_pos.mpr b)

theorem fall_zero (y : ℕ) : fall 0 y = 1 := by simp [fall]

theorem fall_at_zero (k : ℕ) : fall k 0 = if k = 0 then 1 else 0 := by
  simp [fall, descPochhammer_eval_zero]

theorem fall_succ (k y : ℕ) : fall (k + 1) y = fall k y * ((y : ℝ) - k) :=
  descPochhammer_succ_eval k (y : ℝ)

private lemma next (k y : ℕ) : fall (k + 1) (y + 1) = ((y : ℝ) + 1) * fall k y := by
  simp only [fall, descPochhammer_succ_left, eval_mul, eval_X, eval_comp, eval_sub, eval_one,
    Nat.cast_add, Nat.cast_one, add_sub_cancel_right]

private lemma forward (k y : ℕ) :
    fall (k + 1) (y + 1) - fall (k + 1) y = ((k : ℝ) + 1) * fall k y := by
  rw [next, fall_succ]
  ring

private lemma backward (k y : ℕ) :
    (y : ℝ) * (fall (k + 1) y - fall (k + 1) (y - 1)) =
      ((k : ℝ) + 1) * fall (k + 1) y := by
  cases y with
  | zero => simp [fall_at_zero]
  | succ y =>
    rw [Nat.add_sub_cancel, forward, next]
    push_cast
    ring

private lemma difference (n m k y : ℕ) :
    B n m y * (fall (k + 1) y - fall (k + 1) (y + 1)) +
      E n m y * (fall (k + 1) y - fall (k + 1) (y - 1)) =
    eig n (k + 1) * fall (k + 1) y - lowerCoeff n m (k + 1) * fall k y := by
  rw [E, mul_comm (y : ℝ), mul_assoc ((n : ℝ) - m + y), backward, ← neg_sub, forward,
    fall_succ, B, eig, lowerCoeff]
  push_cast
  ring

theorem action_zero (hm : m ≤ n)
    (hr : ∀ i, i + 1 < n + m → w i * B n m i = w (i + 1) * E n m (i + 1)) :
    J n m *ᵥ U n m w 0 = 0 := by
  funext y
  refine (apply_weighted hm hr (fall 0) y).trans ?_
  simp [fall_zero]

theorem action_succ (hm : m ≤ n)
    (hr : ∀ i, i + 1 < n + m → w i * B n m i = w (i + 1) * E n m (i + 1)) (k : ℕ) :
    J n m *ᵥ U n m w (k + 1) =
      eig n (k + 1) • U n m w (k + 1) - lowerCoeff n m (k + 1) • U n m w k := by
  funext y
  refine (apply_weighted hm hr (fall (k + 1)) y).trans ?_
  rw [difference]
  simp only [U, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

end

end Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Eigen

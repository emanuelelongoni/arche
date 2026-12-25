import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt

set_option autoImplicit false

namespace Arche.Developments.AtMostThree.Claim4

/-!
Certificate for the claim `m4` of `dev.lin.nearest.length.at-most-three`, stated in the problem
"The average knows less".
-/

variable {n : ℕ}

/-- The average of `n` numbers. -/
noncomputable def avg (x : Fin n → ℝ) : ℝ := (∑ i, x i) / n

/-- The average of the squares minus the square of the average is the average of the squared
distances from the average. -/
theorem gap (hn : 1 ≤ n) (x : Fin n → ℝ) :
    avg (fun i => x i ^ 2) - avg x ^ 2 = (∑ i, (x i - avg x) ^ 2) / n := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have h : ∑ i, (x i - avg x) ^ 2 = ∑ i, x i ^ 2 - 2 * avg x * ∑ i, x i + n * avg x ^ 2 := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    congr 2
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h]
  simp only [avg]
  field_simp
  ring

/-- The square of the average is at most the average of the squares. -/
theorem sq_avg_le (hn : 1 ≤ n) (x : Fin n → ℝ) : avg x ^ 2 ≤ avg fun i => x i ^ 2 := by
  have h : 0 ≤ (∑ i, (x i - avg x) ^ 2) / (n : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg n)
  linarith [gap hn x]

/-- Equality holds exactly if all numbers are equal. -/
theorem sq_avg_eq_iff (hn : 1 ≤ n) (x : Fin n → ℝ) :
    avg x ^ 2 = avg (fun i => x i ^ 2) ↔ ∀ i j, x i = x j := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  constructor
  · intro h
    have hg := gap hn x
    rw [h, sub_self] at hg
    have h0 := (div_eq_zero_iff.1 hg.symm).resolve_right hn0
    have hx : ∀ i, x i = avg x := fun i => sub_eq_zero.1 <| pow_eq_zero_iff two_ne_zero |>.1 <|
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (x i - avg x)).1 h0 i
        (Finset.mem_univ i)
    exact fun i j => (hx i).trans (hx j).symm
  · intro h
    obtain ⟨c, hc⟩ : ∃ c, ∀ i, x i = c := ⟨x ⟨0, hn⟩, fun i => h i _⟩
    simp only [avg, hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp

/-- The product of the sum and the sum of the inverses. -/
theorem sum_mul_sum_inv (x : Fin n → ℝ) (hx : ∀ i, 0 < x i) :
    (n : ℝ) ^ 2 ≤ (∑ i, x i) * ∑ i, 1 / x i := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => √(x i)) (fun i => 1 / √(x i))
  have h1 : ∀ i, √(x i) * (1 / √(x i)) = 1 := fun i =>
    mul_one_div_cancel (Real.sqrt_pos.2 (hx i)).ne'
  have h2 : ∀ i, √(x i) ^ 2 = x i := fun i => Real.sq_sqrt (hx i).le
  simpa only [h1, div_pow, one_pow, h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] using h

/-- The claim `m4`. -/
theorem certificate (hn : 1 ≤ n) (x : Fin n → ℝ) :
    -- the square of the average and the average of the squares
    avg x ^ 2 ≤ avg (fun i => x i ^ 2) ∧
    (avg x ^ 2 = avg (fun i => x i ^ 2) ↔ ∀ i j, x i = x j) ∧
    -- if all numbers are positive
    ((∀ i, 0 < x i) →
      (n : ℝ) ^ 2 ≤ (∑ i, x i) * ∑ i, 1 / x i ∧
      n / (∑ i, 1 / x i) ≤ avg x ∧
      avg x ≤ (∑ i, x i ^ 2) / ∑ i, x i ∧
      ((∃ i j, x i ≠ x j) → avg x < (∑ i, x i ^ 2) / ∑ i, x i)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨sq_avg_le hn x, sq_avg_eq_iff hn x, fun hx => ?_⟩
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hS : 0 < ∑ i, x i := Finset.sum_pos (fun i _ => hx i) hne
  have hT : 0 < ∑ i, 1 / x i := Finset.sum_pos (fun i _ => one_div_pos.2 (hx i)) hne
  have hsq : avg x ^ 2 = avg x * (∑ i, x i) / n := by rw [avg]; ring
  have hle := sq_avg_le hn x
  refine ⟨sum_mul_sum_inv x hx, ?_, ?_, ?_⟩
  · rw [avg, div_le_div_iff₀ hT hn0, ← pow_two]
    exact sum_mul_sum_inv x hx
  · rw [le_div_iff₀ hS]
    rw [hsq] at hle
    exact (div_le_div_iff_of_pos_right hn0).1 hle
  · rintro ⟨i, j, hij⟩
    have hlt := lt_of_le_of_ne hle fun h => hij ((sq_avg_eq_iff hn x).1 h i j)
    rw [lt_div_iff₀ hS]
    rw [hsq] at hlt
    exact (div_lt_div_iff_of_pos_right hn0).1 hlt

end Arche.Developments.AtMostThree.Claim4

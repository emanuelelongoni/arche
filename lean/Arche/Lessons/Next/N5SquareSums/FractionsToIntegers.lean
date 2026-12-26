import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Order.Round
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic

/-! # From fractions to integers: the theorem of Davenport and Cassels for at most three squares -/

namespace Arche.Lessons.Next.N5SquareSums.FractionsToIntegers
open Matrix

variable {k : ℕ}

/-- `t ≥ 1` is the denominator of a rational point: `x · x = t² n` with an integer point `x`. -/
def Den (k : ℕ) (n : ℤ) (t : ℕ) : Prop := 1 ≤ t ∧ ∃ x : Fin k → ℤ, x ⬝ᵥ x = (t : ℤ) ^ 2 * n

/-- A sum of `k` squares of fractions has a common denominator. -/
theorem den_exists (n : ℤ) (q : Fin k → ℚ) (h : (n : ℚ) = ∑ i, q i ^ 2) : ∃ t, Den k n t := by
  classical
  let t := ∏ i, (q i).den
  have int (i : Fin k) : ∃ a : ℤ, (a : ℚ) = t * q i := by
    obtain ⟨c, hc⟩ : (q i).den ∣ t := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    refine ⟨c * (q i).num, ?_⟩
    rw [hc]
    push_cast
    rw [mul_right_comm, Rat.den_mul_eq_num]
    ring
  choose x hx using int
  refine ⟨t, Finset.prod_pos fun i _ => (q i).den_pos, x, ?_⟩
  apply Int.cast_injective (α := ℚ)
  simp only [dotProduct]
  push_cast
  rw [h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [hx]; ring

/-- Step 1. The nearest integer point, with `z = x/t - y`. Here `k ≤ 3` is used. -/
theorem step1 (hk : k ≤ 3) (x : Fin k → ℤ) (t : ℕ) :
    ∃ y : Fin k → ℤ, (∑ i, ((x i : ℚ) / t - y i) ^ 2) ≤ k / 4 ∧ (k : ℚ) / 4 < 1 := by
  refine ⟨fun i => round ((x i : ℚ) / t), ?_, ?_⟩
  · calc _ ≤ ∑ _i : Fin k, (1 : ℚ) / 4 := Finset.sum_le_sum fun i _ => by
          have := abs_sub_round ((x i : ℚ) / t)
          rw [← sq_abs]
          nlinarith [abs_nonneg ((x i : ℚ) / t - round ((x i : ℚ) / t))]
      _ = k / 4 := by simp; ring
  · have : (k : ℚ) ≤ 3 := by exact_mod_cast hk
    linarith

/-- Step 2. The second point of the line. -/
theorem step2 (x y : Fin k → ℤ) (t n : ℤ) (hx : x ⬝ᵥ x = t ^ 2 * n) :
    let a := y ⬝ᵥ y - n
    let b := 2 * (n * t - x ⬝ᵥ y)
    (a • x + b • y) ⬝ᵥ (a • x + b • y) = (a * t + b) ^ 2 * n := by
  intro a b
  have xy : 2 * (x ⬝ᵥ y) = 2 * n * t - b := by simp only [b]; ring
  have yy : y ⬝ᵥ y = n + a := by simp only [a]; ring
  calc _ = a ^ 2 * (x ⬝ᵥ x) + a * b * (2 * (x ⬝ᵥ y)) + b ^ 2 * (y ⬝ᵥ y) := by
        simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
          dotProduct_comm y x]
        ring
    _ = a ^ 2 * t ^ 2 * n + a * b * (2 * n * t - b) + b ^ 2 * (n + a) := by rw [hx, xy, yy]; ring
    _ = _ := by ring

/-- Step 3, the identity `t t' = t² (z · z)`. -/
theorem step3 (x y : Fin k → ℤ) (t : ℕ) (n : ℤ) (ht : 1 ≤ t) (hx : x ⬝ᵥ x = (t : ℤ) ^ 2 * n) :
    (((t : ℤ) * ((y ⬝ᵥ y - n) * t + 2 * (n * t - x ⬝ᵥ y)) : ℤ) : ℚ) =
      (t : ℚ) ^ 2 * ∑ i, ((x i : ℚ) / t - y i) ^ 2 := by
  have t0 : (t : ℚ) ≠ 0 := by positivity
  have e : (t : ℤ) * ((y ⬝ᵥ y - n) * t + 2 * (n * t - x ⬝ᵥ y)) =
      ((t : ℤ) • y - x) ⬝ᵥ ((t : ℤ) • y - x) := by
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_comm y x]
    linear_combination -hx
  rw [e, dotProduct, Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  field_simp
  ring

/-- nt.counting-squares.fractions-to-integers.proof -/
theorem fractions_to_integers (k : ℕ) (hk : k ∈ ({1, 2, 3} : Set ℕ)) (n : ℤ)
    (h : ∃ q : Fin k → ℚ, (n : ℚ) = ∑ i, q i ^ 2) : ∃ x : Fin k → ℤ, n = ∑ i, x i ^ 2 := by
  classical
  have hk : k ≤ 3 := by rcases hk with rfl | rfl | rfl <;> norm_num
  obtain ⟨q, hq⟩ := h
  have ex := den_exists n q hq
  -- the least denominator
  let t := Nat.find ex
  obtain ⟨ht, x, hx⟩ : Den k n t := Nat.find_spec ex
  obtain ⟨y, z1, k1⟩ := step1 hk x t
  have zlt := z1.trans_lt k1
  have t0 : (0 : ℚ) < t := by exact_mod_cast ht
  by_cases z0 : ∑ i, ((x i : ℚ) / t - y i) ^ 2 = 0
  · -- `z = 0`
    have each (i : Fin k) : (x i : ℚ) = t * y i := by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).mp z0 i (Finset.mem_univ i)
      have := pow_eq_zero_iff two_ne_zero |>.mp this
      field_simp at this
      linarith
    refine ⟨y, ?_⟩
    have e : (t : ℤ) ^ 2 * n = t ^ 2 * ∑ i, y i ^ 2 := by
      rw [← hx, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : x i = t * y i := by exact_mod_cast each i
      rw [this]; ring
    exact mul_left_cancel₀ (by positivity) e
  · -- `z ≠ 0`: a smaller denominator
    exfalso
    have zpos := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg _) (Ne.symm z0)
    have s3 := step3 x y t n ht hx
    set t' : ℤ := (y ⬝ᵥ y - n) * t + 2 * (n * t - x ⬝ᵥ y) with def'
    push_cast at s3
    have pos : 0 < t' := by
      have : (0 : ℚ) < t * t' := by rw [s3]; positivity
      exact_mod_cast pos_of_mul_pos_right this t0.le
    have lt : t' < t := by
      have : (t : ℚ) * t' < t * t := by rw [s3]; nlinarith [mul_pos t0 t0]
      exact_mod_cast lt_of_mul_lt_mul_left this t0.le
    have d : Den k n t'.toNat := by
      refine ⟨by omega, (y ⬝ᵥ y - n) • x + (2 * (n * t - x ⬝ᵥ y)) • y, ?_⟩
      rw [Int.toNat_of_nonneg pos.le]
      exact step2 x y t n hx
    have : t ≤ t'.toNat := Nat.find_min' ex d
    omega

/-- The remark: the example for `3`, and the place where the proof stops for four squares. -/
theorem remark : (3 : ℚ) = (5 / 3) ^ 2 + (1 / 3) ^ 2 + (1 / 3) ^ 2 ∧
    (∀ s : ℚ, s ≠ 0 → (2 + s * (5 / 3 - 2)) ^ 2 + (s * (1 / 3)) ^ 2 + (s * (1 / 3)) ^ 2 = 3 →
      s = 1 ∨ (2 + s * (5 / 3 - 2) = 1 ∧ s * (1 / 3) = 1)) ∧
    (7 : ℚ) = (5 / 2) ^ 2 + 3 * (1 / 2) ^ 2 ∧
    (∀ a b c d : ℤ, 1 ≤ ((5 : ℚ) / 2 - a) ^ 2 + (1 / 2 - b) ^ 2 + (1 / 2 - c) ^ 2 +
      (1 / 2 - d) ^ 2) := by
  refine ⟨by norm_num, fun s _ h => ?_, by norm_num, fun a b c d => ?_⟩
  · have : (s - 1) * (s - 3) = 0 := by linear_combination 3 * h
    rcases mul_eq_zero.mp this with h | h
    · exact .inl (by linarith)
    · obtain rfl : s = 3 := by linarith
      exact .inr (by norm_num)
  · have odd (u : ℤ) (hu : u % 2 = 1) : (1 : ℚ) / 4 ≤ ((u : ℚ) / 2) ^ 2 := by
      have : 1 ≤ u ^ 2 := by
        have : u ≠ 0 := by omega
        have := sq_pos_of_ne_zero this
        omega
      have : (1 : ℚ) ≤ (u : ℚ) ^ 2 := by exact_mod_cast this
      linarith
    have h1 := odd (5 - 2 * a) (by omega)
    have h2 := odd (1 - 2 * b) (by omega)
    have h3 := odd (1 - 2 * c) (by omega)
    have h4 := odd (1 - 2 * d) (by omega)
    push_cast at h1 h2 h3 h4
    linarith

end Arche.Lessons.Next.N5SquareSums.FractionsToIntegers

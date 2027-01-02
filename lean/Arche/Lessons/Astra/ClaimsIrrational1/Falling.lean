import Mathlib

noncomputable section
namespace Arche.Lessons.Astra.ClaimsIrrational1.Falling

open Finset Filter Topology

variable (a : ℕ → ℤ) (q : ℚ)

def paid (k : ℕ) : ℝ := ∑ i ∈ range k, 1 / (a i : ℝ)
def R (k : ℕ) : ℝ := q - paid a k

lemma step (k : ℕ) : R a q (k+1) = R a q k - 1 / (a k : ℝ) := by
  simp only [R, paid, sum_range_succ, sub_add_eq_sub_sub]

def den (k : ℕ) : ℤ := q.den * ∏ j ∈ range k, a j
def num : ℕ → ℤ
  | 0 => q.num
  | k+1 => a k * num k - den a q k

variable (h0 : 2 ≤ a 0) (hg : ∀ i, a i ^ 2 - a i + 1 ≤ a (i+1))

include h0 hg

lemma size (k : ℕ) : 1 < (a k : ℝ) := by
  suffices h : 2 ≤ a k by exact_mod_cast (show (1:ℤ) < a k by omega)
  induction k with
  | zero => exact h0
  | succ k ih => nlinarith [hg k]

lemma positive (k : ℕ) : 0 < (den a q k : ℝ) := by
  simp only [den, Int.cast_mul, Int.cast_natCast, Int.cast_prod]
  exact mul_pos (by exact_mod_cast q.den_pos) (prod_pos fun i _ => lt_trans zero_lt_one (size a h0 hg i))

lemma clear (k : ℕ) : (num a q k : ℝ) = den a q k * R a q k := by
  induction k with
  | zero =>
    simp only [num, den, R, paid, range_zero, prod_empty, sum_empty, mul_one,
      Int.cast_natCast, sub_zero, Rat.cast_def q]
    have : 0 < (q.den:ℝ) := by exact_mod_cast q.den_pos
    field_simp
  | succ k ih =>
    have hp := lt_trans zero_lt_one (size a h0 hg k)
    have hd : den a q (k+1) = den a q k * a k := by rw [den, den, prod_range_succ, mul_assoc]
    rw [num, Int.cast_sub, Int.cast_mul, ih, hd, Int.cast_mul, step]
    field_simp

lemma envelope : Antitone (fun k => paid a k + 1 / ((a k : ℝ)-1)) := by
  apply antitone_nat_of_succ_le
  intro k
  have hl := size a h0 hg k
  have hp : 0 < (a k : ℝ) := by linarith
  have hd : 0 < (a k : ℝ) - 1 := by linarith
  have hb : (a k:ℝ)^2 - a k + 1 ≤ a (k+1) := by exact_mod_cast hg k
  have hm : (a k:ℝ)*((a k:ℝ)-1) ≤ (a (k+1):ℝ)-1 := by linarith
  simp only [paid, sum_range_succ, add_assoc]
  apply add_le_add_right
  calc
    _ ≤ 1 / (a k : ℝ) + 1 / ((a k:ℝ)*((a k:ℝ)-1)) :=
      add_le_add le_rfl (one_div_le_one_div_of_le (by positivity) hm)
    _ = _ := by field_simp; ring

variable (hs : HasSum (fun i => 1/(a i:ℝ)) (q:ℝ))
include hs

lemma bounds (k : ℕ) : 0 ≤ R a q k ∧ R a q k ≤ 1 / ((a k:ℝ)-1) := by
  have ht : Tendsto (paid a) atTop (𝓝 (q:ℝ)) := hs.tendsto_sum_nat
  rw [R, sub_nonneg, sub_le_iff_le_add', and_iff_right
    (show paid a k ≤ q from hs.summable.sum_le_tsum (range k)
      (fun i _ => one_div_nonneg.mpr (by linarith [size a h0 hg i])) |>.trans_eq hs.tsum_eq)]
  apply le_of_tendsto ht
  filter_upwards [eventually_ge_atTop k] with i hi
  exact le_trans (le_add_of_nonneg_right (one_div_nonneg.mpr
    (sub_nonneg.mpr (size a h0 hg i).le))) (envelope a h0 hg hi)

lemma falls : Antitone (num a q) := by
  apply antitone_nat_of_succ_le
  intro k
  have ht := (bounds a q h0 hg hs k).2
  rw [le_div_iff₀ (by linarith [size a h0 hg k])] at ht
  apply Int.cast_le (R := ℝ) |>.mp
  rw [num, Int.cast_sub, Int.cast_mul, clear a q h0 hg]
  nlinarith [mul_le_mul_of_nonneg_left ht (positive a q h0 hg k).le]

lemma exact_tail : ∃ k, ∀ i ≥ k, R a q i = 1 / ((a i:ℝ)-1) := by
  have hn (i : ℕ) : 0 ≤ num a q i := by
    apply (Int.cast_le (R := ℝ)).mp
    rw [Int.cast_zero]
    rw [clear a q h0 hg]
    exact mul_nonneg (positive a q h0 hg i).le (bounds a q h0 hg hs i).1
  obtain ⟨_, ⟨k, rfl⟩, hmin⟩ := Int.exists_least_of_bdd (P := fun z => ∃ k, num a q k = z)
    ⟨0, by rintro _ ⟨k, rfl⟩; exact hn k⟩ ⟨_, 0, rfl⟩
  refine ⟨k, fun i hi => ?_⟩
  have he : num a q (i+1) = num a q i :=
    le_antisymm (falls a q h0 hg hs (Nat.le_succ i))
      ((falls a q h0 hg hs hi).trans (hmin _ ⟨_, rfl⟩))
  have he' := congrArg (Int.cast : ℤ → ℝ) he
  rw [num, Int.cast_sub, Int.cast_mul, clear a q h0 hg] at he'
  rw [eq_div_iff (by linarith [size a h0 hg i])]
  apply mul_left_cancel₀ (positive a q h0 hg i).ne'
  linarith

/-- Index zero denotes the first denominator. -/
theorem certificate : ∃ k, ∀ i ≥ k, a (i+1) = a i^2 - a i + 1 := by
  obtain ⟨k,hk⟩ := exact_tail a q h0 hg hs
  refine ⟨k, fun i hi => ?_⟩
  have he := step a q i
  rw [hk i hi, hk (i+1) (by omega)] at he
  have hp := lt_trans zero_lt_one (size a h0 hg i)
  have hu := sub_pos.mpr (size a h0 hg i)
  have hv := sub_pos.mpr (size a h0 hg (i+1))
  field_simp at he
  apply Int.cast_injective (α := ℝ)
  push_cast
  linarith

end Arche.Lessons.Astra.ClaimsIrrational1.Falling

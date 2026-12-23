import Arche.Lessons.YesNoFunctions.Bonami
import Arche.Lessons.YesNoFunctions.InfluenceCoefficients

/-! A coordinate of small influence has little weight in low degree: smooth `D_i f`. -/
namespace Arche.Lessons.YesNoFunctions.SmallInfluences
open Finset hiding inf
open Shared Expansion Noise InfluenceCoefficients

variable {n : ℕ}

lemma rho_pow (k : ℕ) : ((1 / √3 : ℝ) ^ k) ^ 2 = 3 ^ (-(k : ℝ)) := by
  rw [← pow_mul, mul_comm, pow_mul, Bonami.rho_sq, Real.rpow_neg (by norm_num),
    Real.rpow_natCast, one_div, inv_pow]

/-- Step 1: the mean square of the smoothed difference. -/
lemma smoothed_difference (i : Fin n) (f : Cube (Fin n) → ℝ) :
    mean (fun x => noise (1 / √3) (diff i f) x ^ 2)
      = ∑ S with i ∈ S, 3 ^ (-(#S : ℝ)) * coeff f S ^ 2 := by
  rw [mean_sq, sum_filter]
  refine sum_congr rfl fun S _ => ?_
  rw [coeff_noise, coeff_diff, mul_pow, rho_pow]
  split_ifs <;> simp

/-- The values of `D_i f` are `-1`, `0` and `1`. -/
lemma diff_values {f : Cube (Fin n) → ℝ} (hf : YesNo f) (i : Fin n) (x : Cube (Fin n)) :
    diff i f x = -1 ∨ diff i f x = 0 ∨ diff i f x = 1 := by
  unfold diff
  rcases hf x with h | h <;> rcases hf (Shared.flip i x) with h' | h' <;> rw [h, h'] <;> norm_num

/-- So `|D_i f|^(4/3) = (D_i f)²`. -/
lemma few_values {f : Cube (Fin n) → ℝ} (hf : YesNo f) (i : Fin n) (x : Cube (Fin n)) :
    |diff i f x| ^ (4 / 3 : ℝ) = diff i f x ^ 2 := by
  rcases diff_values hf i x with h | h | h <;> rw [h]
  · simp
  · rw [abs_zero, Real.zero_rpow (by norm_num)]; norm_num
  · simp

/-- Step 2: part (d) of Bonami's inequality for `D_i f`. -/
lemma weighted {f : Cube (Fin n) → ℝ} (hf : YesNo f) (i : Fin n) :
    ∑ S with i ∈ S, 3 ^ (-(#S : ℝ)) * coeff f S ^ 2 ≤ inf i f ^ (3 / 2 : ℝ) := by
  have h := ((Bonami.bonami.2 n (diff i f)).2).2
  rw [smoothed_difference] at h
  simp only [few_values hf i] at h
  exact h

/-- Step 3: for the sets with at most `d` elements `1 ≤ 3^d 3^(-|S|)`. -/
lemma low {f : Cube (Fin n) → ℝ} (hf : YesNo f) (i : Fin n) (d : ℝ) :
    ∑ S with i ∈ S ∧ (#S : ℝ) ≤ d, coeff f S ^ 2 ≤ 3 ^ d * inf i f ^ (3 / 2 : ℝ) := by
  calc ∑ S with i ∈ S ∧ (#S : ℝ) ≤ d, coeff f S ^ 2
      ≤ ∑ S with i ∈ S ∧ (#S : ℝ) ≤ d, 3 ^ d * (3 ^ (-(#S : ℝ)) * coeff f S ^ 2) := by
        refine sum_le_sum fun S hS => ?_
        have h1 : (1 : ℝ) ≤ 3 ^ d * 3 ^ (-(#S : ℝ)) := by
          rw [← Real.rpow_add (by norm_num)]
          exact Real.one_le_rpow (by norm_num) (by linarith [(mem_filter.1 hS).2.2])
        rw [← mul_assoc]
        exact le_mul_of_one_le_left (sq_nonneg _) h1
    _ ≤ ∑ S with i ∈ S, 3 ^ d * (3 ^ (-(#S : ℝ)) * coeff f S ^ 2) := by
        refine sum_le_sum_of_subset_of_nonneg (fun S hS => ?_) fun S _ _ => by positivity
        exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hS).2.1⟩
    _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (weighted hf i) (by positivity)

/-- Certifies `comb.boolean.small-influences.proof`: both inequalities. -/
theorem smallInfluences (n : ℕ) (f : Cube (Fin n) → ℝ) (hf : YesNo f) (i : Fin n) :
    ∑ S with i ∈ S, 3 ^ (-(#S : ℝ)) * coeff f S ^ 2 ≤ inf i f ^ (3 / 2 : ℝ) ∧
    ∀ d : ℝ, 0 ≤ d →
      ∑ S with i ∈ S ∧ (#S : ℝ) ≤ d, coeff f S ^ 2 ≤ 3 ^ d * inf i f ^ (3 / 2 : ℝ) :=
  ⟨weighted hf i, fun d _ => low hf i d⟩

end Arche.Lessons.YesNoFunctions.SmallInfluences

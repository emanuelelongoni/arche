import Arche.Lessons.YesNoFunctions.SmallInfluences
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The theorem of Kahn, Kalai and Linial: either the total influence is large or one
influence is. -/
namespace Arche.Lessons.YesNoFunctions.Kkl
open Finset hiding inf
open Shared Expansion InfluenceCoefficients

variable {n : ℕ}

lemma var_nonneg (f : Cube (Fin n) → ℝ) : 0 ≤ var f := by
  rw [var_eq]
  exact sum_nonneg fun _ _ => sq_nonneg _

lemma convex_three : ConvexOn ℝ Set.univ (fun t : ℝ => (3 : ℝ) ^ (-t)) := by
  have h := convexOn_rpow_left (b := (3 : ℝ)⁻¹) (by norm_num)
  refine h.congr fun t _ => ?_
  simp only
  rw [Real.rpow_neg (by norm_num), Real.inv_rpow (by norm_num)]

/-- Step 1: with the weights `f̂(S)²/V` the mean of `|S|` is `K`; apply Jensen's inequality. -/
lemma small_sets_carry_weight (f : Cube (Fin n) → ℝ) (hV : 0 < var f) :
    3 ^ (-(totalInf f / var f)) * var f
      ≤ ∑ S : Finset (Fin n) with S ≠ ∅, 3 ^ (-(#S : ℝ)) * coeff f S ^ 2 := by
  have h1 : ∑ S : Finset (Fin n) with S ≠ ∅, coeff f S ^ 2 / var f = 1 := by
    rw [← sum_div, ← var_eq, div_self hV.ne']
  have h2 : ∑ S : Finset (Fin n) with S ≠ ∅, coeff f S ^ 2 / var f * (#S : ℝ)
      = totalInf f / var f := by
    rw [totalInf_eq, sum_div, sum_filter]
    refine sum_congr rfl fun S _ => ?_
    split_ifs with h
    · ring
    · simp [not_not.1 h]
  have h3 := convex_three.map_sum_le (t := ({S | S ≠ ∅} : Finset (Finset (Fin n))))
    (w := fun S => coeff f S ^ 2 / var f) (p := fun S => (#S : ℝ))
    (fun S _ => by positivity) h1 (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul] at h3
  rw [h2] at h3
  calc 3 ^ (-(totalInf f / var f)) * var f
      ≤ (∑ S : Finset (Fin n) with S ≠ ∅, coeff f S ^ 2 / var f * 3 ^ (-(#S : ℝ))) * var f := by
        gcongr
    _ = _ := by
        rw [sum_mul]
        exact sum_congr rfl fun S _ => by field_simp

/-- Step 2: each nonempty set contains an element. -/
lemma weight_le_sqrt {f : Cube (Fin n) → ℝ} (hf : YesNo f) {M : ℝ} (hM : ∀ i, inf i f ≤ M) :
    ∑ S : Finset (Fin n) with S ≠ ∅, 3 ^ (-(#S : ℝ)) * coeff f S ^ 2 ≤ √M * totalInf f := by
  calc ∑ S : Finset (Fin n) with S ≠ ∅, 3 ^ (-(#S : ℝ)) * coeff f S ^ 2
      ≤ ∑ i, ∑ S with i ∈ S, 3 ^ (-(#S : ℝ)) * coeff f S ^ 2 := by
        simp only [sum_filter]
        rw [sum_comm]
        refine sum_le_sum fun S _ => ?_
        have h0 : 0 ≤ (3 : ℝ) ^ (-(#S : ℝ)) * coeff f S ^ 2 := by positivity
        have h1 : ∀ i ∈ univ, (0 : ℝ)
            ≤ if i ∈ S then (3 : ℝ) ^ (-(#S : ℝ)) * coeff f S ^ 2 else 0 := fun i _ => by
          split_ifs
          exacts [h0, le_rfl]
        split_ifs with h
        · obtain ⟨i, hi⟩ := ne_empty_iff_nonempty.1 h
          have := single_le_sum h1 (mem_univ i)
          simpa only [hi, ite_true] using this
        · exact sum_nonneg h1
    _ ≤ ∑ i, inf i f ^ (3 / 2 : ℝ) :=
        sum_le_sum fun i _ => (SmallInfluences.smallInfluences n f hf i).1
    _ ≤ ∑ i, √M * inf i f := by
        refine sum_le_sum fun i _ => ?_
        have h0 := inf_nonneg i f
        rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
          Real.rpow_add_of_nonneg h0 (by norm_num) (by norm_num), Real.rpow_one,
          ← Real.sqrt_eq_rpow]
        gcongr
        exact hM i
    _ = _ := by rw [← mul_sum, totalInf]

/-- `K < 3^K`, by the tangent of the exponential function. -/
lemma lt_three_rpow {K : ℝ} (hK : 0 < K) : K < 3 ^ K := by
  calc K < Real.exp K := by linarith [Real.add_one_le_exp K]
    _ = Real.exp 1 ^ K := by rw [← Real.exp_mul, one_mul]
    _ ≤ 3 ^ K := by
        gcongr
        linarith [Real.exp_one_lt_d9]

/-- Step 3: `M ≥ 81^(-K)`. -/
lemma largest_influence {V M K I : ℝ} (hV : 0 < V) (hK : 1 ≤ K) (hI : I = K * V) (hM : 0 ≤ M)
    (h : 3 ^ (-K) * V ≤ √M * I) : (81 : ℝ) ^ (-K) ≤ M := by
  have hK0 : 0 < K := by linarith
  have h1 : 3 ^ (-K) ≤ √M * K := by
    rw [hI, ← mul_assoc] at h
    exact le_of_mul_le_mul_right h hV
  have h2 : (9 : ℝ) ^ (-K) ≤ √M := by
    calc (9 : ℝ) ^ (-K) = 3 ^ (-K) / 3 ^ K := by
          rw [show (9 : ℝ) = 3 * 3 by norm_num, Real.mul_rpow (by norm_num) (by norm_num),
            Real.rpow_neg (by norm_num) K, div_eq_mul_inv]
      _ ≤ 3 ^ (-K) / K := by
          gcongr
          exact (lt_three_rpow hK0).le
      _ ≤ √M := (div_le_iff₀ hK0).2 h1
  calc (81 : ℝ) ^ (-K) = 9 ^ (-K) * 9 ^ (-K) := by
        rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
    _ ≤ √M * √M := by gcongr
    _ = M := Real.mul_self_sqrt hM

/-- `ln 81 < 9/2`, since `e^9 > 2.7^9 > 81²`. -/
lemma log_81 : Real.log 81 < 9 / 2 := by
  have h : ((81 : ℝ) ^ 2) < Real.exp 9 := by
    calc ((81 : ℝ) ^ 2) < 2.7 ^ 9 := by norm_num
      _ ≤ Real.exp 1 ^ 9 := by
          gcongr
          linarith [Real.exp_one_gt_d9]
      _ = Real.exp 9 := by rw [← Real.exp_natCast_mul]; norm_num
  have h1 := Real.log_lt_log (by norm_num) h
  rw [Real.log_exp, Real.log_pow] at h1
  push_cast at h1
  linarith

/-- Step 4: the two cases. -/
lemma two_cases {n : ℕ} (hn : 1 ≤ n) {V M K : ℝ} (hV1 : V ≤ 1) (hV : 0 < V) (hK : 1 ≤ K)
    (hmean : K * V / n ≤ M) (h3 : (81 : ℝ) ^ (-K) ≤ M) :
    Real.log n / (9 * n) * V ≤ M := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rcases le_or_gt (1 / 9 * Real.log n) K with h | h
  · calc Real.log n / (9 * n) * V = 1 / 9 * Real.log n * V / n := by field_simp
      _ ≤ K * V / n := by gcongr
      _ ≤ M := hmean
  · have hs : √(n : ℝ) = Real.exp (Real.log n / 2) := by
      rw [Real.exp_half, Real.exp_log hn0]
    have hs0 : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
    have h4 : 1 / √(n : ℝ) ≤ M := by
      calc 1 / √(n : ℝ) = Real.exp (-(Real.log n / 2)) := by rw [hs, Real.exp_neg, one_div]
        _ ≤ Real.exp (Real.log 81 * -K) := by
            gcongr
            have : Real.log 81 * K ≤ 9 / 2 * K := by
              gcongr
              exact log_81.le
            linarith
        _ = 81 ^ (-K) := (Real.rpow_def_of_pos (by norm_num) _).symm
        _ ≤ M := h3
    -- `ln n ≤ 2 √n`
    have h5 : Real.log n ≤ 2 * √(n : ℝ) := by
      have := Real.add_one_le_exp (Real.log n / 2)
      rw [← hs] at this
      linarith
    have h6 : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt hn0.le
    calc Real.log n / (9 * n) * V ≤ 2 * √(n : ℝ) / (9 * n) * 1 := by gcongr
      _ = 2 / 9 * (1 / √(n : ℝ)) := by
          field_simp
          linarith
      _ ≤ 1 / √(n : ℝ) := by
          have : 0 < 1 / √(n : ℝ) := by positivity
          linarith
      _ ≤ M := h4

/-- Certifies `comb.boolean.kkl.proof`: some coordinate has an influence of at least
`(ln n / (9n)) Var(f)`. -/
theorem kahnKalaiLinial (n : ℕ) (hn : 1 ≤ n) (f : Cube (Fin n) → ℝ) (hf : YesNo f) :
    ∃ i, inf i f ≥ Real.log n / (9 * n) * var f := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  -- the largest of the influences
  obtain ⟨m, hm⟩ := Finite.exists_max (fun i => inf i f)
  refine ⟨m, ?_⟩
  change _ ≤ _
  rcases (var_nonneg f).eq_or_lt with h0 | hV
  · rw [← h0, mul_zero]
    exact inf_nonneg m f
  have hK : 1 ≤ totalInf f / var f := (one_le_div hV).2 (var_le_totalInf f)
  have hI : totalInf f = totalInf f / var f * var f := (div_mul_cancel₀ _ hV.ne').symm
  have h3 := largest_influence hV hK hI (inf_nonneg m f)
    ((small_sets_carry_weight f hV).trans (weight_le_sqrt hf hm))
  have hV1 : var f ≤ 1 := by
    rw [var, hf.mean_sq]
    linarith [sq_nonneg (mean f)]
  refine two_cases hn hV1 hV hK ?_ h3
  -- the largest influence is at least the mean of all influences
  rw [← hI, div_le_iff₀ (by exact_mod_cast hn)]
  calc totalInf f ≤ ∑ _i : Fin n, inf m f := sum_le_sum fun i _ => hm i
    _ = inf m f * n := by simp [mul_comm]

end Arche.Lessons.YesNoFunctions.Kkl

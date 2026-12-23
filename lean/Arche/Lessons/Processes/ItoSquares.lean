import Arche.Lessons.Processes.ItoProcesses
import Arche.Lessons.Brownian.Quadratic
import Mathlib.Analysis.Calculus.Taylor

/-!
Steps 1 and 3 of `prob.processes.ito-formula.proof`: Taylor's formula on the intervals of the
partition of `[0, T]` into `n + 1` equal parts, and the sum of the squares of the steps.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace Arche.Lessons.Processes.ItoSquares
open Brownian.Shared Brownian.StoppingTimes SimpleIntegral ItoExtension ItoProcesses

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {f : ℝ → ℝ}

/-! ### Step 1: Taylor's formula -/

theorem taylor (hf : ContDiff ℝ 2 f) (a b : ℝ) : ∃ s ∈ Icc (0 : ℝ) 1,
    f b - f a = deriv f a * (b - a) + 1 / 2 * deriv (deriv f) (a + s * (b - a)) * (b - a) ^ 2 := by
  rcases eq_or_ne a b with rfl | hab
  · exact ⟨0, by simp, by simp⟩
  obtain ⟨x, hx, e⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) hab
    (hf.contDiffOn (s := uIcc a b))
  have hx := uIoo_subset_uIcc_self hx
  rw [← segment_eq_uIcc, segment_eq_image'] at hx
  obtain ⟨s, hs, rfl⟩ := hx
  refine ⟨s, hs, ?_⟩
  have d : derivWithin f (uIcc a b) a = deriv f a :=
    ((hf.differentiable two_ne_zero) a).derivWithin (uniqueDiffOn_uIcc hab a left_mem_uIcc)
  rw [show (1 : ℕ) = 0 + 1 from rfl, taylorWithinEval_succ, taylor_within_zero_eval,
    iteratedDerivWithin_one, d, iteratedDeriv_succ, iteratedDeriv_one] at e
  simp only [smul_eq_mul, Nat.factorial, Nat.cast_one, Nat.cast_zero] at e
  push_cast at e
  linear_combination e

/-- The largest value of `|g(x) - g(a)|` for `x` between `a` and `a + d`. -/
noncomputable def osc (g : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  sSup ((fun s => |g (p.1 + s * p.2) - g p.1|) '' Icc (0 : ℝ) 1)

theorem continuous_osc {g : ℝ → ℝ} (hg : Continuous g) : Continuous (osc g) := by
  have c : Continuous fun q : (ℝ × ℝ) × ℝ => |g (q.1.1 + q.2 * q.1.2) - g q.1.1| := by fun_prop
  exact (isCompact_Icc (a := (0 : ℝ)) (b := 1)).continuous_sSup
    (f := fun (p : ℝ × ℝ) (s : ℝ) => |g (p.1 + s * p.2) - g p.1|) c

theorem le_osc {g : ℝ → ℝ} (hg : Continuous g) (a d : ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    |g (a + s * d) - g a| ≤ osc g (a, d) :=
  le_csSup (isCompact_Icc.image (by fun_prop)).bddAbove ⟨s, hs, rfl⟩

theorem osc_zero (g : ℝ → ℝ) (a : ℝ) : osc g (a, 0) = 0 := by simp [osc]

theorem osc_nonneg {g : ℝ → ℝ} (hg : Continuous g) (a d : ℝ) : 0 ≤ osc g (a, d) :=
  (abs_nonneg _).trans (le_osc hg a d (s := 0) (by simp))

/-- The step `Δ_i`. -/
noncomputable def step (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (n i : ℕ) (ω : Ω) : ℝ :=
  B (node T n (i + 1)) ω - B (node T n i) ω

/-- `ω_n`: the largest of these values over all intervals. -/
noncomputable def modulus (g : ℝ → ℝ) (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
    fun i => osc g (B (node T n i) ω, step B T n i ω)

theorem node_last (T : ℝ≥0) (n : ℕ) : node T n (n + 1) = T := by
  simp only [node, Nat.cast_add, Nat.cast_one]
  rw [mul_div_assoc, mul_div_cancel₀ _ (by positivity)]

/-- `|R_n| ≤ ½ ω_n ∑ Δ_i²`. -/
theorem remainder (h : IsBrownian B P) (hf : ContDiff ℝ 2 f) (T : ℝ≥0) (n : ℕ) (ω : Ω) :
    |f (B T ω) - f 0 - ∑ i ∈ Finset.range (n + 1), deriv f (B (node T n i) ω) * step B T n i ω -
      1 / 2 * ∑ i ∈ Finset.range (n + 1),
        deriv (deriv f) (B (node T n i) ω) * step B T n i ω ^ 2| ≤
      1 / 2 * (modulus (deriv (deriv f)) B T n ω * ∑ i ∈ Finset.range (n + 1),
        step B T n i ω ^ 2) := by
  have c : Continuous (deriv (deriv f)) := by
    have := hf.continuous_iteratedDeriv 2 le_rfl
    rwa [iteratedDeriv_succ, iteratedDeriv_one] at this
  choose s hs e using fun i => taylor hf (B (node T n i) ω) (B (node T n (i + 1)) ω)
  have tel : f (B T ω) - f 0 = ∑ i ∈ Finset.range (n + 1),
      (f (B (node T n (i + 1)) ω) - f (B (node T n i) ω)) := by
    rw [Finset.sum_range_sub (fun i => f (B (node T n i) ω)), node_last]
    simp [node, h.zero]
  rw [tel, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← mul_assoc,
    Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  have e' : f (B (node T n (i + 1)) ω) - f (B (node T n i) ω) -
      deriv f (B (node T n i) ω) * step B T n i ω -
        1 / 2 * (deriv (deriv f) (B (node T n i) ω) * step B T n i ω ^ 2) =
      1 / 2 * (deriv (deriv f) (B (node T n i) ω + s i * step B T n i ω) -
        deriv (deriv f) (B (node T n i) ω)) * step B T n i ω ^ 2 := by
    rw [e i]; simp only [step]; ring
  rw [e', abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_nonneg (sq_nonneg (step B T n i ω))]
  gcongr
  exact (le_osc c _ _ (hs i)).trans (Finset.le_sup' (f := fun i => osc (deriv (deriv f))
    (B (node T n i) ω, step B T n i ω)) hi)

/-! ### Step 3: the squares of the steps -/

theorem step_law (h : IsBrownian B P) (T : ℝ≥0) (n i : ℕ) :
    P.map (step B T n i) = gaussianReal 0 (T / (n + 1)) := by
  have hle : node T n i ≤ node T n (i + 1) := by rw [node_succ]; exact le_self_add
  have := h.law_increment hle
  rw [node_succ, add_tsub_cancel_left] at this
  rw [← this, ← node_succ]; rfl

/-- `∑ g(b_i) (Δ_i² - T/n) → 0` in `L²` for bounded continuous `g`. -/
theorem squares (h : IsBrownian B P) {g : ℝ → ℝ} (hg : Continuous g) {C : ℝ}
    (hC : ∀ x, |g x| ≤ C) (T : ℝ≥0) :
    Tendsto (fun n => eLpNorm (fun ω => ∑ i ∈ Finset.range (n + 1),
      g (B (node T n i) ω) * (step B T n i ω ^ 2 - T / (n + 1))) 2 P) atTop (𝓝 0) := by
  have := h.isProbabilityMeasure
  have C0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have ms (n i) : Measurable (step B T n i) := (h.measurable _).sub (h.measurable _)
  have mb (n i) : Measurable fun ω => g (B (node T n i) ω) := hg.measurable.comp (h.measurable _)
  have hle (n i) : node T n i ≤ node T n (i + 1) := by rw [node_succ]; exact le_self_add
  -- the variable `Δ_i² - T/n` has the mean `0` and the variance `2T²/n²`
  have q (n i : ℕ) : MemLp (fun ω => step B T n i ω ^ 2 - (T : ℝ) / (n + 1)) 2 P ∧
      ∫ ω, (step B T n i ω ^ 2 - (T : ℝ) / (n + 1)) ∂P = 0 ∧
      ∫ ω, (step B T n i ω ^ 2 - (T : ℝ) / (n + 1)) ^ 2 ∂P = 2 * ((T : ℝ) / (n + 1)) ^ 2 := by
    obtain ⟨a, b, c⟩ := Brownian.Quadratic.variance_square (ms n i) (step_law h T n i)
    push_cast at b c
    refine ⟨a.sub (memLp_const _), ?_, ?_⟩
    · rw [integral_sub (a.integrable one_le_two) (integrable_const _), b]; simp
    · rw [← c, variance_eq_integral a.aestronglyMeasurable.aemeasurable, b]
  have ml (n i) : MemLp (fun ω => g (B (node T n i) ω) *
      (step B T n i ω ^ 2 - (T : ℝ) / (n + 1))) 2 P := by
    refine (q n i).1.of_le_mul (c := C)
      ((mb n i).mul (((ms n i).pow_const 2).sub_const _)).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
  -- it is independent of `F_{t_i}`, so the terms are orthogonal
  have orth (n i j : ℕ) (hij : i < j) : ∫ ω, g (B (node T n i) ω) *
      (step B T n i ω ^ 2 - (T : ℝ) / (n + 1)) * (g (B (node T n j) ω) *
        (step B T n j ω ^ 2 - (T : ℝ) / (n + 1))) ∂P = 0 := by
    have mono (k l : ℕ) (hkl : k ≤ l) : node T n k ≤ node T n l := by unfold node; gcongr
    have m1 : Measurable[known B P (node T n j)] fun ω => g (B (node T n i) ω) *
        (step B T n i ω ^ 2 - (T : ℝ) / (n + 1)) * g (B (node T n j) ω) :=
      ((hg.measurable.comp (measurable_known (mono _ _ hij.le))).mul
        ((((measurable_known (mono _ _ hij)).sub (measurable_known (mono _ _ hij.le))).pow_const
          2).sub_const _)).mul (hg.measurable.comp (measurable_known le_rfl))
    have ind := (indep_increment h (hle n j) m1).comp (φ := id)
      (ψ := fun x : ℝ => x ^ 2 - (T : ℝ) / (n + 1)) measurable_id (by fun_prop)
    have e := ind.integral_fun_mul_eq_mul_integral
      (m1.mono (known_le h _) le_rfl).aestronglyMeasurable
      (((ms n j).pow_const 2).sub_const _).aestronglyMeasurable
    have z : ∫ ω, ((fun x : ℝ => x ^ 2 - (T : ℝ) / (n + 1)) ∘
        fun ω => B (node T n (j + 1)) ω - B (node T n j) ω) ω ∂P = 0 := (q n j).2.1
    rw [z, mul_zero] at e
    rw [← e]
    exact integral_congr_ae (ae_of_all _ fun ω => by
      simp only [Function.comp_apply, id, step]; ring)
  refine Brownian.Gaussian.tendsto_eLpNorm (fun n => Finset.aemeasurable_fun_sum _ fun i _ =>
    (ml n i).aestronglyMeasurable.aemeasurable) ?_
  have bound (n : ℕ) : ∫⁻ ω, ENNReal.ofReal ((∑ i ∈ Finset.range (n + 1), g (B (node T n i) ω) *
      (step B T n i ω ^ 2 - T / (n + 1))) ^ 2) ∂P ≤
        ENNReal.ofReal (2 * C ^ 2 * T ^ 2 * (1 / (n + 1))) := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      (memLp_finsetSum _ fun i _ => ml n i).integrable_sq (ae_of_all _ fun _ => sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    simp_rw [Finset.sum_range]
    rw [orthogonal_sum (fun i : Fin (n + 1) => ml n i) fun i j hij => ?_]
    · have b (i : Fin (n + 1)) : ∫ ω, (g (B (node T n i) ω) *
          (step B T n i ω ^ 2 - (T : ℝ) / (n + 1))) ^ 2 ∂P ≤ C ^ 2 * (2 * ((T : ℝ) / (n + 1)) ^ 2) := by
        rw [← (q n i).2.2, ← integral_const_mul]
        refine integral_mono (ml n i).integrable_sq ((q n i).1.integrable_sq.const_mul _) fun ω => ?_
        simp only [mul_pow]
        exact mul_le_mul_of_nonneg_right (sq_le_sq' (abs_le.1 (hC _)).1 (abs_le.1 (hC _)).2)
          (sq_nonneg _)
      refine (Finset.sum_le_sum fun i _ => b i).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      field_simp
    · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hij | hij
      · exact orth n i j hij
      · rw [← orth n j i hij]
        exact integral_congr_ae (ae_of_all _ fun ω => mul_comm _ _)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le) bound
  have := ENNReal.tendsto_ofReal
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 * C ^ 2 * (T : ℝ) ^ 2))
  simpa using this

end Arche.Lessons.Processes.ItoSquares

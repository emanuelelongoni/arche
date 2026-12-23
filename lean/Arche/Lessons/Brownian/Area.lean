import Arche.Lessons.Brownian.Shared
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The area under a Brownian path: `x.prob.brownian.area.solution`. -/

open MeasureTheory ProbabilityTheory Filter Topology Set Matrix
open scoped ENNReal NNReal Interval

namespace Arche.Lessons.Brownian.Area
open GaussianVectors Gaussian Shared

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- `A = ∫₀¹ B_t dt`. -/
noncomputable def area (B : ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ := ∫ t in (0 : ℝ)..1, B t.toNNReal ω

/-- `A_n = (1/n) ∑ B_{j/n}`, the sum over `j = 1, …, n`; here `n + 1` stands for `n`. -/
noncomputable def approx (B : ℝ≥0 → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  1 / (n + 1) * ∑ j ∈ Finset.range (n + 1), B ((j + 1) / (n + 1)) ω

/-- Length on the interval `(0,1]`. -/
noncomputable abbrev unit : Measure ℝ := volume.restrict (Ioc 0 1)

instance : IsProbabilityMeasure unit := ⟨by simp⟩

omit [MeasurableSpace Ω] in
theorem area_eq (ω : Ω) : area B ω = ∫ t, B t.toNNReal ω ∂unit :=
  intervalIntegral.integral_of_le zero_le_one

/-! ### The sums `A_n` as integrals of step functions -/

/-- The next multiple of `1/n` to the right of `t`. -/
noncomputable def next (n : ℕ) (t : ℝ) : ℝ≥0 := (⌈((n : ℝ) + 1) * t⌉₊ : ℝ≥0) / (n + 1)

theorem next_near (n : ℕ) {t : ℝ} (ht : 0 < t) :
    t ≤ next n t ∧ (next n t : ℝ) ≤ t + 1 / (n + 1) := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have h1 := Nat.le_ceil (((n : ℝ) + 1) * t)
  have h2 := Nat.ceil_lt_add_one (a := ((n : ℝ) + 1) * t) (by positivity)
  have h3 : (t + 1 / ((n : ℝ) + 1)) * (n + 1) = (n + 1) * t + 1 := by field_simp
  simp only [next]
  push_cast
  constructor
  · rw [le_div_iff₀ hn]; linarith
  · rw [div_le_iff₀ hn, h3]; exact h2.le

theorem measurable_next (n : ℕ) : Measurable (next n) :=
  (measurable_from_top (f := fun k : ℕ => (k : ℝ≥0) / (n + 1))).comp
    (Nat.measurable_ceil.comp (measurable_const_mul _))

omit [MeasurableSpace Ω] in
theorem approx_eq (n : ℕ) (ω : Ω) : approx B n ω = ∫ t, B (next n t) ω ∂unit := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have piece (j : ℕ) : ∀ t ∈ Ι ((j : ℝ) / (n + 1)) ((j + 1 : ℕ) / (n + 1)),
      B (next n t) ω = B ((j + 1) / (n + 1)) ω := by
    intro t ht
    rw [uIoc_of_le (by gcongr; simp), mem_Ioc, div_lt_iff₀ hn, le_div_iff₀ hn] at ht
    have : ⌈((n : ℝ) + 1) * t⌉₊ = j + 1 := by
      rw [Nat.ceil_eq_iff (by simp)]
      constructor
      · simpa [mul_comm] using ht.1
      · rw [mul_comm]; exact ht.2
    rw [next, this]; push_cast; rfl
  have hint (j : ℕ) (_ : j < n + 1) : IntervalIntegrable (fun t => B (next n t) ω) volume
      ((j : ℝ) / (n + 1)) ((j + 1 : ℕ) / (n + 1)) :=
    (intervalIntegrable_const (c := B ((j + 1) / (n + 1)) ω)).congr fun t ht => (piece j t ht).symm
  have := intervalIntegral.sum_integral_adjacent_intervals hint
  rw [← intervalIntegral.integral_of_le zero_le_one]
  rw [Nat.cast_zero, zero_div, show ((n + 1 : ℕ) : ℝ) / (n + 1) = 1 by
    push_cast; exact div_self hn.ne'] at this
  rw [← this, approx, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [intervalIntegral.integral_congr_ae (g := fun _ => B ((j + 1) / (n + 1)) ω)
    (ae_of_all _ (piece j)), intervalIntegral.integral_const, smul_eq_mul]
  congr 1
  push_cast
  ring

/-! ### Measurability in both variables -/

theorem measurable_step (h : IsBrownian B P) (n : ℕ) :
    Measurable fun p : Ω × ℝ => B (next n p.2) p.1 := by
  have h1 : Measurable fun p : Ω × ℕ => B ((p.2 : ℝ≥0) / (n + 1)) p.1 :=
    measurable_from_prod_countable_left fun k : ℕ => h.measurable ((k : ℝ≥0) / (n + 1))
  exact h1.comp (measurable_fst.prodMk
    (Nat.measurable_ceil.comp ((measurable_const_mul _).comp measurable_snd)))

theorem tendsto_next {t : ℝ} (ht : 0 < t) : Tendsto (fun n => next n t) atTop (𝓝 t.toNNReal) := by
  rw [← NNReal.tendsto_coe, Real.coe_toNNReal t ht.le]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun n => (next_near n ht).1) fun n => (next_near n ht).2
  simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add t

theorem jointly (h : IsBrownian B P) :
    AEStronglyMeasurable (fun p : Ω × ℝ => B p.2.toNNReal p.1) (P.prod unit) := by
  have := h.isProbabilityMeasure
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => (measurable_step h n).aestronglyMeasurable) ?_
  have h1 : ∀ᵐ p ∂P.prod unit, Continuous fun t => B t p.1 :=
    Measure.quasiMeasurePreserving_fst.ae h.continuous
  have h2 : ∀ᵐ p ∂P.prod unit, 0 < p.2 := Measure.quasiMeasurePreserving_snd.ae
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => ht.1)
  filter_upwards [h1, h2] with p hp1 hp2
  exact (hp1.tendsto _).comp (tendsto_next hp2)

theorem aemeasurable_area (h : IsBrownian B P) : AEMeasurable (area B) P := by
  rw [show area B = fun ω => ∫ t, B t.toNNReal ω ∂unit from funext area_eq]
  exact (jointly h).integral_prod_right'.aemeasurable

/-! ### Step 1: `(A, B_1)` is Gaussian -/

/-- `E|A_n - A|² ≤ 1/n`. -/
theorem mean_square (h : IsBrownian B P) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal ((approx B n ω - area B ω) ^ 2) ∂P ≤ ENNReal.ofReal (1 / (n + 1)) := by
  have := h.isProbabilityMeasure
  have pointwise : ∀ᵐ ω ∂P, ENNReal.ofReal ((approx B n ω - area B ω) ^ 2) ≤
      ∫⁻ t, ENNReal.ofReal ((B (next n t) ω - B t.toNNReal ω) ^ 2) ∂unit := by
    filter_upwards [h.continuous] with ω hω
    -- The path is bounded on `[0,2]`.
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := 2)).exists_bound_of_continuousOn
      hω.continuousOn
    have m1 : Measurable fun t => B (next n t) ω := hω.measurable.comp (measurable_next n)
    have m2 : Measurable fun t : ℝ => B t.toNNReal ω := hω.measurable.comp measurable_real_toNNReal
    have l1 : MemLp (fun t => B (next n t) ω) 2 unit :=
      MemLp.of_bound m1.aestronglyMeasurable C ((ae_restrict_mem measurableSet_Ioc).mono
        fun t ht => hC _ ⟨zero_le, by
          have h1 := (next_near n ht.1).2
          have h2 : (1 : ℝ) / (n + 1) ≤ 1 := div_le_one_of_le₀ (by simp) (by positivity)
          have : (next n t : ℝ) ≤ 2 := by linarith [ht.2]
          exact_mod_cast this⟩)
    have l2 : MemLp (fun t : ℝ => B t.toNNReal ω) 2 unit :=
      MemLp.of_bound m2.aestronglyMeasurable C ((ae_restrict_mem measurableSet_Ioc).mono
        fun t ht => hC _ ⟨zero_le, Real.toNNReal_le_iff_le_coe.2 (by
          push_cast; linarith [ht.2])⟩)
    have l3 : MemLp (fun t : ℝ => B (next n t) ω - B t.toNNReal ω) 2 unit := l1.sub l2
    rw [approx_eq, area_eq, ← integral_sub (l1.integrable (by simp)) (l2.integrable (by simp)),
      ← ofReal_integral_eq_lintegral_ofReal l3.integrable_sq (ae_of_all _ fun _ => sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := variance_nonneg (fun t : ℝ => B (next n t) ω - B t.toNNReal ω) unit
    rw [variance_eq_sub l3] at this
    exact sub_nonneg.1 this
  calc _ ≤ ∫⁻ ω, ∫⁻ t, ENNReal.ofReal ((B (next n t) ω - B t.toNNReal ω) ^ 2) ∂unit ∂P :=
        lintegral_mono_ae pointwise
    _ = ∫⁻ t, ∫⁻ ω, ENNReal.ofReal ((B (next n t) ω - B t.toNNReal ω) ^ 2) ∂P ∂unit :=
        lintegral_lintegral_swap ((((measurable_step h n).aemeasurable.sub
          (jointly h).aemeasurable).pow_const 2).ennreal_ofReal)
    _ ≤ ∫⁻ _, ENNReal.ofReal (1 / (n + 1)) ∂unit := by
        refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => ?_)
        have l : MemLp (fun ω => B (next n t) ω - B t.toNNReal ω) 2 P :=
          (h.memLp (next n t)).sub (h.memLp t.toNNReal)
        rw [← ofReal_integral_eq_lintegral_ofReal l.integrable_sq (ae_of_all _ fun _ => sq_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ((h.square_increment _ _).trans_le ?_)
        obtain ⟨h1, h2⟩ := next_near n ht.1
        rw [Real.coe_toNNReal t ht.1.le, abs_of_nonneg (sub_nonneg.2 h1)]
        linarith
    _ = _ := by simp

theorem gaussian_approx (h : IsBrownian B P) (n : ℕ) :
    IsGaussianVector (fun ω => ![approx B n ω, B 1 ω]) P := by
  have g := h.gaussianVector (Sum.elim (fun j : Fin (n + 1) => ((j : ℝ≥0) + 1) / (n + 1))
    fun _ : Unit => 1)
  refine (g.mulVec (of ![Sum.elim (fun _ => 1 / ((n : ℝ) + 1)) fun _ => 0,
    Sum.elim (fun _ => 0) fun _ => 1])).congr (ae_of_all _ fun ω => ?_)
  ext i
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, approx, Finset.mul_sum, Finset.sum_range]
  · simp [Matrix.mulVec, dotProduct]

theorem memLp_approx (h : IsBrownian B P) (n : ℕ) : MemLp (approx B n) 2 P :=
  (gaussian_approx h n).memLp 0

theorem limit_area (h : IsBrownian B P) :
    Tendsto (fun n => eLpNorm (approx B n - area B) 2 P) atTop (𝓝 0) := by
  refine tendsto_eLpNorm (fun n => (memLp_approx h n).aestronglyMeasurable.aemeasurable.sub
    (aemeasurable_area h)) ?_
  have lim : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim (fun _ => zero_le)
    (mean_square h)

theorem memLp_area (h : IsBrownian B P) : MemLp (area B) 2 P :=
  memLp_of_limit (memLp_approx h) (limit_area h)

/-- Step 1: the vector `(A, B_1)` is Gaussian. -/
theorem gaussian_area (h : IsBrownian B P) :
    IsGaussianVector (fun ω => ![area B ω, B 1 ω]) P := by
  refine limit_coords (gaussian_approx h) (aemeasurable_pi_iff.2 fun i => ?_) fun i => ?_
  · fin_cases i
    · exact aemeasurable_area h
    · exact (h.measurable 1).aemeasurable
  · fin_cases i
    · exact limit_area h
    · simp

/-! ### Step 2: the numbers -/

theorem memLp_path (h : IsBrownian B P) :
    MemLp (fun p : Ω × ℝ => B p.2.toNNReal p.1) 2 (P.prod unit) := by
  have := h.isProbabilityMeasure
  have m : AEStronglyMeasurable (fun p : Ω × ℝ => B p.2.toNNReal p.1 ^ 2) (P.prod unit) :=
    (jointly h).pow 2
  rw [memLp_two_iff_integrable_sq (jointly h), integrable_prod_iff' m]
  refine ⟨ae_of_all _ fun t => (h.memLp t.toNNReal).integrable_sq, ?_⟩
  have e (t : ℝ) : ∫ ω, ‖B t.toNNReal ω ^ 2‖ ∂P = t.toNNReal := by
    rw [← h.square]
    exact integral_congr_ae (ae_of_all _ fun ω => by simp [sq])
  simp_rw [e]
  refine (integrable_const (1 : ℝ)).mono' (by fun_prop)
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => ?_)
  rw [Real.norm_of_nonneg (NNReal.coe_nonneg _), Real.coe_toNNReal t ht.1.le]
  exact ht.2

/-- `E(X A) = ∫₀¹ E(X B_t) dt`. -/
theorem exchange (h : IsBrownian B P) {X : Ω → ℝ} (hX : MemLp X 2 P) :
    ∫ ω, X ω * area B ω ∂P = ∫ t, ∫ ω, X ω * B t.toNNReal ω ∂P ∂unit := by
  have := h.isProbabilityMeasure
  have hX' : MemLp (fun p : Ω × ℝ => X p.1) 2 (P.prod unit) :=
    hX.comp_measurePreserving measurePreserving_fst
  have hi : Integrable (fun p : Ω × ℝ => X p.1 * B p.2.toNNReal p.1) (P.prod unit) :=
    hX'.integrable_mul (memLp_path h)
  simp_rw [area_eq, ← integral_const_mul]
  exact integral_integral_swap hi

theorem cross (h : IsBrownian B P) {s : ℝ≥0} (hs : s ≤ 1) :
    ∫ ω, B s ω * area B ω ∂P = s - (s : ℝ) ^ 2 / 2 := by
  have hs' : (s : ℝ) ≤ 1 := by exact_mod_cast hs
  rw [exchange h (h.memLp s), ← intervalIntegral.integral_of_le zero_le_one]
  simp_rw [h.covariance]
  have c : Continuous fun t : ℝ => ((min s t.toNNReal : ℝ≥0) : ℝ) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := (s : ℝ))
    (c.intervalIntegrable _ _) (c.intervalIntegrable _ _)]
  have e1 : ∫ t in (0 : ℝ)..s, ((min s t.toNNReal : ℝ≥0) : ℝ) = ∫ t in (0 : ℝ)..s, t := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le s.coe_nonneg] at ht
    rw [min_eq_right (Real.toNNReal_le_iff_le_coe.2 ht.2), Real.coe_toNNReal t ht.1]
  have e2 : ∫ t in (s : ℝ)..1, ((min s t.toNNReal : ℝ≥0) : ℝ) = ∫ t in (s : ℝ)..1, (s : ℝ) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hs'] at ht
    rw [min_eq_left (NNReal.le_toNNReal_of_coe_le ht.1)]
  rw [e1, e2, integral_id, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- `E(A B_1) = 1/2`. -/
theorem area_end (h : IsBrownian B P) : ∫ ω, area B ω * B 1 ω ∂P = 1 / 2 := by
  simp_rw [mul_comm (area B _)]
  rw [cross h le_rfl]
  norm_num

/-- `E(A²) = 1/3`. -/
theorem area_square (h : IsBrownian B P) : ∫ ω, area B ω * area B ω ∂P = 1 / 3 := by
  rw [exchange h (memLp_area h)]
  have e : ∫ t, ∫ ω, area B ω * B t.toNNReal ω ∂P ∂unit = ∫ t, (t - t ^ 2 / 2) ∂unit := by
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    simp_rw [mul_comm (area B _)]
    rw [cross h (Real.toNNReal_le_one.2 ht.2), Real.coe_toNNReal t ht.1.le]
  rw [e, ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_div, integral_pow, integral_id]
  norm_num

/-- `x.prob.brownian.area.solution`: `A` is a random variable, normally distributed with mean `0` and
variance `1/3`, and `A - c B_1` is independent of `B_1` exactly for `c = 1/2`. -/
theorem solution (h : IsBrownian B P) :
    MemLp (fun ω => ∫ t in (0 : ℝ)..1, B t.toNNReal ω) 2 P ∧
    P.map (fun ω => ∫ t in (0 : ℝ)..1, B t.toNNReal ω) = gaussianReal 0 (1 / 3) ∧
    ∀ c : ℝ, IndepFun (fun ω => (∫ t in (0 : ℝ)..1, B t.toNNReal ω) - c * B 1 ω) (B 1) P ↔
      c = 1 / 2 := by
  have := h.isProbabilityMeasure
  have lA := memLp_area h
  have l1 := h.memLp 1
  refine ⟨lA, law_coord (gaussian_area h) 0 (1 / 3) ?_, fun c => ?_⟩
  · simpa using area_square h
  change IndepFun (fun ω => area B ω - c * B 1 ω) (B 1) P ↔ _
  have lc : MemLp (fun ω => area B ω - c * B 1 ω) 2 P := lA.sub (l1.const_mul c)
  -- `E((A - c B_1) B_1) = 1/2 - c`.
  have key : ∫ ω, (area B ω - c * B 1 ω) * B 1 ω ∂P = 1 / 2 - c := by
    have i1 : Integrable (fun ω => area B ω * B 1 ω) P := lA.integrable_mul l1
    have i2 : Integrable (fun ω => c * (B 1 ω * B 1 ω)) P := (l1.integrable_mul l1).const_mul c
    have : ∫ ω, (area B ω - c * B 1 ω) * B 1 ω ∂P =
        ∫ ω, area B ω * B 1 ω ∂P - ∫ ω, c * (B 1 ω * B 1 ω) ∂P := by
      rw [← integral_sub i1 i2]
      exact integral_congr_ae (ae_of_all _ fun ω => by simp; ring)
    rw [this, area_end h, integral_const_mul, h.square]
    simp
  constructor
  · intro hi
    have := hi.integral_fun_mul_eq_mul_integral lc.aestronglyMeasurable l1.aestronglyMeasurable
    rw [key, h.mean, mul_zero] at this
    linarith
  · rintro rfl
    have g : IsGaussianVector (fun ω => Sum.elim (fun _ : Unit => area B ω - 1 / 2 * B 1 ω)
        fun _ : Unit => B 1 ω) P := by
      refine ((gaussian_area h).mulVec (of (Sum.elim (fun _ : Unit => ![1, -(1 / 2)])
        fun _ : Unit => ![0, 1]))).congr (ae_of_all _ fun ω => ?_)
      ext i
      rcases i with i | i
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, of_apply, Sum.elim_inl,
          cons_val_zero, cons_val_one]
        ring
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    exact (independent g fun _ _ => by simpa using key).comp
      (measurable_pi_apply ()) (measurable_pi_apply ())

end Arche.Lessons.Brownian.Area

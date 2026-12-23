import Arche.Lessons.Brownian.Shared

/-! No multiple of `√h` bounds all increments: `prob.brownian.false-root.witness`. -/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace Arche.Lessons.Brownian.FalseRoot
open GaussianVectors Gaussian Shared

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- `h = 2⁻ⁿ`. -/
noncomputable def step (n : ℕ) : ℝ≥0 := 1 / 2 ^ n

theorem step_pos (n : ℕ) : 0 < step n := by unfold step; positivity

/-- `p = P(|Z| > C)` is positive for a standard normal `Z`. -/
theorem tail_pos (C : ℝ) : 0 < gaussianReal 0 1 {x | C < |x|} := by
  refine pos_iff_ne_zero.2 fun h0 => ?_
  have h1 := gaussianReal_absolutelyContinuous' 0 one_ne_zero h0
  have : (volume : Measure ℝ) (Ioo |C| (|C| + 1)) ≤ 0 := h1 ▸ measure_mono fun x hx =>
    (le_abs_self C).trans_lt (hx.1.trans_le (le_abs_self x))
  rw [Real.volume_Ioo] at this
  simp at this

/-- The numbers `Z_j` are standard normal, and `|Z_j| ≤ C` for all `j ≤ 2ⁿ` has the probability
`(1 - p)^(2ⁿ)`. -/
theorem all_bounded (h : IsBrownian B P) (C : ℝ) (n : ℕ) :
    P {ω | ∀ j : Fin (2 ^ n), |(B ((j + 1 : ℕ) * step n) ω - B ((j : ℕ) * step n) ω) / √(step n)| ≤ C} =
      (1 - gaussianReal 0 1 {x | C < |x|}) ^ 2 ^ n := by
  have hs : (0 : ℝ) < step n := by exact_mod_cast step_pos n
  have mono {i j : ℕ} (hij : i ≤ j) : i * step n ≤ j * step n := by gcongr
  obtain ⟨ind, law⟩ := h.increments' (fun j : Fin (2 ^ n) => (j : ℕ) * step n)
    (fun j => (j + 1 : ℕ) * step n) (fun j => mono (Nat.le_succ _)) fun i j hij => by
      rcases lt_or_gt_of_ne hij with h | h
      · exact .inl (mono h)
      · exact .inr (mono h)
  have ms : MeasurableSet {x : ℝ | |x| ≤ C} := measurableSet_le (by fun_prop) (by fun_prop)
  have ms' : MeasurableSet {x : ℝ | C < |x|} := measurableSet_lt (by fun_prop) (by fun_prop)
  have mD (j : Fin (2 ^ n)) : Measurable fun ω =>
      B ((j + 1 : ℕ) * step n) ω - B ((j : ℕ) * step n) ω := (h.measurable _).sub (h.measurable _)
  have ind' := ind.comp (fun _ x => x / √(step n)) fun _ => by fun_prop
  have := ind'.measure_inter_preimage_eq_mul Finset.univ (sets := fun _ => {x : ℝ | |x| ≤ C})
    fun _ _ => ms
  have e : {ω | ∀ j : Fin (2 ^ n),
      |(B ((j + 1 : ℕ) * step n) ω - B ((j : ℕ) * step n) ω) / √(step n)| ≤ C} =
      ⋂ j ∈ Finset.univ, ((fun x => x / √(step n)) ∘ fun ω => B (((j : Fin (2 ^ n)) + 1 : ℕ) * step n) ω -
        B ((j : ℕ) * step n) ω) ⁻¹' {x : ℝ | |x| ≤ C} := by
    ext ω; simp
  rw [e, this]
  refine (Finset.prod_eq_pow_card (b := 1 - gaussianReal 0 1 {x | C < |x|}) fun j _ => ?_).trans (by simp)
  have normal : P.map ((fun x => x / √(step n)) ∘ fun ω => B ((j + 1 : ℕ) * step n) ω -
      B ((j : ℕ) * step n) ω) = gaussianReal 0 1 := by
    rw [← Measure.map_map (by fun_prop) (mD j), law, gaussianReal_map_div_const]
    have : ((j + 1 : ℕ) * step n - (j : ℕ) * step n : ℝ≥0) = step n := by
      push_cast; rw [add_mul, one_mul, add_tsub_cancel_left]
    rw [this]
    congr 1
    · simp
    · ext
      simp [Real.sq_sqrt hs.le, hs.ne']
  have mZ : Measurable ((fun x => x / √(step n)) ∘ fun ω => B ((j + 1 : ℕ) * step n) ω -
      B ((j : ℕ) * step n) ω) := (measurable_id.div_const _).comp (mD j)
  rw [← Measure.map_apply mZ ms, normal,
    ← prob_compl_eq_one_sub ms']
  congr 1
  ext x; simp

/-- For each `C`, almost surely the bounds do not hold for all large `n`. -/
theorem not_bounded (h : IsBrownian B P) (C : ℕ) :
    ∀ᵐ ω ∂P, ¬ ∀ᶠ n in atTop, ω ∈ {ω | ∀ j : Fin (2 ^ n),
      |(B ((j + 1 : ℕ) * step n) ω - B ((j : ℕ) * step n) ω) / √(step n)| ≤ C} := by
  refine ae_not_eventually ?_
  simp_rw [all_bounded h]
  have : 1 - gaussianReal 0 1 {x : ℝ | (C : ℝ) < |x|} < 1 :=
    ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (tail_pos C).ne'
  exact (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one this).comp
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)

/-- `prob.brownian.false-root.witness`: for every Brownian motion almost surely there are no `C` and
`δ > 0` with `|B_{t+h} - B_t| ≤ C √h` for all `t ∈ [0,1]` and `0 < h < δ`. In particular the claim
that almost surely there are such numbers is false. -/
theorem witness (h : IsBrownian B P) :
    (∀ᵐ ω ∂P, ¬ ∃ C δ : ℝ, 0 < δ ∧ ∀ t : ℝ≥0, t ≤ 1 → ∀ s : ℝ≥0, 0 < s → (s : ℝ) < δ →
      |B (t + s) ω - B t ω| ≤ C * √s) ∧
    ¬ ∀ᵐ ω ∂P, ∃ C δ : ℝ, 0 < δ ∧ ∀ t : ℝ≥0, t ≤ 1 → ∀ s : ℝ≥0, 0 < s → (s : ℝ) < δ →
      |B (t + s) ω - B t ω| ≤ C * √s := by
  have main : ∀ᵐ ω ∂P, ¬ ∃ C δ : ℝ, 0 < δ ∧ ∀ t : ℝ≥0, t ≤ 1 → ∀ s : ℝ≥0, 0 < s →
      (s : ℝ) < δ → |B (t + s) ω - B t ω| ≤ C * √s := by
    filter_upwards [ae_all_iff.2 (not_bounded h)] with ω hω
    rintro ⟨C, δ, hδ, hC⟩
    obtain ⟨N, hN⟩ := exists_nat_ge C
    refine hω N ?_
    have lim : Tendsto (fun n => (step n : ℝ)) atTop (𝓝 0) := by
      have := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
      refine this.congr fun n => ?_
      simp [step]
    filter_upwards [lim.eventually (gt_mem_nhds hδ)] with n hn j
    have hs : (0 : ℝ) < step n := by exact_mod_cast step_pos n
    have ht : (j : ℕ) * step n ≤ 1 := by
      rw [step, mul_one_div]
      exact div_le_one_of_le₀ (by exact_mod_cast j.2.le) zero_le
    have := hC _ ht (step n) (step_pos n) hn
    rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _), div_le_iff₀ (Real.sqrt_pos.2 hs)]
    push_cast
    rw [add_mul, one_mul]
    exact this.trans (mul_le_mul_of_nonneg_right hN (Real.sqrt_nonneg _))
  refine ⟨main, fun h' => ?_⟩
  have := h.isProbabilityMeasure
  obtain ⟨ω, h1, h2⟩ := (main.and h').exists
  exact h1 h2

end Arche.Lessons.Brownian.FalseRoot

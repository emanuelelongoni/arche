import Arche.Lessons.Brownian.Shared
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Topology.EMetricSpace.BoundedVariation

/-! The sum of the squares of the increments: `prob.brownian.quadratic.proof`. -/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace Arche.Lessons.Brownian.Quadratic
open GaussianVectors Gaussian Shared

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-! ### The fourth moment of a normal variable -/

theorem fourth_std : ∫ x, x ^ 4 ∂gaussianReal 0 1 = 3 := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have e (x : ℝ) : gaussianPDFReal 0 1 x • x ^ 4 =
      (√(2 * Real.pi))⁻¹ * (|x| ^ (4 : ℝ) * Real.exp (-(1 / 2) * |x| ^ (2 : ℝ))) := by
    have h4 : |x| ^ (4 : ℝ) = x ^ 4 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact Even.pow_abs (by decide) x
    rw [h4, Real.rpow_two, sq_abs]
    simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one, smul_eq_mul]
    rw [show -x ^ 2 / 2 = -(1 / 2) * x ^ 2 by ring]
    ring
  simp_rw [e]
  rw [integral_const_mul,
    integral_comp_abs (f := fun x => x ^ (4 : ℝ) * Real.exp (-(1 / 2) * x ^ (2 : ℝ))),
    integral_rpow_mul_exp_neg_mul_rpow two_pos (by norm_num) (by norm_num)]
  have g : Real.Gamma ((4 + 1) / 2) = 3 / 4 * √Real.pi := by
    rw [show ((4 : ℝ) + 1) / 2 = 1 / 2 + 1 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  have p : ((1 : ℝ) / 2) ^ (-(4 + 1 : ℝ) / 2) = 4 * √2 := by
    rw [show -(4 + 1 : ℝ) / 2 = -(2 + 1 / 2) by norm_num, Real.rpow_neg (by norm_num),
      Real.rpow_add (by norm_num), ← Real.sqrt_eq_rpow, Real.rpow_two]
    have : √(1 / 2 : ℝ) = (√2)⁻¹ := by rw [one_div, Real.sqrt_inv]
    rw [this, mul_inv, inv_inv]
    norm_num
  rw [g, p, Real.sqrt_mul two_pos.le]
  have h1 : √2 ≠ 0 := by positivity
  have h2 : √Real.pi ≠ 0 := by positivity
  field_simp

theorem fourth_moment (v : ℝ≥0) : ∫ x, x ^ 4 ∂gaussianReal 0 v = 3 * (v : ℝ) ^ 2 := by
  have e : gaussianReal 0 v = (gaussianReal 0 1).map fun x => √v * x := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext; simp
  rw [e, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [mul_pow, integral_const_mul, fourth_std]
  rw [show (√(v : ℝ)) ^ 4 = (√(v : ℝ) ^ 2) ^ 2 by ring, Real.sq_sqrt v.coe_nonneg]
  ring

/-- For a normal `X` with variance `h` the variance of `X²` is `2h²`. -/
theorem variance_square {X : Ω → ℝ} [IsProbabilityMeasure P] (m : Measurable X) {v : ℝ≥0}
    (law : P.map X = gaussianReal 0 v) :
    MemLp (fun ω => X ω ^ 2) 2 P ∧ ∫ ω, X ω ^ 2 ∂P = v ∧
      variance (fun ω => X ω ^ 2) P = 2 * (v : ℝ) ^ 2 := by
  have i2 : ∫ ω, X ω ^ 2 ∂P = v := by
    have := second_moment v
    rw [← law, integral_map (f := fun x => x * x) m.aemeasurable (by fun_prop)] at this
    simpa [sq] using this
  have i4 : ∫ ω, (X ω ^ 2) ^ 2 ∂P = 3 * (v : ℝ) ^ 2 := by
    have := fourth_moment v
    rw [← law, integral_map (f := fun x => x ^ 4) m.aemeasurable (by fun_prop)] at this
    simpa [← pow_mul] using this
  have l : MemLp (fun ω => X ω ^ 2) 2 P := by
    rw [memLp_two_iff_integrable_sq (by fun_prop)]
    have := (memLp_id_gaussianReal' (μ := 0) (v := v) 4 (by simp)).integrable_norm_pow
      (p := 4) (by norm_num)
    rw [← law] at this
    have := (integrable_map_measure (by fun_prop) m.aemeasurable).1 this
    refine this.congr (ae_of_all _ fun ω => ?_)
    simp only [Function.comp, id, Real.norm_eq_abs, ← pow_mul]
    exact Even.pow_abs (by decide) _
  refine ⟨l, i2, ?_⟩
  rw [variance_eq_sub l]
  simp only [Pi.pow_apply]
  rw [i4, i2]
  ring

/-! ### Step 1: convergence -/

/-- The points `a + j t 2⁻ⁿ`. -/
noncomputable def node (a t : ℝ≥0) (n j : ℕ) : ℝ≥0 := a + j * (t / 2 ^ n)

theorem node_mono (a t : ℝ≥0) (n : ℕ) : Monotone (node a t n) := fun i j h => by
  unfold node; gcongr

theorem node_sub (a t : ℝ≥0) (n j : ℕ) : node a t n (j + 1) - node a t n j = t / 2 ^ n := by
  rw [show node a t n (j + 1) = node a t n j + t / 2 ^ n by simp [node]; ring, add_tsub_cancel_left]

noncomputable def Q (B : ℝ≥0 → Ω → ℝ) (a t : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range (2 ^ n), (B (node a t n (j + 1)) ω - B (node a t n j) ω) ^ 2

/-- `Q_n` has the mean `t` and the variance `2 t² 2⁻ⁿ`. -/
theorem mean_variance (h : IsBrownian B P) (a t : ℝ≥0) (n : ℕ) :
    MemLp (Q B a t n) 2 P ∧ ∫ ω, Q B a t n ω ∂P = t ∧
      variance (Q B a t n) P = 2 * (t : ℝ) ^ 2 * (1 / 2) ^ n := by
  have := h.isProbabilityMeasure
  let D (j : ℕ) (ω : Ω) : ℝ := B (node a t n (j + 1)) ω - B (node a t n j) ω
  have mD (j : ℕ) : Measurable (D j) := (h.measurable _).sub (h.measurable _)
  have sq (j : ℕ) := variance_square (mD j) (by
    have := h.law_increment (node_mono a t n j.le_succ)
    rwa [Nat.succ_eq_add_one, node_sub] at this)
  have hQ : Q B a t n = ∑ j ∈ Finset.range (2 ^ n), fun ω => D j ω ^ 2 := by
    ext ω; simp [Q, D]
  refine ⟨hQ ▸ memLp_finsetSum' _ fun j _ => (sq j).1, ?_, ?_⟩
  · simp only [Q]
    rw [integral_finsetSum _ fun j _ => (sq j).1.integrable (by simp),
      Finset.sum_congr rfl fun j _ => (sq j).2.1]
    simp
    field_simp
  · rw [hQ, IndepFun.variance_sum (fun j _ => (sq j).1) fun i _ j _ hij => ?_,
      Finset.sum_congr rfl fun j _ => (sq j).2.2]
    · simp
      field_simp
    · have ind := (h.increments' (ι := Fin 2) (fun k => node a t n (![i, j] k))
        (fun k => node a t n (![i, j] k + 1)) (fun k => node_mono a t n (Nat.le_succ _))
        fun k l hkl => by
          have : ![i, j] k ≠ ![i, j] l := by
            fin_cases k <;> fin_cases l <;> simp_all [Ne.symm hij]
          rcases lt_or_gt_of_ne this with h | h
          · exact .inl (node_mono a t n h)
          · exact .inr (node_mono a t n h)).1.indepFun (show (0 : Fin 2) ≠ 1 by decide)
      exact ind.comp (φ := fun x : ℝ => x ^ 2) (ψ := fun x : ℝ => x ^ 2)
        (by fun_prop) (by fun_prop)

/-- Almost surely `Q_n → t`, for the interval from `a` to `a + t`. -/
theorem converges (h : IsBrownian B P) (a t : ℝ≥0) :
    ∀ᵐ ω ∂P, Tendsto (fun n => Q B a t n ω) atTop (𝓝 t) := by
  have := h.isProbabilityMeasure
  -- Chebyshev's inequality and the lemma of Borel and Cantelli for one `ε = 1/(m+1)`.
  have one (m : ℕ) : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, |Q B a t n ω - t| < 1 / ((m : ℝ) + 1) := by
    have hε : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    have cheb (n : ℕ) : P {ω | 1 / ((m : ℝ) + 1) ≤ |Q B a t n ω - t|} ≤
        ENNReal.ofReal (2 * (t : ℝ) ^ 2 / (1 / ((m : ℝ) + 1)) ^ 2 * (1 / 2) ^ n) := by
      obtain ⟨h1, h2, h3⟩ := mean_variance h a t n
      have := meas_ge_le_variance_div_sq h1 hε
      rw [h2, h3] at this
      refine this.trans (ENNReal.ofReal_le_ofReal (le_of_eq (by ring)))
    have sum : ∑' n, P {ω | 1 / ((m : ℝ) + 1) ≤ |Q B a t n ω - t|} ≠ ∞ := by
      refine ne_top_of_le_ne_top ?_ (tsum_le_tsum cheb)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)]
      exact ENNReal.ofReal_ne_top
    filter_upwards [ae_eventually_notMem sum] with ω hω
    exact hω.mono fun n hn => not_le.1 hn
  filter_upwards [ae_all_iff.2 one] with ω hω
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  exact (hω m).mono fun n hn => by rw [Real.dist_eq]; exact hn.trans hm

/-! ### Step 2: length -/

noncomputable def V (B : ℝ≥0 → Ω → ℝ) (a t : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range (2 ^ n), |B (node a t n (j + 1)) ω - B (node a t n j) ω|

theorem node_mem (a t : ℝ≥0) {n j : ℕ} (hj : j ≤ 2 ^ n) : node a t n j ∈ Icc a (a + t) := by
  refine ⟨by simp [node], ?_⟩
  have : (j : ℝ≥0) * (t / 2 ^ n) ≤ 2 ^ n * (t / 2 ^ n) := by
    gcongr; exact_mod_cast hj
  rw [mul_div_cancel₀ _ (by positivity)] at this
  unfold node
  gcongr

omit [MeasurableSpace Ω] in
/-- If the path is continuous, `Q_n ≤ δ_n V_n` with `δ_n → 0`, so `V_n → ∞`. -/
theorem length {ω : Ω} {a t : ℝ≥0} (ht : 0 < t) (hc : Continuous fun s => B s ω)
    (hQ : Tendsto (fun n => Q B a t n ω) atTop (𝓝 t)) :
    Tendsto (fun n => V B a t n ω) atTop atTop := by
  have uc := isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc a (a + t)) hc.continuousOn
  rw [Metric.uniformContinuousOn_iff_le] at uc
  refine tendsto_atTop.2 fun K => ?_
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  obtain ⟨δ, hδ, h1⟩ := uc (t / 2 / (|K| + 1)) (by positivity)
  have step : ∀ᶠ n : ℕ in atTop, (t : ℝ) * (1 / 2) ^ n < δ := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul (t : ℝ)
    rw [mul_zero] at this
    exact this.eventually (gt_mem_nhds hδ)
  filter_upwards [step, hQ.eventually (lt_mem_nhds (half_lt_self ht'))] with n h2 h3
  have h4 : Q B a t n ω ≤ t / 2 / (|K| + 1) * V B a t n ω := by
    rw [Q, V, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj' := Finset.mem_range.1 hj
    rw [← sq_abs, sq]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    refine h1 _ (node_mem a t hj') _ (node_mem a t hj'.le) ?_
    rw [NNReal.dist_eq, ← NNReal.coe_sub (node_mono a t n j.le_succ), node_sub]
    rw [abs_of_nonneg (NNReal.coe_nonneg _)]
    refine le_trans (le_of_eq ?_) h2.le
    push_cast
    rw [one_div, inv_pow]
    ring
  have h5 : (t : ℝ) / 2 * 1 < t / 2 * (V B a t n ω / (|K| + 1)) := by
    calc (t : ℝ) / 2 * 1 < Q B a t n ω := by rwa [mul_one]
      _ ≤ _ := h4
      _ = _ := by ring
  have h6 := lt_of_mul_lt_mul_left h5 (by positivity)
  rw [lt_div_iff₀ (by positivity), one_mul] at h6
  linarith [le_abs_self K]

/-- Almost surely the path has infinite length on all intervals at the same time. -/
theorem infinite_length (h : IsBrownian B P) :
    ∀ᵐ ω ∂P, ∀ a b : ℝ≥0, a < b → eVariationOn (fun t => B t ω) (Icc a b) = ∞ := by
  have rat : ∀ᵐ ω ∂P, ∀ p q : ℚ, Tendsto (fun n =>
      Q B (Real.toNNReal p) (Real.toNNReal q - Real.toNNReal p) n ω) atTop
        (𝓝 (Real.toNNReal q - Real.toNNReal p : ℝ≥0)) :=
    ae_all_iff.2 fun p => ae_all_iff.2 fun q => converges h _ _
  filter_upwards [rat, h.continuous] with ω h1 h2 a b hab
  obtain ⟨p, -, hp1, hp2⟩ := (NNReal.lt_iff_exists_rat_btwn a b).1 hab
  obtain ⟨q, -, hq1, hq2⟩ := (NNReal.lt_iff_exists_rat_btwn _ b).1 hp2
  set c : ℝ≥0 := Real.toNNReal p
  set d : ℝ≥0 := Real.toNNReal q
  have hV := length (tsub_pos_of_lt hq1) h2 (h1 p q)
  refine ENNReal.eq_top_of_forall_nnreal_le fun K => ?_
  obtain ⟨n, hn⟩ := (hV.eventually_ge_atTop K).exists
  calc (K : ℝ≥0∞) ≤ ENNReal.ofReal (V B c (d - c) n ω) := by
        rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal hn
    _ = ∑ j ∈ Finset.range (2 ^ n), edist (B (node c (d - c) n (j + 1)) ω)
          (B (node c (d - c) n j) ω) := by
        rw [V, ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _]
        exact Finset.sum_congr rfl fun j _ => by rw [edist_dist, Real.dist_eq]
    _ ≤ eVariationOn (fun t => B t ω) (Icc c d) := by
        refine eVariationOn.sum_le_of_monotoneOn_Iic (f := fun t => B t ω)
          ((node_mono c (d - c) n).monotoneOn _) fun j hj => ?_
        have := node_mem c (d - c) hj
        rwa [add_tsub_cancel_of_le hq1.le] at this
    _ ≤ _ := eVariationOn.mono _ (Icc_subset_Icc hp1.le hq2.le)

/-- `prob.brownian.quadratic.proof`. -/
theorem quadratic (h : IsBrownian B P) :
    (∀ t : ℝ≥0, 0 < t → ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => ∑ j ∈ Finset.range (2 ^ n),
      (B ((j + 1) * t / 2 ^ n) ω - B (j * t / 2 ^ n) ω) ^ 2) atTop (𝓝 t)) ∧
    (∀ t : ℝ≥0, 0 < t → ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => ∑ j ∈ Finset.range (2 ^ n),
      |B ((j + 1) * t / 2 ^ n) ω - B (j * t / 2 ^ n) ω|) atTop atTop) ∧
    ∀ᵐ ω ∂P, ∀ a b : ℝ≥0, a < b → eVariationOn (fun t => B t ω) (Icc a b) = ∞ := by
  have e (t : ℝ≥0) (n j : ℕ) : (j * t / 2 ^ n : ℝ≥0) = node 0 t n j := by
    simp [node, mul_div_assoc]
  have e' (t : ℝ≥0) (n j : ℕ) : ((j + 1) * t / 2 ^ n : ℝ≥0) = node 0 t n (j + 1) := by
    rw [← e]; push_cast; rfl
  simp_rw [e, e']
  refine ⟨fun t _ => converges h 0 t, fun t ht => ?_, infinite_length h⟩
  filter_upwards [converges h 0 t, h.continuous] with ω h1 h2
  exact length ht h2 h1

end Arche.Lessons.Brownian.Quadratic

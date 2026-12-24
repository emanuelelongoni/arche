import Arche.Lessons.Brownian.Shared
import Mathlib.Analysis.Calculus.Deriv.Basic

/-! Almost no path has a derivative from the right anywhere: `prob.brownian.rough.proof`. -/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace Arche.Lessons.Brownian.Rough
open GaussianVectors Gaussian Shared

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- The points `k + i/n` of the interval `[k, k+1)` and behind it. -/
noncomputable def point (k n i : ℕ) : ℝ≥0 := k + i / n

theorem point_mono (k n : ℕ) : Monotone (point k n) := fun i j h => by
  unfold point; gcongr

/-- There is `i` with `1 ≤ i ≤ n` for which the increments number `i+1`, `i+2`, `i+3` are at most
`7M/n`. -/
def small (B : ℝ≥0 → Ω → ℝ) (k M n : ℕ) : Set Ω :=
  {ω | ∃ i, 1 ≤ i ∧ i ≤ n ∧ ∀ j : ℕ, 1 ≤ j → j ≤ 3 →
    |B (point k n (i + j)) ω - B (point k n (i + j - 1)) ω| ≤ 7 * M / n}

/-! ### Step 1 -/

omit [MeasurableSpace Ω] in
/-- A finite derivative from the right at a point of `[k, k+1)` gives three small increments. -/
theorem small_of_derivative {ω : Ω} {k : ℕ} {t : ℝ≥0} (h1 : (k : ℝ) ≤ t) (h2 : (t : ℝ) < k + 1)
    {d : ℝ} (hd : HasDerivWithinAt (fun s : ℝ => B s.toNNReal ω) d (Ici (t : ℝ)) t) :
    ∃ M : ℕ, ∀ᶠ n in atTop, ω ∈ small B k M n := by
  -- `|B_s - B_t| ≤ M (s - t)` for `t ≤ s < t + δ`.
  obtain ⟨M, u, hu, hM⟩ : ∃ M : ℕ, ∃ u : ℝ, (t : ℝ) < u ∧ ∀ s : ℝ≥0, t ≤ s → (s : ℝ) < u →
      |B s ω - B t ω| ≤ M * (s - t) := by
    obtain ⟨C, hC⟩ := hd.hasFDerivWithinAt.isBigO_sub.bound
    obtain ⟨u, hu, hs⟩ := (mem_nhdsGE_iff_exists_Ico_subset).1 hC
    refine ⟨⌈C⌉₊, u, hu, fun s hts hsu => ?_⟩
    have hts' : (t : ℝ) ≤ s := NNReal.coe_le_coe.2 hts
    have := hs ⟨hts', hsu⟩
    simp only [mem_ofPred_eq, Real.toNNReal_coe, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.2 hts')] at this
    exact this.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (sub_nonneg.2 hts'))
  refine ⟨M, ?_⟩
  have lim : Tendsto (fun n : ℕ => (4 : ℝ) / n) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat 4
  filter_upwards [lim.eventually (gt_mem_nhds (sub_pos.2 hu)), eventually_gt_atTop 0] with n hn n0
  have n0' : (0 : ℝ) < n := by exact_mod_cast n0
  -- `i` is the integer with `(i-1)/n ≤ t - k < i/n`.
  let i := ⌊((t : ℝ) - k) * n⌋₊
  have i1 : (i : ℝ) ≤ (t - k) * n := Nat.floor_le (mul_nonneg (sub_nonneg.2 h1) n0'.le)
  have i2 : ((t : ℝ) - k) * n < i + 1 := Nat.lt_floor_add_one _
  have near (l : ℕ) (hl : l ≤ 3) : (t : ℝ) ≤ point k n (i + 1 + l) ∧
      (point k n (i + 1 + l) : ℝ) - t ≤ (l + 1) / n := by
    have i3 : (i : ℝ) / n ≤ t - k := (div_le_iff₀ n0').2 i1
    have i4 : (t : ℝ) - k < (i + 1) / n := (lt_div_iff₀ n0').2 i2
    have e : (point k n (i + 1 + l) : ℝ) = k + (i + 1) / n + l / n := by
      simp only [point]; push_cast; ring
    have : (0 : ℝ) ≤ l / n := by positivity
    rw [e]
    exact ⟨by linarith, by rw [add_div] at i4 ⊢; rw [add_div]; linarith⟩
  have bound (l : ℕ) (hl : l ≤ 3) :
      |B (point k n (i + 1 + l)) ω - B t ω| ≤ M * ((l + 1) / n) := by
    obtain ⟨h3, h4⟩ := near l hl
    refine (hM _ (NNReal.coe_le_coe.1 h3) ?_).trans (mul_le_mul_of_nonneg_left h4 M.cast_nonneg)
    have : ((l : ℝ) + 1) / n ≤ 4 / n := by
      gcongr
      have : (l : ℝ) ≤ 3 := by exact_mod_cast hl
      linarith
    linarith
  refine ⟨i + 1, by omega, ?_, fun j j1 j3 => ?_⟩
  · have : (i : ℝ) < n := by
      refine i1.trans_lt ?_
      calc ((t : ℝ) - k) * n < 1 * n := by gcongr; linarith
        _ = n := one_mul _
    exact_mod_cast this
  · obtain ⟨l, rfl⟩ : ∃ l, j = l + 1 := ⟨j - 1, by omega⟩
    have b1 := bound (l + 1) j3
    have b2 := bound l (by omega)
    rw [show i + 1 + (l + 1) - 1 = i + 1 + l by omega]
    have hl : (l : ℝ) ≤ 2 := by exact_mod_cast (show l ≤ 2 by omega)
    calc _ ≤ |B (point k n (i + 1 + (l + 1))) ω - B t ω| + |B (point k n (i + 1 + l)) ω - B t ω| :=
          by
            rw [abs_sub_comm (B (point k n (i + 1 + l)) ω)]; exact abs_sub_le _ _ _
      _ ≤ M * (((l + 1 : ℕ) + 1) / n) + M * ((l + 1) / n) := add_le_add b1 b2
      _ = (2 * l + 3) * M / n := by push_cast; ring
      _ ≤ 7 * M / n := by gcongr; linarith

/-! ### Step 2 -/

/-- The density of a normal variable with variance `1/n` is less than `√n`, so it has absolute value
at most `c` with a probability of at most `2c√n`. -/
theorem normal_small {n : ℕ} (hn : 0 < n) (c : ℝ) :
    gaussianReal 0 (1 / n) (Icc (-c) c) ≤ ENNReal.ofReal (2 * c * √n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hv : (1 / n : ℝ≥0) ≠ 0 := by positivity
  have dens (x : ℝ) : gaussianPDF 0 (1 / n) x ≤ ENNReal.ofReal √n := by
    refine ENNReal.ofReal_le_ofReal ?_
    rw [gaussianPDFReal]
    have h1 : Real.exp (-(x - 0) ^ 2 / (2 * ((1 / n : ℝ≥0) : ℝ))) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_div]
      exact neg_nonpos.2 (by positivity)
    have h2 : (√(2 * Real.pi * ((1 / n : ℝ≥0) : ℝ)))⁻¹ ≤ √n := by
      rw [← Real.sqrt_inv]
      refine Real.sqrt_le_sqrt ?_
      push_cast
      rw [mul_one_div, inv_div]
      exact div_le_self hn'.le (by linarith [Real.two_le_pi])
    calc _ ≤ √(n : ℝ) * 1 := mul_le_mul h2 h1 (Real.exp_nonneg _) (Real.sqrt_nonneg _)
      _ = _ := mul_one _
  rw [gaussianReal_apply 0 hv]
  calc _ ≤ ∫⁻ _ in Icc (-c) c, ENNReal.ofReal √n := lintegral_mono dens
    _ = ENNReal.ofReal (2 * c * √n) := by
      rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
      congr 1; ring

/-- The event for one `n` has a probability of at most `n (14M/√n)³`. -/
theorem probability_small (h : IsBrownian B P) (k M : ℕ) {n : ℕ} (hn : 0 < n) :
    P (small B k M n) ≤ ENNReal.ofReal ((14 * M) ^ 3 / √n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have step (i : ℕ) : point k n (i + 1) - point k n i = 1 / n := by
    rw [show point k n (i + 1) = point k n i + 1 / n by simp [point]; ring, add_tsub_cancel_left]
  -- One choice of `i`.
  have one (i : ℕ) : P {ω | ∀ j : Fin 3, |B (point k n (i + j + 1)) ω - B (point k n (i + j)) ω| ≤
      7 * M / n} ≤ ENNReal.ofReal (14 * M / √n) ^ 3 := by
    obtain ⟨ind, law⟩ := h.increments' (fun j : Fin 3 => point k n (i + j))
      (fun j => point k n (i + j + 1)) (fun j => point_mono k n (Nat.le_succ _)) fun j l hjl => by
        rcases lt_or_gt_of_ne hjl with h | h
        · exact .inl (point_mono k n (by omega))
        · exact .inr (point_mono k n (by omega))
    have := ind.measure_inter_preimage_eq_mul Finset.univ (sets := fun _ => Icc (-(7 * M / n : ℝ))
      (7 * M / n)) fun _ _ => measurableSet_Icc
    have e : {ω | ∀ j : Fin 3, |B (point k n (i + j + 1)) ω - B (point k n (i + j)) ω| ≤
        7 * M / n} = ⋂ j ∈ Finset.univ, (fun ω => B (point k n (i + (j : Fin 3) + 1)) ω -
          B (point k n (i + j)) ω) ⁻¹' Icc (-(7 * M / n : ℝ)) (7 * M / n) := by
      ext ω; simp [abs_le]
    rw [e, this]
    refine (Finset.prod_le_pow_card _ _ (ENNReal.ofReal (14 * M / √n)) fun j _ => ?_).trans_eq (by simp)
    have mD : Measurable fun ω => B (point k n (i + j + 1)) ω - B (point k n (i + j)) ω :=
      (h.measurable _).sub (h.measurable _)
    rw [← Measure.map_apply mD measurableSet_Icc]
    have := law j
    rw [step] at this
    have e2 : 2 * (7 * M / n) * √(n : ℝ) = 14 * M / √n := by
      have : √(n : ℝ) ≠ 0 := by positivity
      field_simp
      rw [Real.sq_sqrt hn'.le]
      ring
    rw [← e2]
    exact (congrArg (· (Icc (-(7 * M / n : ℝ)) (7 * M / n))) this).trans_le (normal_small hn _)
  have sub : small B k M n ⊆ ⋃ i ∈ Finset.Icc 1 n, {ω | ∀ j : Fin 3,
      |B (point k n (i + j + 1)) ω - B (point k n (i + j)) ω| ≤ 7 * M / n} := by
    rintro ω ⟨i, i1, i2, hi⟩
    refine mem_iUnion₂.2 ⟨i, Finset.mem_Icc.2 ⟨i1, i2⟩, fun j => ?_⟩
    simpa [← add_assoc] using hi (j + 1) (by omega) (by omega)
  calc P (small B k M n) ≤ ∑ i ∈ Finset.Icc 1 n, ENNReal.ofReal (14 * M / √n) ^ 3 :=
        (measure_mono sub).trans ((measure_biUnion_finset_le _ _).trans
          (Finset.sum_le_sum fun i _ => one i))
    _ = ENNReal.ofReal (n * (14 * M / √n) ^ 3) := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, ENNReal.ofReal_mul hn'.le,
          ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast]
        simp
    _ = _ := by
        congr 1
        have h1 : √(n : ℝ) ≠ 0 := by positivity
        have h2 : (n : ℝ) = √n ^ 2 := (Real.sq_sqrt hn'.le).symm
        rw [div_pow]
        nth_rw 1 [h2]
        field_simp

/-- For each `M`, almost surely the three small increments do not exist for all large `n`. -/
theorem not_small (h : IsBrownian B P) (k M : ℕ) :
    ∀ᵐ ω ∂P, ¬ ∀ᶠ n in atTop, ω ∈ small B k M n := by
  refine ae_not_eventually ?_
  have lim : Tendsto (fun n : ℕ => ENNReal.ofReal ((14 * M : ℝ) ^ 3 / √n)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal (tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (.of_forall fun _ => zero_le)
    ((eventually_gt_atTop 0).mono fun n hn => probability_small h k M hn)

/-- `prob.brownian.rough.proof`: for almost all outcomes the path has no finite derivative from the
right at any `t ≥ 0`. -/
theorem rough (h : IsBrownian B P) :
    ∀ᵐ ω ∂P, ¬ ∃ t : ℝ≥0, ∃ d : ℝ,
      HasDerivWithinAt (fun s : ℝ => B s.toNNReal ω) d (Ici (t : ℝ)) t := by
  filter_upwards [ae_all_iff.2 fun k => ae_all_iff.2 fun M => not_small h k M] with ω hω
  rintro ⟨t, d, hd⟩
  obtain ⟨M, hM⟩ := small_of_derivative (k := ⌊(t : ℝ)⌋₊) (Nat.floor_le t.coe_nonneg)
    (Nat.lt_floor_add_one _) hd
  exact hω _ M hM

end Arche.Lessons.Brownian.Rough

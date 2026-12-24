import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.Stochastic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
Parts (a) and (b) of `prob.processes.markov`: the exponential of a rate matrix is a mean of powers
of a stochastic matrix, and every semigroup of stochastic matrices that tends to `1` has rates.
-/

open Matrix Set Filter MeasureTheory
open scoped Topology Matrix.Norms.Operator
namespace Arche.Lessons.Processes.RateMatrices
open NormedSpace (exp)
noncomputable section

variable {S : Type*} [Fintype S] [DecidableEq S] {Q : Matrix S S ℝ}

/-- A rate matrix: the entries off the diagonal are at least `0`, and the row sums are `0`. -/
def IsRate (Q : Matrix S S ℝ) : Prop := (∀ i j, i ≠ j → 0 ≤ Q i j) ∧ ∀ i, ∑ j, Q i j = 0

/-- `P = 1 + Q / r`. -/
def jump (r : ℝ) (Q : Matrix S S ℝ) : Matrix S S ℝ := 1 + (1 / r) • Q

/-! ### Step 1 -/

lemma jump_stochastic {r : ℝ} (hr : 0 < r) (h : IsRate Q) (hq : ∀ i, -Q i i ≤ r) :
    jump r Q ∈ rowStochastic ℝ S := by
  refine mem_rowStochastic_iff_sum.2 ⟨fun i j => ?_, fun i => ?_⟩
  · by_cases hij : i = j
    · subst hij
      have := hq i
      have : -1 ≤ 1 / r * Q i i := by rw [one_div_mul_eq_div, le_div_iff₀ hr]; linarith
      simp only [jump, Matrix.add_apply, one_apply_eq, Matrix.smul_apply, smul_eq_mul]
      linarith
    · have := h.1 i j hij
      simp only [jump, Matrix.add_apply, one_apply_ne hij, Matrix.smul_apply, smul_eq_mul]
      positivity
  · simp [jump, Finset.sum_add_distrib, Matrix.one_apply, ← Finset.mul_sum, h.2 i]

/-- The weight of `n` in the Poisson distribution with the mean `a`. -/
def weight (a : ℝ) (n : ℕ) : ℝ := Real.exp (-a) * a ^ n / n.factorial

lemma weight_nonneg {a : ℝ} (ha : 0 ≤ a) (n : ℕ) : 0 ≤ weight a n := by
  unfold weight; positivity

lemma weight_sum (a : ℝ) : HasSum (weight a) 1 := by
  have := (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) a).mul_left (Real.exp (-a))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at this
  exact this.congr_fun fun n => by rw [weight, mul_div_assoc]

/-- `e^{tQ} = ∑ e^{-rt} (rt)ⁿ / n! Pⁿ`. -/
lemma mixture {r : ℝ} (hr : r ≠ 0) (Q : Matrix S S ℝ) (t : ℝ) :
    HasSum (fun n => weight (r * t) n • jump r Q ^ n) (exp (t • Q)) := by
  have e : t • Q = algebraMap ℝ (Matrix S S ℝ) (-(r * t)) + (r * t) • jump r Q := by
    rw [Algebra.algebraMap_eq_smul_one, jump, smul_add, smul_smul, ← add_assoc, ← add_smul,
      neg_add_cancel, zero_smul, zero_add]
    congr 1; field_simp
  have c : Commute (algebraMap ℝ (Matrix S S ℝ) (-(r * t))) ((r * t) • jump r Q) :=
    Algebra.commutes _ _
  have h1 : exp (algebraMap ℝ (Matrix S S ℝ) (-(r * t))) =
      algebraMap ℝ (Matrix S S ℝ) (Real.exp (-(r * t))) := by
    rw [Real.exp_eq_exp_ℝ]; exact (NormedSpace.algebraMap_exp_comm _).symm
  rw [e, exp_add_of_commute _ _ c, h1, ← Algebra.smul_def]
  have h2 : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • ((r * t) • jump r Q) ^ n)
      (exp ((r * t) • jump r Q)) := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) _
  refine (h2.const_smul (Real.exp (-(r * t)))).congr_fun fun n => ?_
  rw [smul_pow, smul_smul, smul_smul, weight]
  congr 1; ring

omit [DecidableEq S] in
lemma exists_rate (Q : Matrix S S ℝ) : ∃ r : ℝ, 0 < r ∧ ∀ i, -Q i i ≤ r :=
  ⟨1 + ∑ i, |Q i i|, by positivity, fun i => by
    have := Finset.single_le_sum (f := fun i => |Q i i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
    have := neg_le_abs (Q i i)
    linarith⟩

lemma stochastic_exp (h : IsRate Q) {t : ℝ} (ht : 0 ≤ t) : exp (t • Q) ∈ rowStochastic ℝ S := by
  obtain ⟨r, hr, hq⟩ := exists_rate Q
  have hP (n : ℕ) := mem_rowStochastic_iff_sum.1 (pow_mem (jump_stochastic hr h hq) n)
  have hs (i j : S) : HasSum (fun n => weight (r * t) n * (jump r Q ^ n) i j) (exp (t • Q) i j) :=
    (Pi.hasSum.1 (Pi.hasSum.1 (mixture hr.ne' Q t) i) j)
  refine mem_rowStochastic_iff_sum.2 ⟨fun i j => (hs i j).nonneg fun n =>
    mul_nonneg (weight_nonneg (by positivity) n) ((hP n).1 i j), fun i => ?_⟩
  refine (hasSum_sum fun j _ => hs i j).unique ?_
  simp_rw [← Finset.mul_sum, (hP _).2, mul_one]
  exact weight_sum _

/-- Part (a). -/
theorem semigroup (h : IsRate Q) :
    (∀ t : ℝ, 0 ≤ t → exp (t • Q) ∈ rowStochastic ℝ S) ∧
    (∀ s t : ℝ, exp ((s + t) • Q) = exp (s • Q) * exp (t • Q)) ∧
    Tendsto (fun t : ℝ => exp (t • Q)) (𝓝 0) (𝓝 1) := by
  refine ⟨fun t => stochastic_exp h, fun s t => ?_, ?_⟩
  · rw [add_smul, exp_add_of_commute _ _ ((Commute.refl Q).smul_left s |>.smul_right t)]
  · have := (hasDerivAt_exp_smul_const (𝕂 := ℝ) Q 0).continuousAt.tendsto
    simp only [zero_smul, NormedSpace.exp_zero] at this
    exact this

/-! ### Step 2 -/

lemma norm_stochastic {P : Matrix S S ℝ} (h : P ∈ rowStochastic ℝ S) : ‖P‖ ≤ 1 := by
  rw [linfty_opNorm_def]
  norm_cast
  refine Finset.sup_le fun i _ => ?_
  have := (mem_rowStochastic_iff_sum.1 h).2 i
  rw [← NNReal.coe_le_coe]
  push_cast
  rw [← this]
  exact (Finset.sum_congr rfl fun j _ => Real.norm_of_nonneg (h.1 i j)).le

/-- The estimates and limits of this step hold in every real Banach algebra: `P_t`, `t ≥ 0`, are
elements with `‖P_t‖ ≤ 1` and `P_{s+t} = P_s P_t`, and `P_t → 1`. -/
structure IsContractive {𝔸 : Type*} [NormedRing 𝔸] (P : ℝ → 𝔸) : Prop where
  norm_le : ∀ t, 0 ≤ t → ‖P t‖ ≤ 1
  add : ∀ s t, 0 ≤ s → 0 ≤ t → P (s + t) = P s * P t
  tendsto : Tendsto P (𝓝[>] 0) (𝓝 1)

namespace IsContractive
variable {𝔸 : Type*} [NormedRing 𝔸] {P : ℝ → 𝔸} (h : IsContractive P)

section
include h

lemma zero : P 0 = 1 := by
  have h1 : Tendsto (fun t => P 0 * P t) (𝓝[>] 0) (𝓝 (P 0 * 1)) := h.tendsto.const_mul _
  have h2 : Tendsto P (𝓝[>] 0) (𝓝 (P 0 * 1)) := h1.congr' <| by
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [← h.add 0 t le_rfl (le_of_lt ht), zero_add]
  simpa using (tendsto_nhds_unique h.tendsto h2).symm

lemma norm_sub_le {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : ‖P t - P s‖ ≤ ‖P (t - s) - 1‖ := by
  have : P t - P s = P s * (P (t - s) - 1) := by
    rw [mul_sub, mul_one, ← h.add s _ hs (sub_nonneg.2 hst), add_sub_cancel]
  rw [this]
  refine (norm_mul_le _ _).trans ?_
  exact mul_le_of_le_one_left (norm_nonneg _) (h.norm_le s hs)

/-- `P_t` is continuous: `P_{t+h} - P_t = P_t (P_h - 1)` and `P_t - P_{t-h} = P_{t-h} (P_h - 1)`. -/
lemma continuous : Continuous fun t => P (max t 0) := by
  have h0 : Tendsto (fun x : ℝ => ‖P |x| - 1‖) (𝓝 0) (𝓝 0) := by
    have h1 : Tendsto P (𝓝[≥] 0) (𝓝 1) := by
      rw [← insert_Ioi, nhdsWithin_insert, tendsto_sup]
      exact ⟨by rw [← h.zero]; exact tendsto_pure_nhds _ _, h.tendsto⟩
    have h2 : Tendsto (fun x : ℝ => |x|) (𝓝 0) (𝓝[≥] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨by simpa using (continuous_abs (G := ℝ)).tendsto 0,
        Eventually.of_forall fun x => abs_nonneg x⟩
    have h3 : Tendsto (fun M : 𝔸 => ‖M - 1‖) (𝓝 1) (𝓝 ‖(1 : 𝔸) - 1‖) :=
      ((continuous_id.sub continuous_const).norm).tendsto 1
    rw [sub_self, norm_zero] at h3
    exact h3.comp (h1.comp h2)
  have key (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) : ‖P t - P s‖ ≤ ‖P |t - s| - 1‖ := by
    rcases le_total s t with hst | hst
    · rw [abs_of_nonneg (sub_nonneg.2 hst)]; exact h.norm_sub_le hs hst
    · rw [abs_of_nonpos (sub_nonpos.2 hst), neg_sub, norm_sub_rev]; exact h.norm_sub_le ht hst
  refine continuous_iff_continuousAt.2 fun s => tendsto_iff_norm_sub_tendsto_zero.2 ?_
  refine squeeze_zero (fun _ => norm_nonneg _)
    (fun t => key (max s 0) (max t 0) (le_max_right _ _) (le_max_right _ _)) ?_
  have : Tendsto (fun t : ℝ => max t 0 - max s 0) (𝓝 s) (𝓝 0) := by
    have c : Continuous fun t : ℝ => max t 0 - max s 0 := by fun_prop
    exact (c.tendsto s).trans_eq (by rw [sub_self])
  exact h0.comp this

end

variable [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
include h

/-- The integral `A = ∫₀ˣ P_s ds` is invertible for small `x > 0`. -/
lemma exists_unit : ∃ x : ℝ, 0 < x ∧ IsUnit (∫ s in (0 : ℝ)..x, P (max s 0)) := by
  have hd := intervalIntegral.integral_hasDerivAt_right (a := 0) (b := 0)
    (h.continuous.intervalIntegrable _ _) (h.continuous.stronglyMeasurableAtFilter _ _)
    h.continuous.continuousAt
  have := hd.tendsto_slope_zero_right
  simp only [zero_add, intervalIntegral.integral_same, sub_zero, max_self, h.zero] at this
  have hu := this.eventually (Units.isOpen.mem_nhds isUnit_one)
  obtain ⟨x, hx, h0⟩ := (hu.and self_mem_nhdsWithin).exists
  refine ⟨x, h0, ?_⟩
  have h0 : x ≠ 0 := ne_of_gt h0
  have := hx.smul (Units.mk0 x h0)
  rwa [Units.smul_mk0, smul_smul, mul_inv_cancel₀ h0, one_smul] at this

/-- `(P_t - 1) A = ∫_t^{t+x} P_s ds - ∫₀ˣ P_s ds`. -/
lemma mul_integral {t x : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) :
    (P t - 1) * ∫ s in (0 : ℝ)..x, P (max s 0) =
      (∫ s in t..t + x, P (max s 0)) - ∫ s in (0 : ℝ)..x, P (max s 0) := by
  rw [sub_mul, one_mul]
  congr 1
  have : ∫ s in t..t + x, P (max s 0) = ∫ s in (0 : ℝ)..x, P (max (t + s) 0) := by
    rw [intervalIntegral.integral_comp_add_left (fun s => P (max s 0)), add_zero]
  rw [this]
  refine ((ContinuousLinearMap.mul ℝ 𝔸 (P t)).intervalIntegral_comp_comm
    (h.continuous.intervalIntegrable 0 x)).symm.trans ?_
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le hx] at hs
  simp only [ContinuousLinearMap.mul_apply', max_eq_left hs.1, max_eq_left (add_nonneg ht hs.1), h.add t s ht hs.1]

/-- The limit `Q` of `(P_t - 1) / t` exists. -/
lemma exists_limit : ∃ Q, Tendsto (fun t : ℝ => t⁻¹ • (P t - 1)) (𝓝[>] 0) (𝓝 Q) := by
  obtain ⟨x, hx, u, hu⟩ := h.exists_unit
  have ii (a b : ℝ) := h.continuous.intervalIntegrable (μ := volume) a b
  have d1 : HasDerivAt (fun t : ℝ => ∫ s in (0 : ℝ)..t, P (max s 0)) (P (max (0 + x) 0)) (0 + x) :=
    intervalIntegral.integral_hasDerivAt_right (ii _ _) (h.continuous.stronglyMeasurableAtFilter _ _)
      h.continuous.continuousAt
  have d2 : HasDerivAt (fun t : ℝ => ∫ s in (0 : ℝ)..t, P (max s 0)) (P (max 0 0)) 0 :=
    intervalIntegral.integral_hasDerivAt_right (ii _ _) (h.continuous.stronglyMeasurableAtFilter _ _)
      h.continuous.continuousAt
  have d3 := ((d1.comp_add_const 0 x).sub d2).tendsto_slope_zero_right
  refine ⟨_, ((d3.mul_const ((u⁻¹ : (𝔸)ˣ) : 𝔸)).congr' ?_)⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  have := h.mul_integral (le_of_lt ht) hx.le
  rw [← hu, ← Units.eq_mul_inv_iff_mul_eq] at this
  rw [this, hu, smul_mul_assoc]
  congr 2
  simp only [Pi.sub_apply, zero_add, intervalIntegral.integral_same, sub_zero]
  rw [← intervalIntegral.integral_add_adjacent_intervals (ii 0 t) (ii t (t + x))]
  abel

/-- `P_t = e^{tQ}`: the derivative of `P_t e^{-tQ}` from the right is `0`. -/
lemma eq_exp {Q : 𝔸} (hQ : Tendsto (fun t : ℝ => t⁻¹ • (P t - 1)) (𝓝[>] 0) (𝓝 Q)) {t : ℝ} (ht : 0 ≤ t) :
    P t = exp (t • Q) := by
  have d1 (s : ℝ) (hs : 0 ≤ s) : HasDerivWithinAt (fun t => P (max t 0)) (P s * Q) (Ici s) s := by
    rw [← hasDerivWithinAt_Ioi_iff_Ici, hasDerivWithinAt_iff_tendsto_slope' (by simp)]
    have h1 : Tendsto (fun t : ℝ => t - s) (𝓝[>] s) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have c : Continuous fun t : ℝ => t - s := by fun_prop
        have := c.tendsto s
        simp only [sub_self] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht using sub_pos.2 (mem_Ioi.1 ht)
    refine ((hQ.comp h1).const_mul (P s)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht : s < t := ht
    rw [slope_def_module, max_eq_left hs, max_eq_left (hs.trans ht.le)]
    simp only [Function.comp]
    rw [mul_smul_comm, mul_sub, mul_one, ← h.add s _ hs (sub_nonneg.2 ht.le), add_sub_cancel]
  have d2 (s : ℝ) : HasDerivAt (fun t : ℝ => exp (t • -Q)) (-Q * exp (s • -Q)) s :=
    hasDerivAt_exp_smul_const' (-Q) s
  have c2 : Continuous fun t : ℝ => exp (t • -Q) :=
    continuous_iff_continuousAt.2 fun s => (d2 s).continuousAt
  have key := constant_of_has_deriv_right_zero (f := fun t => P (max t 0) * exp (t • -Q))
    (a := 0) (b := t) (h.continuous.mul c2).continuousOn (fun s hs => by
      refine ((d1 s hs.1).mul (d2 s).hasDerivWithinAt).congr_deriv ?_
      simp [max_eq_left hs.1, mul_assoc]) t ⟨ht, le_rfl⟩
  simp only [max_eq_left ht, max_self, zero_smul, NormedSpace.exp_zero, h.zero, mul_one] at key
  let _ := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
  calc P t = P t * exp (t • -Q) * exp (t • Q) := by
        have c : Commute (t • -Q) (t • Q) :=
          ((Commute.refl Q).neg_left.smul_left t).smul_right t
        rw [mul_assoc, ← NormedSpace.exp_add_of_commute c, smul_neg, neg_add_cancel, NormedSpace.exp_zero,
          mul_one]
    _ = _ := by rw [key, one_mul]

end IsContractive

/-- A family of stochastic matrices `P_t`, `t ≥ 0`, with `P_{s+t} = P_s P_t` that tends to `1`. -/
structure IsSemigroup (P : ℝ → Matrix S S ℝ) : Prop where
  stochastic : ∀ t, 0 ≤ t → P t ∈ rowStochastic ℝ S
  add : ∀ s t, 0 ≤ s → 0 ≤ t → P (s + t) = P s * P t
  tendsto : Tendsto P (𝓝[>] 0) (𝓝 1)

namespace IsSemigroup
variable {P : ℝ → Matrix S S ℝ} (h : IsSemigroup P)
include h

lemma contractive : IsContractive P where
  norm_le t ht := norm_stochastic (h.stochastic t ht)
  add := h.add
  tendsto := h.tendsto

lemma isRate (hQ : Tendsto (fun t : ℝ => t⁻¹ • (P t - 1)) (𝓝[>] 0) (𝓝 Q)) : IsRate Q := by
  have he (i j : S) : Tendsto (fun t : ℝ => t⁻¹ * (P t i j - (1 : Matrix S S ℝ) i j)) (𝓝[>] 0)
      (𝓝 (Q i j)) := tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hQ i) j
  refine ⟨fun i j hij => ge_of_tendsto (he i j) ?_, fun i => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have ht : 0 < t := ht
    rw [one_apply_ne hij, sub_zero]
    exact mul_nonneg (inv_nonneg.2 ht.le) ((h.stochastic t ht.le).1 i j)
  · refine tendsto_nhds_unique (tendsto_finsetSum _ fun j _ => he i j)
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [← Finset.mul_sum, Finset.sum_sub_distrib,
      (mem_rowStochastic_iff_sum.1 (h.stochastic t (le_of_lt ht))).2]
    simp [Matrix.one_apply]

/-- Part (b). -/
theorem existsUnique : ∃! Q, IsRate Q ∧ ∀ t, 0 ≤ t → P t = exp (t • Q) := by
  obtain ⟨Q, hQ⟩ := h.contractive.exists_limit
  refine ⟨Q, ⟨h.isRate hQ, fun t ht => h.contractive.eq_exp hQ ht⟩, fun R ⟨_, hR⟩ => ?_⟩
  refine tendsto_nhds_unique ?_ hQ
  have d : HasDerivAt (fun t : ℝ => exp (t • R)) (exp ((0 : ℝ) • R) * R) 0 :=
    hasDerivAt_exp_smul_const R 0
  have := d.tendsto_slope_zero_right
  simp only [zero_add, zero_smul, NormedSpace.exp_zero, one_mul] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [hR t (le_of_lt ht)]

end IsSemigroup

end
end Arche.Lessons.Processes.RateMatrices

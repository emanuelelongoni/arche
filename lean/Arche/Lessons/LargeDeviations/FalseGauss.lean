import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.HasLawExists
import Arche.Lessons.LargeDeviations.Coin

/-!
# Rare events and the normal law
-/

open Filter MeasureTheory Set Topology ProbabilityTheory
open scoped ENNReal
open Arche.Lessons.LargeDeviations.RateFunction Arche.Lessons.LargeDeviations.Cramer
  Arche.Lessons.LargeDeviations.Coin

namespace Arche.Lessons.LargeDeviations.FalseGauss

/-- The refuted claim `prob.deviations.false-gauss`: for independent variables with the same law,
all exponential moments, the mean `m` and the variance `s² > 0`, the exponential rate of
`P(M_n ≥ a)` is `(a - m)² / (2 s²)` for every `a > m`. -/
def Claim : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Xs : ℕ → Ω → ℝ),
    iIndepFun Xs P → (∀ i, IdentDistrib (Xs i) (Xs 0) P P) →
    (∀ t : ℝ, Integrable (fun ω ↦ Real.exp (t * Xs 0 ω)) P) → 0 < Var[Xs 0; P] →
    ∀ a : ℝ, ∫ ω, Xs 0 ω ∂P < a →
      Tendsto (fun n : ℕ ↦ (((1 : ℝ) / n : ℝ) : EReal) * ENNReal.log (P {ω | a ≤ avg Xs n ω}))
        atTop (𝓝 ((-((a - ∫ ω, Xs 0 ω ∂P) ^ 2 / (2 * Var[Xs 0; P])) : ℝ) : EReal))

/-- The law of a fair coin. -/
noncomputable def fair : Measure ℝ :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac 1 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 0

instance : IsProbabilityMeasure fair := ⟨by simp [fair, ENNReal.inv_two_add_inv_two]⟩

/-- There are independent tosses of a fair coin. -/
lemma exists_tosses : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (Xs : ℕ → Ω → ℝ),
    IsProbabilityMeasure P ∧ iIndepFun Xs P ∧ (∀ i, IdentDistrib (Xs i) (Xs 0) P P) ∧
      IsCoin (Xs 0) P (1 / 2) := by
  obtain ⟨Ω, hΩ, P, Xs, hm, hlaw, hind, hP⟩ := exists_iid ℕ fair
  have h2 : ENNReal.ofReal (1 / 2) = 2⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; simp
  refine ⟨Ω, hΩ, P, Xs, hP, hind, fun i ↦ (hlaw i).identDistrib (hlaw 0), (hm 0).aemeasurable,
    ?_, ?_⟩
  · have := (hlaw 0).map_eq
    have h3 : P.map (Xs 0) {1} = 2⁻¹ := by rw [this]; simp [fair]
    rw [Measure.map_apply (hm 0) (measurableSet_singleton _)] at h3
    rw [h2, ← h3]; rfl
  · have := (hlaw 0).map_eq
    have h3 : P.map (Xs 0) {0} = 2⁻¹ := by rw [this]; simp [fair]
    rw [Measure.map_apply (hm 0) (measurableSet_singleton _)] at h3
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, h2, ← h3]; rfl

section Fair

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}

/-- The variance is `1 / 4`, because `X² = X`. -/
lemma fair_variance (hc : IsCoin X P (1 / 2)) : Var[X; P] = 1 / 4 := by
  have hae : ∀ᵐ ω ∂P, X ω ∈ ({1, 0} : Set ℝ) :=
    ae_of_ae_map hc.aemeasurable (hc.ae_mem (by norm_num) (by norm_num))
  have hmem : MemLp X 2 P := MemLp.of_bound hc.aemeasurable.aestronglyMeasurable 1 (by
    filter_upwards [hae] with ω hω
    rcases hω with h | h <;> rw [h] <;> simp)
  have hsq : ∫ ω, (X ^ 2) ω ∂P = ∫ ω, X ω ∂P := integral_congr_ae (by
    filter_upwards [hae] with ω hω
    have h : X ω = 1 ∨ X ω = 0 := hω
    rcases h with h | h <;> simp [h])
  rw [variance_eq_sub hmem, hsq, hc.mean (by norm_num) (by norm_num)]
  norm_num

/-- `M_n ≥ 1` means that all results are `1`, so the probability is `2 ^ (-n)`. -/
lemma fair_prob {Xs : ℕ → Ω → ℝ} (hind : iIndepFun Xs P)
    (hid : ∀ i, IdentDistrib (Xs i) (Xs 0) P P) (hc : IsCoin (Xs 0) P (1 / 2)) {n : ℕ}
    (hn : 0 < n) : P {ω | 1 ≤ avg Xs n ω} = 2⁻¹ ^ n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := all_ones hc (by norm_num) (by norm_num) hind hid n
  rw [show ENNReal.ofReal (1 / 2) = 2⁻¹ by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; simp] at h1
  rw [← h1]
  congr 1
  ext ω
  change 1 ≤ (∑ i ∈ Finset.range n, Xs i ω) / n ↔ (n : ℝ) ≤ _
  rw [le_div_iff₀ hn', one_mul]

/-- So the limit is `-ln 2`. -/
lemma fair_limit {Xs : ℕ → Ω → ℝ} (hind : iIndepFun Xs P)
    (hid : ∀ i, IdentDistrib (Xs i) (Xs 0) P P) (hc : IsCoin (Xs 0) P (1 / 2)) :
    Tendsto (fun n : ℕ ↦ (((1 : ℝ) / n : ℝ) : EReal) * ENNReal.log (P {ω | 1 ≤ avg Xs n ω}))
      atTop (𝓝 ((-Real.log 2 : ℝ) : EReal)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have h2 : ENNReal.log (2⁻¹ : ℝ≥0∞) = ((-Real.log 2 : ℝ) : EReal) := by
    rw [ENNReal.log_inv, EReal.coe_neg, ← ENNReal.log_ofReal_of_pos (by norm_num)]; simp
  rw [fair_prob hind hid hc hn, ENNReal.log_pow, h2]
  change _ = _ * (((n : ℝ) : EReal) * _)
  rw [← EReal.coe_mul, ← EReal.coe_mul]
  congr 1
  field_simp

end Fair

/-- The two rates agree up to terms of higher order: the difference is at most
`11 (a - 1 / 2) ^ 4` near `1 / 2`. -/
lemma D_near_half {a : ℝ} (ha : |a - 1 / 2| ≤ 1 / 4) :
    |D (1 / 2) a - 2 * (a - 1 / 2) ^ 2| ≤ 11 * (a - 1 / 2) ^ 4 := by
  obtain ⟨h1, h2⟩ := abs_le.1 ha
  obtain ⟨u, hu, hu01, hD⟩ := D_taylor (p := 1 / 2) (x := a) (by norm_num) (by norm_num)
    ⟨by linarith, by linarith⟩
  have h3 : |u - 1 / 2| ≤ |a - 1 / 2| := abs_sub_left_of_mem_uIcc hu
  have h4 : (u - 1 / 2) ^ 2 ≤ (a - 1 / 2) ^ 2 := sq_le_sq.2 h3
  have h5 : (a - 1 / 2) ^ 2 ≤ 1 / 16 := by nlinarith
  have hpos : 0 < u * (1 - u) := mul_pos hu01.1 (by linarith [hu01.2])
  have e : D (1 / 2) a - 2 * (a - 1 / 2) ^ 2
      = 2 * (u - 1 / 2) ^ 2 / (u * (1 - u)) * (a - 1 / 2) ^ 2 := by
    have hu0 := hu01.1.ne'
    have hu1 : 1 - u ≠ 0 := by linarith [hu01.2]
    rw [hD]; field_simp; ring
  rw [e, abs_of_nonneg (by positivity)]
  have h6 : 2 * (u - 1 / 2) ^ 2 / (u * (1 - u)) ≤ 11 * (a - 1 / 2) ^ 2 := by
    rw [div_le_iff₀ hpos]
    have : 3 / 16 ≤ u * (1 - u) := by nlinarith
    nlinarith [sq_nonneg (a - 1 / 2)]
  calc _ ≤ 11 * (a - 1 / 2) ^ 2 * (a - 1 / 2) ^ 2 := by gcongr
    _ = _ := by ring

/-- prob.deviations.false-gauss.witness. The claim is false. For independent tosses of a fair coin
and `a = 1` the claimed rate is `1 / 2`, but `P(M_n ≥ 1) = 2 ^ (-n)` and the limit is `-ln 2`; for
`a > 1` the probability is `0`, while the claimed limit is a real number. What is true: the rate is
`D(a) ≥ 2 (a - 1 / 2)²`, the right side is the rate of the normal law, both rates have the second
derivative `4` at `1 / 2`, and they agree up to terms of higher order. -/
theorem falseGauss :
    ¬ Claim ∧
    (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Xs : ℕ → Ω → ℝ),
      iIndepFun Xs P → (∀ i, IdentDistrib (Xs i) (Xs 0) P P) → IsCoin (Xs 0) P (1 / 2) →
      ∫ ω, Xs 0 ω ∂P = 1 / 2 ∧ Var[Xs 0; P] = 1 / 4 ∧
      (1 - ∫ ω, Xs 0 ω ∂P) ^ 2 / (2 * Var[Xs 0; P]) = 1 / 2 ∧
      (∀ n : ℕ, 0 < n → P {ω | 1 ≤ avg Xs n ω} = 2⁻¹ ^ n) ∧
      Tendsto (fun n : ℕ ↦ (((1 : ℝ) / n : ℝ) : EReal) * ENNReal.log (P {ω | 1 ≤ avg Xs n ω}))
        atTop (𝓝 ((-Real.log 2 : ℝ) : EReal)) ∧
      (∀ a : ℝ, 1 < a → ∀ n : ℕ, 0 < n → P {ω | a ≤ avg Xs n ω} = 0) ∧
      ∀ a ∈ Icc (1 / 2 : ℝ) 1,
        Tendsto (fun n : ℕ ↦ (((1 : ℝ) / n : ℝ) : EReal) *
          ENNReal.log (P {ω | a * n ≤ ∑ i ∈ Finset.range n, Xs i ω})) atTop
          (𝓝 ((-D (1 / 2) a : ℝ) : EReal)) ∧
        (a - ∫ ω, Xs 0 ω ∂P) ^ 2 / (2 * Var[Xs 0; P]) = 2 * (a - 1 / 2) ^ 2 ∧
        2 * (a - 1 / 2) ^ 2 ≤ D (1 / 2) a) ∧
    |Real.log 2 - 0.693| < 0.001 ∧
    (deriv (deriv (D (1 / 2))) (1 / 2) = 4 ∧
      deriv (deriv fun a : ℝ ↦ 2 * (a - 1 / 2) ^ 2) (1 / 2) = 4) ∧
    ∀ a : ℝ, |a - 1 / 2| ≤ 1 / 4 → |D (1 / 2) a - 2 * (a - 1 / 2) ^ 2| ≤ 11 * (a - 1 / 2) ^ 4 := by
  have hnum : |Real.log 2 - 0.693| < 0.001 := by
    rw [abs_lt]; constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]
  refine ⟨fun hclaim ↦ ?_, ?_, hnum, ⟨?_, ?_⟩, fun a ha ↦ D_near_half ha⟩
  · obtain ⟨Ω, hΩ, P, Xs, hP, hind, hid, hc⟩ := exists_tosses
    have hm := hc.mean (by norm_num) (by norm_num)
    have hv := fair_variance hc
    have h1 := hclaim Ω P Xs hind hid (fun t ↦ (logMoment_ne_top_iff hc.aemeasurable t).1 (by
      rw [hc.logMoment (by norm_num) (by norm_num)]; exact EReal.coe_ne_top _))
      (by rw [hv]; norm_num) 1 (by rw [hm]; norm_num)
    have h2 := tendsto_nhds_unique h1 (fair_limit hind hid hc)
    rw [EReal.coe_eq_coe_iff, hm, hv] at h2
    have := abs_lt.1 hnum
    norm_num at h2 this
    linarith [this.1]
  · intro Ω _ P _ Xs hind hid hc
    have hm := hc.mean (by norm_num) (by norm_num)
    have hv := fair_variance hc
    refine ⟨hm, hv, by rw [hm, hv]; norm_num, fun n hn ↦ fair_prob hind hid hc hn,
      fair_limit hind hid hc, fun a ha n hn ↦ ?_, fun a ha ↦ ⟨?_, by rw [hm, hv]; ring, ?_⟩⟩
    · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      rw [← above_one hc (by norm_num) (by norm_num) hid hn ha]
      congr 1
      ext ω
      exact le_div_iff₀ hn'
    · exact upper_limit hc (by norm_num) (by norm_num) hind hid ha
    · exact partB (by norm_num) (by norm_num) ⟨by linarith [ha.1], ha.2⟩
  · have h1 : deriv (D (1 / 2)) =ᶠ[𝓝 (1 / 2)]
        fun x ↦ Real.log (x * (1 - 1 / 2) / ((1 - x) * (1 / 2))) := by
      filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)]
        with x hx using (D_hasDerivAt (by norm_num) (by norm_num) hx.1 hx.2).deriv
    rw [h1.deriv_eq, (D'_hasDerivAt (by norm_num) (by norm_num) (by norm_num) (by norm_num)).deriv]
    norm_num
  · have h1 : ∀ a : ℝ, HasDerivAt (fun a : ℝ ↦ 2 * (a - 1 / 2) ^ 2) (4 * (a - 1 / 2)) a := by
      intro a
      refine HasDerivAt.congr_deriv ((((hasDerivAt_id a).sub_const (1 / 2)).pow 2).const_mul 2) ?_
      simp only [id]; ring
    rw [funext fun a ↦ (h1 a).deriv]
    have h2 := ((hasDerivAt_id (1 / 2 : ℝ)).sub_const (1 / 2)).const_mul 4
    exact h2.deriv.trans (by norm_num)

end Arche.Lessons.LargeDeviations.FalseGauss

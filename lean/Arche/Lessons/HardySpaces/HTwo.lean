import Arche.Lessons.HardySpaces.Series
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# The Hilbert space `H²` of `ana.hardy.space`

The coefficients of a power series, the formula `∫ |f_r|² dm = ∑ |a_n|² r^(2n)`, the identification of
`H²` with the square-summable sequences, and the functions `k_a`.
-/

open MeasureTheory Filter Topology Set Metric Complex ComplexConjugate
open scoped ENNReal NNReal Real

namespace Arche.Lessons.HardySpaces.HTwo
noncomputable section

/-- The coefficient `a_n` of a function that is holomorphic on the disc. -/
abbrev co (f : ℂ → ℂ) (n : ℕ) : ℂ := Series.tc f n

variable {f g : ℂ → ℂ} {z : ℂ}

lemma hasSum_co (hf : DifferentiableOn ℂ f D) (hz : z ∈ D) : HasSum (fun n => co f n * z ^ n) (f z) :=
  Series.tc_sum hf hz

/-- `∫ |f_r|² dm = ∑ |a_n|² r^(2n)`. -/
lemma hasSum_sq (hf : DifferentiableOn ℂ f D) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    HasSum (fun n => ‖co f n‖ ^ 2 * r ^ (2 * n)) (∫ ζ, ‖dil f r ζ‖ ^ 2 ∂m) :=
  Series.square_mean (fun _ hz => hasSum_co hf hz) hr.1 hr.2 (cont_dil hf.continuousOn hr)

/-- The coefficients are determined by the function. -/
lemma co_unique (hf : DifferentiableOn ℂ f D) {a : ℕ → ℂ}
    (h : ∀ z ∈ D, HasSum (fun n => a n * z ^ n) (f z)) : co f = a := by
  funext n
  have h1 := Series.coeff_dil (r := 1 / 2) (fun _ hz => hasSum_co hf hz) (by norm_num) (by norm_num) n
  rw [Series.coeff_dil (r := 1 / 2) h (by norm_num) (by norm_num) n] at h1
  simp only [Series.up_nat] at h1
  exact (mul_right_cancel₀ (pow_ne_zero n (by norm_num)) h1).symm

/-- The square of the norm of `H²` is the sum of the squares of the coefficients. -/
lemma hnorm_two (hf : DifferentiableOn ℂ f D) : hnorm 2 f ^ 2 = ∑' n, ‖co f n‖ₑ ^ 2 := by
  have e := hnorm_rpow (p := 2) (by simp) (by simp) hf.continuousOn
  have t (r : ℝ) (hr : r ∈ Ico (0 : ℝ) 1) : ∫⁻ ζ, ‖dil f r ζ‖ₑ ^ (2 : ℝ≥0∞).toReal ∂m =
      ∑' n, ‖co f n‖ₑ ^ 2 * ENNReal.ofReal (r ^ (2 * n)) := by
    have c := cont_dil hf.continuousOn hr
    have h := hasSum_sq hf hr
    have : ∫⁻ ζ, ‖dil f r ζ‖ₑ ^ (2 : ℝ≥0∞).toReal ∂m = ENNReal.ofReal (∫ ζ, ‖dil f r ζ‖ ^ 2 ∂m) := by
      rw [ofReal_integral_eq_lintegral_ofReal (cont_int (by fun_prop))
        (ae_of_all _ fun _ => sq_nonneg _)]
      refine lintegral_congr fun ζ => ?_
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]; simp
    rw [this, ← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
      (fun n => mul_nonneg (sq_nonneg _) (pow_nonneg hr.1 _)) h.summable]
    refine tsum_congr fun n => ?_
    rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have two : hnorm 2 f ^ 2 = hnorm 2 f ^ (2 : ℝ≥0∞).toReal := by simp
  rw [two, e]
  apply le_antisymm
  · refine iSup₂_le fun r hr => ?_
    rw [t r hr]
    refine tsum_le_tsum fun n => mul_le_of_le_one_right' ?_
    simpa using pow_le_one₀ hr.1 hr.2.le
  · rw [tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    have lim : Tendsto (fun r : ℝ => ∑ n ∈ s, ‖co f n‖ₑ ^ 2 * ENNReal.ofReal (r ^ (2 * n)))
        (𝓝[<] 1) (𝓝 (∑ n ∈ s, ‖co f n‖ₑ ^ 2)) := by
      refine tendsto_finsetSum _ fun n _ => ?_
      have : Tendsto (fun r : ℝ => ENNReal.ofReal (r ^ (2 * n))) (𝓝[<] 1) (𝓝 1) := by
        have : Continuous fun r : ℝ => ENNReal.ofReal (r ^ (2 * n)) :=
          ENNReal.continuous_ofReal.comp (by fun_prop)
        simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
      simpa using ENNReal.Tendsto.const_mul this (Or.inr (by simp))
    refine le_of_tendsto lim ?_
    filter_upwards [Ico_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
    refine le_trans ?_ (le_iSup₂ (f := fun (r : ℝ) (_ : r ∈ Ico (0 : ℝ) 1) =>
      ∫⁻ ζ, ‖dil f r ζ‖ₑ ^ (2 : ℝ≥0∞).toReal ∂m) r hr)
    rw [t r hr]
    exact sum_le_tsum s

/-- The Hilbert space of the square-summable sequences. -/
abbrev L := lp (fun _ : ℕ => ℂ) 2

/-- The function with given coefficients. -/
def fn (a : ℕ → ℂ) (z : ℂ) : ℂ := ∑' n, a n * z ^ n

lemma fn_sum {a : ℕ → ℂ} {B : ℝ} (hB : ∀ n, ‖a n‖ ≤ B) (hz : z ∈ D) :
    HasSum (fun n => a n * z ^ n) (fn a z) := by
  refine Summable.hasSum (Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (norm_nonneg z) (mem_D.mp hz)).mul_left B) fun n => ?_)
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (hB n) (by positivity)

lemma fn_hol {a : ℕ → ℂ} {B : ℝ} (hB : ∀ n, ‖a n‖ ≤ B) : DifferentiableOn ℂ (fn a) D := by
  intro z hz
  obtain ⟨r,h1,h2⟩ := exists_between (mem_D.mp hz)
  have r0 := (norm_nonneg z).trans_lt h1
  refine ((differentiableOn_tsum_of_summable_norm
    ((summable_geometric_of_lt_one r0.le h2).mul_left B) (fun n => by fun_prop) isOpen_ball
    fun n w hw => ?_).differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr h1))).differentiableWithinAt
  rw [norm_mul, norm_pow]
  have := (mem_ball_zero_iff.mp hw).le
  exact mul_le_mul (hB n) (pow_le_pow_left₀ (norm_nonneg w) this n) (by positivity)
    ((norm_nonneg _).trans (hB n))

lemma co_fn {a : ℕ → ℂ} {B : ℝ} (hB : ∀ n, ‖a n‖ ≤ B) : co (fn a) = a :=
  co_unique (fn_hol hB) fun _ hz => fn_sum hB hz

lemma bdd (x : L) (n : ℕ) : ‖x n‖ ≤ ‖x‖ := lp.norm_apply_le_norm (by simp) x n

lemma sq_sum (x : L) : HasSum (fun n => ‖x n‖ ^ 2) (‖x‖ ^ 2) := by
  simpa using lp.hasSum_norm (p := 2) (by simp) x

lemma esum (x : L) : ∑' n, ‖x n‖ₑ ^ 2 = ‖x‖ₑ ^ 2 := by
  have h := sq_sum x
  have : ‖x‖ₑ ^ 2 = ENNReal.ofReal (‖x‖ ^ 2) := by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [this, ← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun n => sq_nonneg _) h.summable]
  exact tsum_congr fun n => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

lemma sq_inj {a b : ℝ≥0∞} (h : a ^ 2 = b ^ 2) : a = b :=
  (ENNReal.pow_right_strictMono two_ne_zero).injective h

/-- A square-summable sequence belongs to a function in `H²` with the same norm. -/
lemma hnorm_fn (x : L) : hnorm 2 (fn x) = ‖x‖ₑ := by
  apply sq_inj
  rw [hnorm_two (fn_hol (bdd x)), co_fn (bdd x), esum]

lemma memH_fn (x : L) : MemH 2 (fn x) := ⟨fn_hol (bdd x), by rw [hnorm_fn]; simp⟩

/-- The coefficients of a function in `H²`, as a square-summable sequence. -/
def toL (f : ℂ → ℂ) (hf : MemH 2 f) : L := ⟨co f, by
  refine memℓp_gen ?_
  have h : ∑' n, ‖co f n‖ₑ ^ 2 ≠ ∞ := by
    rw [← hnorm_two hf.1]; exact ENNReal.pow_ne_top hf.2.ne
  simpa [ENNReal.toReal_pow] using ENNReal.summable_toReal h⟩

lemma fn_toL (hf : MemH 2 f) (hz : z ∈ D) : fn (toL f hf) z = f z := (hasSum_co hf.1 hz).tsum_eq

lemma norm_toL (hf : MemH 2 f) : ‖toL f hf‖ₑ = hnorm 2 f := by
  apply sq_inj
  rw [hnorm_two hf.1, ← esum]; rfl

lemma ext_fn {x y : L} (h : ∀ z ∈ D, fn x z = fn y z) : x = y := by
  ext n
  rw [← co_fn (bdd x), co_unique (a := y) (fn_hol (bdd x)) fun z hz => h z hz ▸ fn_sum (bdd y) hz]

lemma fn_add (x y : L) (hz : z ∈ D) : fn (x + y : L) z = fn x z + fn y z := by
  rw [← ((fn_sum (bdd x) hz).add (fn_sum (bdd y) hz)).tsum_eq]
  exact tsum_congr fun n => by simp [add_mul]

lemma fn_smul (c : ℂ) (x : L) (hz : z ∈ D) : fn (c • x : L) z = c * fn x z := by
  rw [← ((fn_sum (bdd x) hz).mul_left c).tsum_eq]
  exact tsum_congr fun n => by simp [mul_assoc]

/-- The function `k_a`. -/
def ker (a : ℂ) (ha : a ∈ D) : L := ⟨fun n => conj a ^ n, by
  refine memℓp_gen ?_
  have : ‖a‖ ^ 2 < 1 := by nlinarith [mem_D.mp ha, norm_nonneg a]
  simpa [← pow_mul, mul_comm] using summable_geometric_of_lt_one (sq_nonneg ‖a‖) this⟩

lemma fn_ker {a : ℂ} (ha : a ∈ D) (hz : z ∈ D) : fn (ker a ha) z = 1 / (1 - conj a * z) := by
  have : ‖conj a * z‖ < 1 := by
    rw [norm_mul, norm_conj]
    nlinarith [mem_D.mp ha, mem_D.mp hz, norm_nonneg a, norm_nonneg z]
  rw [one_div, ← tsum_geometric_of_norm_lt_one this]
  exact tsum_congr fun n => by simp [ker, mul_pow]

/-- `⟨f, k_a⟩ = f(a)`. Mathlib's inner product is linear in the second argument. -/
lemma inner_ker {a : ℂ} (ha : a ∈ D) (x : L) : inner ℂ (ker a ha) x = fn x a := by
  rw [lp.inner_eq_tsum]
  exact tsum_congr fun n => by simp [ker]

end
end Arche.Lessons.HardySpaces.HTwo

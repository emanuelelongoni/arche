import Arche.Lessons.Statistics.SteinLemma
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Moments.Variance

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
open Arche.Lessons.Statistics.Defs Arche.Lessons.Statistics.SteinLemma
noncomputable section
namespace Arche.Lessons.Statistics.SteinParadox

/-- The normal law with the mean `m` and the variance `σ²`. -/
abbrev normal (m σ : ℝ) : Measure ℝ := gaussianReal m (σ ^ 2).toNNReal

/-- The law of `X`: independent normal coordinates. -/
abbrev law {d : ℕ} (θ : Fin d → ℝ) (σ : ℝ) : Measure (Fin d → ℝ) := Measure.pi fun i => normal (θ i) σ

/-- The square `|x|²` of the Euclidean length. -/
def nsq {d : ℕ} (x : Fin d → ℝ) : ℝ := ∑ i, x i ^ 2

open Classical in
/-- The estimator of James and Stein. -/
def delta {d : ℕ} (σ : ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  if x = 0 then 0 else (1 - (d - 2) * σ ^ 2 / nsq x) • x

variable {d : ℕ} {θ : Fin d → ℝ} {σ : ℝ}

lemma nsq_nonneg (x : Fin d → ℝ) : 0 ≤ nsq x := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma sq_le_nsq (x : Fin d → ℝ) (i : Fin d) : x i ^ 2 ≤ nsq x :=
  Finset.single_le_sum (f := fun i => x i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

lemma nsq_eq_zero {x : Fin d → ℝ} : nsq x = 0 ↔ x = 0 := by
  unfold nsq
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _]
  simp [funext_iff]

lemma nsq_measurable : Measurable (nsq (d := d)) := by unfold nsq; fun_prop

/-- The point `0` has the probability `0`. -/
lemma zero_null (hσ : 0 < σ) (hd : 1 ≤ d) (θ : Fin d → ℝ) : law θ σ {0} = 0 := by
  rw [Measure.pi_singleton]
  refine Finset.prod_eq_zero (Finset.mem_univ ⟨0, hd⟩) ?_
  rw [(gaussian_density hσ _).law _ (measurableSet_singleton _), Measure.restrict_singleton]
  simp

/-- A coordinate lies in an interval of the length `2c` with at most the probability `2c/(σ√(2π))`. -/
lemma interval_le (hσ : 0 < σ) (m : ℝ) (c : ℝ) :
    normal m σ (Icc (-c) c) ≤ ENNReal.ofReal (1 / (σ * √(2 * Real.pi)) * (2 * c)) := by
  rw [(gaussian_density hσ m).law _ measurableSet_Icc]
  calc _ ≤ ∫⁻ _ in Icc (-c) c, ENNReal.ofReal (1 / (σ * √(2 * Real.pi))) := by
        refine lintegral_mono fun z => ENNReal.ofReal_le_ofReal ?_
        unfold f
        refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity)
    _ = _ := by
        rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

/-- The cube with the side `2 · 2^{-j}`. -/
def cube (d j : ℕ) : Set (Fin d → ℝ) := univ.pi fun _ => Icc (-(1 / 2 : ℝ) ^ j) ((1 / 2) ^ j)

lemma cube_measurable (j : ℕ) : MeasurableSet (cube d j) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Icc

lemma cube_le (hσ : 0 < σ) (θ : Fin d → ℝ) (j : ℕ) :
    law θ σ (cube d j) ≤ ENNReal.ofReal ((1 / (σ * √(2 * Real.pi)) * (2 * (1 / 2) ^ j)) ^ d) := by
  rw [cube, Measure.pi_pi, ENNReal.ofReal_pow (by positivity)]
  calc _ ≤ ∏ _i : Fin d, ENNReal.ofReal (1 / (σ * √(2 * Real.pi)) * (2 * (1 / 2) ^ j)) :=
        Finset.prod_le_prod fun i _ => interval_le hσ _ _
    _ = _ := by simp

/-- Layers: if `0 < |x| ≤ 1`, then `x` lies in some cube with `|x|⁻² < 4^(j+1)`. -/
lemma layer {x : Fin d → ℝ} (h0 : 0 < nsq x) (h1 : nsq x ≤ 1) :
    ∃ j : ℕ, x ∈ cube d j ∧ 1 / nsq x < 4 ^ (j + 1) := by
  obtain ⟨j, hl, hu⟩ := exists_nat_pow_near_of_lt_one (x := nsq x) (y := 1 / 4) h0 h1
    (by norm_num) (by norm_num)
  refine ⟨j, fun i _ => ?_, ?_⟩
  · have : x i ^ 2 ≤ ((1 / 2 : ℝ) ^ j) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]
      exact ((sq_le_nsq x i).trans hu).trans_eq (by norm_num)
    have := abs_le_of_sq_le_sq this (by positivity)
    exact abs_le.1 this
  · rw [div_lt_iff₀ h0]
    rw [div_pow, one_pow, div_lt_iff₀ (by positivity)] at hl
    linarith

/-- Step 1: `E |X|⁻²` is finite. -/
lemma finite (hσ : 0 < σ) (hd : 3 ≤ d) (θ : Fin d → ℝ) :
    Integrable (fun x => 1 / nsq x) (law θ σ) := by
  refine ⟨(measurable_const.div nsq_measurable).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun x => div_nonneg zero_le_one (nsq_nonneg x))]
  let b := 1 / (σ * √(2 * Real.pi))
  have hb : 0 < b := by positivity
  have pt (x : Fin d → ℝ) : ENNReal.ofReal (1 / nsq x) ≤
      1 + ∑' j : ℕ, (cube d j).indicator (fun _ => ENNReal.ofReal (4 ^ (j + 1))) x := by
    rcases (nsq_nonneg x).eq_or_lt with h | h
    · simp [← h]
    · by_cases h1 : nsq x ≤ 1
      · obtain ⟨j, hj, hl⟩ := layer h h1
        refine le_trans ?_ ((le_tsum _ j).trans le_add_self)
        rw [indicator_of_mem hj]
        exact ENNReal.ofReal_le_ofReal hl.le
      · refine le_trans ?_ le_self_add
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal ((div_le_one h).2 (not_le.1 h1).le)
  refine (lintegral_mono pt).trans_lt ?_
  rw [lintegral_add_left measurable_const, lintegral_tsum fun j =>
    (measurable_const.indicator (cube_measurable j)).aemeasurable]
  refine ENNReal.add_lt_top.2 ⟨by simp, ?_⟩
  have le (j : ℕ) : ∫⁻ x, (cube d j).indicator (fun _ => ENNReal.ofReal (4 ^ (j + 1))) x ∂law θ σ ≤
      ENNReal.ofReal (4 * (2 * b) ^ d * (4 / 2 ^ d) ^ j) := by
    rw [lintegral_indicator_const (cube_measurable j)]
    refine (mul_le_mul_right (cube_le hσ θ j) _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    change _ * (b * (2 * (1 / 2) ^ j)) ^ d = _
    rw [show (4 / 2 ^ d : ℝ) ^ j = 4 ^ j * ((1 / 2) ^ j) ^ d by
      rw [← pow_mul, mul_comm j d, pow_mul, ← mul_pow, div_pow 1 2 d, one_pow, mul_one_div]]
    ring
  refine (tsum_le_tsum le).trans_lt ?_
  have sm : Summable fun j : ℕ => 4 * (2 * b) ^ d * (4 / 2 ^ d : ℝ) ^ j := by
    refine (summable_geometric_of_lt_one (by positivity) ?_).mul_left _
    rw [div_lt_one (by positivity)]
    calc (4 : ℝ) < 2 ^ 3 := by norm_num
      _ ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hd
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) sm]
  exact ENNReal.ofReal_lt_top

/-- Step 1: `E |X|⁻²` is positive. -/
lemma positive (hσ : 0 < σ) (hd : 3 ≤ d) (θ : Fin d → ℝ) : 0 < ∫ x, 1 / nsq x ∂law θ σ := by
  rw [integral_pos_iff_support_of_nonneg (fun x => div_nonneg zero_le_one (nsq_nonneg x))
    (finite hσ hd θ)]
  have e : (Function.support fun x : Fin d → ℝ => 1 / nsq x) = {0}ᶜ := by
    ext x; simp [nsq_eq_zero]
  rw [e, prob_compl_eq_one_iff (measurableSet_singleton 0) |>.2 (zero_null hσ (by omega) θ)]
  exact one_pos

/-- The function `h(x) = x/|x|²`, with `h(0) = 0`. -/
def h (x : Fin d → ℝ) (i : Fin d) : ℝ := x i / nsq x

/-- `|h|² = |x|⁻²`. -/
lemma sum_h_sq (x : Fin d → ℝ) : ∑ i, h x i ^ 2 = 1 / nsq x := by
  simp_rw [h, div_pow]
  rw [← Finset.sum_div]
  change nsq x / _ = _
  rcases eq_or_ne (nsq x) 0 with e | e
  · simp [e]
  · field_simp

lemma h_measurable (i : Fin d) : Measurable fun x : Fin d → ℝ => h x i :=
  (measurable_pi_apply i).div nsq_measurable

lemma h_memLp (hσ : 0 < σ) (hd : 3 ≤ d) (θ : Fin d → ℝ) (i : Fin d) :
    MemLp (fun x => h x i) 2 (law θ σ) := by
  refine (memLp_two_iff_integrable_sq (h_measurable i).aestronglyMeasurable).2 ?_
  refine (finite hσ hd θ).mono' ((h_measurable i).pow_const 2).aestronglyMeasurable
    (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sum_h_sq]
  exact Finset.single_le_sum (f := fun i => h x i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

lemma dev_memLp (θ : Fin d → ℝ) (σ : ℝ) (i : Fin d) :
    MemLp (fun x : Fin d → ℝ => x i - θ i) 2 (law θ σ) := by
  have := ((memLp_id_gaussianReal (μ := θ i) (v := (σ ^ 2).toNNReal) 2).sub (memLp_const (θ i)))
  exact this.comp_measurePreserving (measurePreserving_eval (fun i => normal (θ i) σ) i)

/-- The partial derivative of `h_i` in `x_i`. -/
def dh (x : Fin d → ℝ) (i : Fin d) : ℝ := 1 / nsq x - 2 * x i ^ 2 / nsq x ^ 2

lemma dh_measurable (i : Fin d) : Measurable fun x : Fin d → ℝ => dh x i :=
  (measurable_const.div nsq_measurable).sub
    ((((measurable_pi_apply i).pow_const 2).const_mul 2).div (nsq_measurable.pow_const 2))

/-- The bound `3/(t²+r)`, for all denominators. -/
lemma three {u q : ℝ} (hu : 0 ≤ u) (hq : u ≤ q) : |1 / q - 2 * u / q ^ 2| ≤ 3 * (1 / q) := by
  have q0 := hu.trans hq
  rcases q0.eq_or_lt with e | e
  · simp [← e]
  · have a : 0 ≤ 1 / q := by positivity
    have b : 0 ≤ 2 * u / q ^ 2 := by positivity
    have c : 2 * u / q ^ 2 ≤ 2 * (1 / q) := by
      rw [div_le_iff₀ (by positivity)]; field_simp; exact hq
    rw [abs_le]; constructor <;> linarith

lemma dh_integrable (hσ : 0 < σ) (hd : 3 ≤ d) (θ : Fin d → ℝ) (i : Fin d) :
    Integrable (fun x => dh x i) (law θ σ) :=
  ((finite hσ hd θ).const_mul 3).mono' (dh_measurable i).aestronglyMeasurable
    (.of_forall fun x => three (sq_nonneg _) (sq_le_nsq x i))

/-- Step 2 for one variable: Stein's lemma for `t/(t²+r)` with `r > 0`. -/
lemma oneVariable (hσ : 0 < σ) (m : ℝ) {r : ℝ} (hr : 0 < r) :
    ∫ t, (t - m) * (t / (t ^ 2 + r)) ∂normal m σ =
      σ ^ 2 * ∫ t, (1 / (t ^ 2 + r) - 2 * t ^ 2 / (t ^ 2 + r) ^ 2) ∂normal m σ := by
  have ne (t : ℝ) : t ^ 2 + r ≠ 0 := by positivity
  have hd (t : ℝ) : HasDerivAt (fun t => t / (t ^ 2 + r))
      (1 / (t ^ 2 + r) - 2 * t ^ 2 / (t ^ 2 + r) ^ 2) t := by
    have q : HasDerivAt (fun t : ℝ => t / (t ^ 2 + r))
        ((1 * (t ^ 2 + r) - t * ((2 : ℕ) * t ^ (2 - 1))) / (t ^ 2 + r) ^ 2) t :=
      (hasDerivAt_id' t).div ((hasDerivAt_pow 2 t).add_const r) (ne t)
    refine q.congr_deriv ?_
    have := ne t
    field_simp; push_cast; ring
  have hD : deriv (fun t => t / (t ^ 2 + r)) =
      fun t => 1 / (t ^ 2 + r) - 2 * t ^ 2 / (t ^ 2 + r) ^ 2 := funext fun t => (hd t).deriv
  have hc : Continuous fun t : ℝ => 1 / (t ^ 2 + r) - 2 * t ^ 2 / (t ^ 2 + r) ^ 2 := by
    have c1 : Continuous fun t : ℝ => t ^ 2 + r := by fun_prop
    have c2 : Continuous fun t : ℝ => 2 * t ^ 2 := by fun_prop
    exact (continuous_const.div c1 ne).sub (c2.div (c1.pow 2) fun t => pow_ne_zero 2 (ne t))
  have := (steinLemma hσ (gaussian_density hσ m) (g := fun t => t / (t ^ 2 + r))
    (fun t => (hd t).differentiableAt) (by rwa [hD]) (by
      rw [hD]
      refine .of_bound hc.aestronglyMeasurable (3 / r) (.of_forall fun t => ?_)
      refine (three (sq_nonneg t) (by linarith)).trans ?_
      rw [mul_one_div]
      gcongr
      linarith [sq_nonneg t])).2
  rwa [hD] at this

/-- Step 2: Fubini, with the integration over one coordinate first. -/
lemma fubini {k : ℕ} {θ : Fin (k + 1) → ℝ} (i : Fin (k + 1)) {F : (Fin (k + 1) → ℝ) → ℝ}
    (hF : Integrable F (law θ σ)) :
    ∫ x, F x ∂law θ σ = ∫ y, ∫ t, F (i.insertNth t y) ∂normal (θ i) σ
      ∂law (fun j => θ (i.succAbove j)) σ := by
  have mp := (measurePreserving_piFinSuccAbove (fun i => normal (θ i) σ) i).symm
  rw [← mp.integral_comp']
  have hF' := (mp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hF
  exact integral_prod_symm _ hF'

lemma nsq_insert {k : ℕ} (i : Fin (k + 1)) (t : ℝ) (y : Fin k → ℝ) :
    nsq (i.insertNth t y : Fin (k + 1) → ℝ) = t ^ 2 + nsq y := by
  rw [nsq, Fin.sum_univ_succAbove _ i]; simp [nsq]

/-- Step 2: the mixed term of one coordinate. -/
lemma mixed (hσ : 0 < σ) (hd : 3 ≤ d) (θ : Fin d → ℝ) (i : Fin d) :
    Integrable (fun x => (x i - θ i) * h x i) (law θ σ) ∧
      ∫ x, (x i - θ i) * h x i ∂law θ σ = σ ^ 2 * ∫ x, dh x i ∂law θ σ := by
  have I : Integrable (fun x => (x i - θ i) * h x i) (law θ σ) := (dev_memLp θ σ i).integrable_mul (h_memLp hσ hd θ i)
  refine ⟨I, ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  rw [fubini i I, fubini i (dh_integrable hσ hd θ i), ← integral_const_mul]
  have pos : ∀ᵐ y ∂law (fun j => θ (i.succAbove j)) σ, 0 < nsq y := by
    have z := zero_null hσ (by omega : 1 ≤ k) fun j => θ (i.succAbove j)
    rw [measure_eq_zero_iff_ae_notMem] at z
    filter_upwards [z] with y hy
    exact lt_of_le_of_ne (nsq_nonneg y) fun e => hy (nsq_eq_zero.1 e.symm)
  refine integral_congr_ae (pos.mono fun y hy => ?_)
  have := oneVariable hσ (θ i) hy
  simpa [h, dh, nsq_insert] using this

/-- Step 2: the sum of the partial derivatives is `(d-2)/|x|²`. -/
lemma divergence (x : Fin d → ℝ) : ∑ i, dh x i = (d - 2) * (1 / nsq x) := by
  unfold dh
  rw [Finset.sum_sub_distrib, ← Finset.sum_div (f := fun i => 2 * x i ^ 2), ← Finset.mul_sum]
  change _ - 2 * nsq x / _ = _
  rcases eq_or_ne (nsq x) 0 with e | e
  · simp [e]
  · simp; field_simp

/-- Step 2: `E((X-θ)·h(X)) = (d-2) σ² E|X|⁻²`. -/
lemma mixedSum (hσ : 0 < σ) (hd : 3 ≤ d) (θ : Fin d → ℝ) :
    Integrable (fun x => ∑ i, (x i - θ i) * h x i) (law θ σ) ∧
      ∫ x, ∑ i, (x i - θ i) * h x i ∂law θ σ = (d - 2) * σ ^ 2 * ∫ x, 1 / nsq x ∂law θ σ := by
  refine ⟨integrable_finsetSum _ fun i _ => (mixed hσ hd θ i).1, ?_⟩
  rw [integral_finsetSum _ fun i _ => (mixed hσ hd θ i).1]
  simp_rw [(mixed hσ hd θ _).2]
  rw [← Finset.mul_sum, ← integral_finsetSum _ fun i _ => dh_integrable hσ hd θ i]
  simp_rw [divergence]
  rw [integral_const_mul]; ring

/-- The error of `X`. -/
lemma plain (θ : Fin d → ℝ) (σ : ℝ) :
    Integrable (fun x => ∑ i, (x i - θ i) ^ 2) (law θ σ) ∧
      ∫ x, ∑ i, (x i - θ i) ^ 2 ∂law θ σ = d * σ ^ 2 := by
  have I (i : Fin d) := (dev_memLp θ σ i).integrable_sq
  refine ⟨integrable_finsetSum _ fun i _ => I i, ?_⟩
  rw [integral_finsetSum _ fun i _ => I i]
  have e (i : Fin d) : ∫ x, (x i - θ i) ^ 2 ∂law θ σ = σ ^ 2 := by
    refine (integral_comp_eval (μ := fun i => normal (θ i) σ) (i := i)
      (f := fun t => (t - θ i) ^ 2) (by fun_prop)).trans ?_
    have := variance_id_gaussianReal (μ := θ i) (v := (σ ^ 2).toNNReal)
    rw [variance_eq_integral (by fun_prop)] at this
    simpa [sq_nonneg] using this
  simp [e]

lemma delta_sub (x : Fin d → ℝ) (i : Fin d) :
    delta σ x i - θ i = (x i - θ i) - (d - 2) * σ ^ 2 * h x i := by
  unfold delta h
  split_ifs with hx
  · simp [hx]
  · simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- prob.statistics.stein-paradox.proof. Here `nsq x = |x|²`; the point `0`, where `|x|⁻²` is not
defined, has the probability `0`. -/
theorem steinParadox (hd : 3 ≤ d) (hσ : 0 < σ) (θ : Fin d → ℝ) :
    law θ σ {0} = 0 ∧
    Integrable (fun x => 1 / nsq x) (law θ σ) ∧ 0 < ∫ x, 1 / nsq x ∂law θ σ ∧
    Integrable (fun x => ∑ i, (delta σ x i - θ i) ^ 2) (law θ σ) ∧
    ∫ x, ∑ i, (delta σ x i - θ i) ^ 2 ∂law θ σ =
      d * σ ^ 2 - (d - 2) ^ 2 * σ ^ 4 * ∫ x, 1 / nsq x ∂law θ σ ∧
    d * σ ^ 2 - (d - 2) ^ 2 * σ ^ 4 * ∫ x, 1 / nsq x ∂law θ σ < d * σ ^ 2 ∧
    Integrable (fun x => ∑ i, (x i - θ i) ^ 2) (law θ σ) ∧
    d * σ ^ 2 = ∫ x, ∑ i, (x i - θ i) ^ 2 ∂law θ σ := by
  have fin := finite hσ hd θ
  have pos := positive hσ hd θ
  obtain ⟨i1, e1⟩ := plain θ σ
  obtain ⟨i2, e2⟩ := mixedSum hσ hd θ
  set a : ℝ := (d - 2) * σ ^ 2 with ha
  have e : (fun x => ∑ i, (delta σ x i - θ i) ^ 2) = fun x =>
      (∑ i, (x i - θ i) ^ 2 - 2 * a * ∑ i, (x i - θ i) * h x i) + a ^ 2 * (1 / nsq x) := by
    funext x
    rw [← sum_h_sq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [delta_sub]; ring
  have i3 : Integrable (fun x : Fin d → ℝ => ∑ i, (x i - θ i) ^ 2 - 2 * a * ∑ i, (x i - θ i) * h x i)
      (law θ σ) := i1.sub (i2.const_mul _)
  have d2 : (0 : ℝ) < d - 2 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  refine ⟨zero_null hσ (by omega) θ, fin, pos, ?_, ?_, ?_, i1, e1.symm⟩
  · rw [e]; exact i3.add (fin.const_mul _)
  · rw [e, integral_add i3 (fin.const_mul _), integral_sub i1 (i2.const_mul _), integral_const_mul,
      integral_const_mul, e1, e2, ha]
    ring
  · have : 0 < (d - 2 : ℝ) ^ 2 * σ ^ 4 * ∫ x, 1 / nsq x ∂law θ σ := by positivity
    linarith

end Arche.Lessons.Statistics.SteinParadox

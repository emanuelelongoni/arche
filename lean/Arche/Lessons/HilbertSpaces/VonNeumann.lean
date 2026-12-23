import Mathlib
import Arche.Lessons.HilbertSpaces.PoissonOperator

/-!
The inequality of von Neumann, by the mean over the circle with the positive weights `K(w)`.
-/

noncomputable section
open scoped InnerProductSpace ComplexConjugate Polynomial
open Complex Filter Topology MeasureTheory intervalIntegral
namespace Arche.Lessons.HilbertSpaces.VonNeumann
open PoissonOperator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {T : H →L[ℂ] H}

/-- The point `w = e^{it}`. -/
def point (t : ℝ) : ℂ := exp (t * I)

/-- The mean over the circle, `(2π)⁻¹ ∫₀^{2π} F(e^{it}) dt`. -/
def mean (F : ℂ → ℂ) : ℂ := (2 * Real.pi : ℂ)⁻¹ * ∫ t in (0 : ℝ)..2 * Real.pi, F (point t)

lemma normPoint (t : ℝ) : ‖point t‖ = 1 := norm_exp_ofReal_mul_I t

lemma continuousPoint : Continuous point := by unfold point; fun_prop

lemma pi2 : (2 * Real.pi : ℂ) ≠ 0 := by
  exact_mod_cast Real.two_pi_pos.ne'

/-- The integral of a wave over a full turn. -/
lemma wave (n : ℤ) : ∫ t in (0 : ℝ)..2 * Real.pi, exp ((n * I) * t) =
    if n = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with h
  · simp [h]
  · have c : (n * I : ℂ) ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr h) I_ne_zero
    rw [integral_exp_mul_complex c]
    have e : exp ((n * I) * (2 * Real.pi : ℝ)) = 1 := by
      rw [← exp_int_mul_two_pi_mul_I n]
      congr 1
      push_cast
      ring
    rw [e]
    simp

/-- Step 2: the integral of `w^j w̄^k` is `0` for `j ≠ k`. -/
lemma waveLeft (j k : ℕ) : mean (fun w => w ^ j * (conj w) ^ k) = if k = j then 1 else 0 := by
  have e (t : ℝ) : point t ^ j * (conj (point t)) ^ k = exp (((j - k : ℤ) * I) * t) := by
    unfold point
    rw [← exp_conj, ← exp_natCast_mul, ← exp_natCast_mul, ← exp_add]
    congr 1
    simp
    ring
  unfold mean
  simp_rw [e]
  rw [wave]
  rcases eq_or_ne k j with rfl | h
  · rw [sub_self, ite_eq_left rfl, ite_eq_left rfl, inv_mul_cancel₀ pi2]
  · rw [ite_eq_right (by omega), ite_eq_right h, mul_zero]

/-- Step 2: the integral of `w^j w^k` is `0` for `k ≥ 1`. -/
lemma waveRight (j k : ℕ) : mean (fun w => w ^ j * w ^ (k + 1)) = 0 := by
  have e (t : ℝ) : point t ^ j * point t ^ (k + 1) = exp (((j + k + 1 : ℤ) * I) * t) := by
    unfold point
    rw [← exp_natCast_mul, ← exp_natCast_mul, ← exp_add]
    congr 1
    push_cast
    ring
  unfold mean
  simp_rw [e]
  rw [wave, ite_eq_right (by omega), mul_zero]

lemma meanMulConst (F : ℂ → ℂ) (c : ℂ) : mean (fun w => F w * c) = mean F * c := by
  unfold mean
  rw [mul_assoc, ← intervalIntegral.integral_mul_const]

/-- Step 2: a series that converges uniformly on the circle is integrated term by term. -/
lemma termwise {g : ℕ → ℂ → ℂ} {u : ℕ → ℝ} (hg : ∀ k, Continuous (g k)) (hu : Summable u)
    (b : ∀ k w, ‖w‖ = 1 → ‖g k w‖ ≤ u k) :
    HasSum (fun k => mean (g k)) (mean fun w => ∑' k, g k w) := by
  refine HasSum.mul_left _ ?_
  refine hasSum_integral_of_dominated_convergence (fun k _ => u k) ?_ ?_ ?_ ?_ ?_
  · exact fun k => ((hg k).comp continuousPoint).aestronglyMeasurable
  · exact fun k => ae_of_all _ fun t _ => b k _ (normPoint t)
  · exact ae_of_all _ fun t _ => hu
  · simp
  · exact ae_of_all _ fun t _ => (hu.of_norm_bounded fun k => b k _ (normPoint t)).hasSum

/-- The function `w ↦ ⟨K(w)x, y⟩` is continuous on the circle. -/
lemma continuousWeight (hT : ‖T‖ < 1) (x y : H) :
    Continuous fun t : ℝ => ⟪y, K T (point t) x⟫_ℂ := by
  have e : (fun t : ℝ => ⟪y, K T (point t) x⟫_ℂ) = fun t =>
      (∑' k : ℕ, (conj (point t)) ^ k * ⟪y, (T ^ k) x⟫_ℂ) +
        ∑' k : ℕ, point t ^ (k + 1) * ⟪y, ((star T) ^ (k + 1)) x⟫_ℂ :=
    funext fun t => pairing hT (normPoint t) x y
  rw [e]
  have c := continuousPoint
  refine (continuous_tsum (fun k => ?_) ((majorant hT).mul_right (‖x‖ * ‖y‖)) fun k t => ?_).add
    (continuous_tsum (fun k => ?_) ((majorantStar hT).mul_right (‖x‖ * ‖y‖)) fun k t => ?_)
  · fun_prop
  · rw [norm_mul, norm_pow, RCLike.norm_conj, normPoint, one_pow, one_mul]
    exact pairBound T x y k
  · fun_prop
  · rw [norm_mul, norm_pow, normPoint, one_pow, one_mul]
    exact pairBound (star T) x y (k + 1)

/-- Step 2 for the polynomial `w^j`, as a fact on two series of numbers: of the terms
`w^j w̄^k a_k` and `w^j w^{k+1} b_k` only `a_j` is left. -/
lemma onlyOne (j : ℕ) {a b : ℕ → ℂ} {u v : ℕ → ℝ} (hu : Summable u) (hv : Summable v)
    (ha : ∀ k, ‖a k‖ ≤ u k) (hb : ∀ k, ‖b k‖ ≤ v k) :
    mean (fun w => w ^ j * ((∑' k : ℕ, (conj w) ^ k * a k) + ∑' k : ℕ, w ^ (k + 1) * b k)) =
      a j := by
  let f (k : ℕ) (w : ℂ) := w ^ j * (conj w) ^ k * a k
  let g (k : ℕ) (w : ℂ) := w ^ j * w ^ (k + 1) * b k
  have bf (k : ℕ) (w : ℂ) (hw : ‖w‖ = 1) : ‖f k w‖ ≤ u k := by
    unfold f
    rw [norm_mul, norm_mul, norm_pow, norm_pow, RCLike.norm_conj, hw, one_pow, one_pow, one_mul,
      one_mul]
    exact ha k
  have bg (k : ℕ) (w : ℂ) (hw : ‖w‖ = 1) : ‖g k w‖ ≤ v k := by
    unfold g
    rw [norm_mul, norm_mul, norm_pow, norm_pow, hw, one_pow, one_pow, one_mul, one_mul]
    exact hb k
  have cf (k : ℕ) : Continuous (f k) :=
    ((continuous_id.pow j).mul (continuous_conj.pow k)).mul continuous_const
  have cg (k : ℕ) : Continuous (g k) :=
    ((continuous_id.pow j).mul (continuous_id.pow (k + 1))).mul continuous_const
  have hf := termwise cf hu bf
  have hg := termwise cg hv bg
  have mf (k : ℕ) : mean (f k) = if k = j then a j else 0 := by
    unfold f
    rw [meanMulConst, waveLeft]
    split_ifs with h <;> simp [h]
  have mg (k : ℕ) : mean (g k) = 0 := by
    unfold g
    rw [meanMulConst, waveRight, zero_mul]
  simp_rw [mf] at hf
  simp_rw [mg] at hg
  have vf := hf.unique (hasSum_ite_eq j (a j))
  have vg := hg.unique hasSum_zero
  have split : mean (fun w => w ^ j * ((∑' k : ℕ, (conj w) ^ k * a k) +
      ∑' k : ℕ, w ^ (k + 1) * b k)) =
      mean (fun w => ∑' k, f k w) + mean (fun w => ∑' k, g k w) := by
    unfold mean
    rw [← mul_add, ← intervalIntegral.integral_add]
    · congr 1
      refine integral_congr fun t _ => ?_
      unfold f g
      simp only [mul_add, ← tsum_mul_left, mul_assoc]
    · exact (continuous_tsum (fun k => (cf k).comp continuousPoint) hu
        fun k t => bf k _ (normPoint t)).intervalIntegrable _ _
    · exact (continuous_tsum (fun k => (cg k).comp continuousPoint) hv
        fun k t => bg k _ (normPoint t)).intervalIntegrable _ _
  rw [split, vf, vg, add_zero]

/-- Step 2 for the polynomial `w^j`: only the term `T^j` is left. -/
lemma meanPower (hT : ‖T‖ < 1) (x y : H) (j : ℕ) :
    mean (fun w => w ^ j * ⟪y, K T w x⟫_ℂ) = ⟪y, (T ^ j) x⟫_ℂ := by
  rw [← onlyOne j (a := fun k => ⟪y, (T ^ k) x⟫_ℂ) (b := fun k => ⟪y, ((star T) ^ (k + 1)) x⟫_ℂ)
    ((majorant hT).mul_right (‖x‖ * ‖y‖)) ((majorantStar hT).mul_right (‖x‖ * ‖y‖))
    (pairBound T x y) fun k => pairBound (star T) x y (k + 1)]
  unfold mean
  congr 1
  refine integral_congr fun t _ => ?_
  change point t ^ j * ⟪y, K T (point t) x⟫_ℂ = _
  rw [pairing hT (normPoint t)]

/-- `ana.hilbert.von-neumann.proof`, step 2:
`⟨p(T)x, y⟩ = (2π)⁻¹ ∫ p(w) ⟨K(w)x, y⟩ dt` with `w = e^{it}`. -/
theorem meanValue (hT : ‖T‖ < 1) (p : ℂ[X]) (x y : H) :
    ⟪y, (Polynomial.aeval T p) x⟫_ℂ = mean fun w => p.eval w * ⟪y, K T w x⟫_ℂ := by
  have int (q : ℂ[X]) : IntervalIntegrable
      (fun t => q.eval (point t) * ⟪y, K T (point t) x⟫_ℂ) volume 0 (2 * Real.pi) :=
    ((q.continuous.comp continuousPoint).mul (continuousWeight hT x y)).intervalIntegrable _ _
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    change ⟪y, (Polynomial.aeval T p) x + (Polynomial.aeval T q) x⟫_ℂ = _
    rw [inner_add_right, hp, hq]
    unfold mean
    rw [← mul_add, ← integral_add (int p) (int q)]
    simp_rw [Polynomial.eval_add, add_mul]
  | monomial j c =>
    rw [Polynomial.aeval_monomial]
    change ⟪y, (algebraMap ℂ (H →L[ℂ] H) c) ((T ^ j) x)⟫_ℂ = _
    rw [Algebra.algebraMap_eq_smul_one]
    change ⟪y, c • (T ^ j) x⟫_ℂ = _
    rw [inner_smul_right, ← meanPower hT x y j]
    unfold mean
    rw [mul_left_comm, ← intervalIntegral.integral_const_mul]
    simp_rw [Polynomial.eval_monomial, mul_assoc]

/-- Step 2 for the polynomial `1`: the mean of `⟨K(w)x, x⟩` is `‖x‖²`. -/
lemma meanOne (hT : ‖T‖ < 1) (x : H) :
    (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..2 * Real.pi, (⟪x, K T (point t) x⟫_ℂ).re = ‖x‖ ^ 2 := by
  have h := meanValue hT 1 x x
  rw [map_one] at h
  change ⟪x, x⟫_ℂ = _ at h
  have e : (fun t : ℝ => (1 : ℂ[X]).eval (point t) * ⟪x, K T (point t) x⟫_ℂ) =
      fun t => (((⟪x, K T (point t) x⟫_ℂ).re : ℝ) : ℂ) := by
    funext t
    rw [Polynomial.eval_one, one_mul]
    exact Complex.ext (by simp) (by simpa using (positive hT (normPoint t) x).2)
  unfold mean at h
  rw [e, intervalIntegral.integral_ofReal, inner_self_eq_norm_sq_to_K] at h
  exact (Complex.ofReal_injective (by push_cast; exact h)).symm

/-- The inequality of Cauchy and Schwarz for an integral over an interval. -/
lemma integralSchwarz {a b : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b) (pa : ∀ t, 0 ≤ a t)
    (pb : ∀ t, 0 ≤ b t) {c : ℝ} (hc : 0 ≤ c) :
    ∫ t in (0 : ℝ)..c, √(a t) * √(b t) ≤ √(∫ t in (0 : ℝ)..c, a t) * √(∫ t in (0 : ℝ)..c, b t) := by
  have mem {f : ℝ → ℝ} (hf : Continuous f) (pf : ∀ t, 0 ≤ f t) :
      MemLp (fun t => √(f t)) (ENNReal.ofReal 2) (volume.restrict (Set.Ioc 0 c)) := by
    have : ENNReal.ofReal 2 = 2 := by norm_num
    rw [this, memLp_two_iff_integrable_sq (by fun_prop)]
    simp_rw [Real.sq_sqrt (pf _)]
    exact (hf.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume.restrict (Set.Ioc 0 c))
    Real.HolderConjugate.two_two (ae_of_all _ fun t => Real.sqrt_nonneg (a t))
    (ae_of_all _ fun t => Real.sqrt_nonneg (b t)) (mem ha pa) (mem hb pb)
  simp_rw [Real.rpow_two, Real.sq_sqrt (pa _), Real.sq_sqrt (pb _), ← Real.sqrt_eq_rpow] at h
  simpa only [integral_of_le hc] using h

/-- `ana.hilbert.von-neumann.proof`, step 3: the inequality for `‖T‖ < 1`. -/
theorem strict (hT : ‖T‖ < 1) (p : ℂ[X]) {m : ℝ} (hm : ∀ w : ℂ, ‖w‖ = 1 → ‖p.eval w‖ ≤ m) :
    ‖Polynomial.aeval T p‖ ≤ m := by
  have m0 : 0 ≤ m := (norm_nonneg _).trans (hm 1 norm_one)
  have form (x y : H) : ‖⟪y, (Polynomial.aeval T p) x⟫_ℂ‖ ≤ m * ‖x‖ * ‖y‖ := by
    let a (t : ℝ) := (⟪x, K T (point t) x⟫_ℂ).re
    let b (t : ℝ) := (⟪y, K T (point t) y⟫_ℂ).re
    have ca : Continuous a := continuous_re.comp (continuousWeight hT x x)
    have cb : Continuous b := continuous_re.comp (continuousWeight hT y y)
    have pos := Real.two_pi_pos
    have inv : (2 * Real.pi)⁻¹ = √(2 * Real.pi)⁻¹ * √(2 * Real.pi)⁻¹ :=
      (Real.mul_self_sqrt (inv_pos.mpr pos).le).symm
    rw [meanValue hT]
    unfold mean
    rw [norm_mul, norm_inv]
    have n : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
      rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl, norm_real,
        Real.norm_of_nonneg pos.le]
    rw [n]
    have first : ‖∫ t in (0 : ℝ)..2 * Real.pi, p.eval (point t) * ⟪y, K T (point t) x⟫_ℂ‖ ≤
        ∫ t in (0 : ℝ)..2 * Real.pi, m * (√(a t) * √(b t)) := by
      refine norm_integral_le_of_norm_le pos.le (ae_of_all _ fun t _ => ?_)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      rw [norm_mul]
      exact mul_le_mul (hm _ (normPoint t)) (cauchySchwarz hT (normPoint t) x y) (norm_nonneg _) m0
    rw [intervalIntegral.integral_const_mul] at first
    have second := integralSchwarz ca cb (fun t => (positive hT (normPoint t) x).1)
      (fun t => (positive hT (normPoint t) y).1) pos.le
    calc _ ≤ (2 * Real.pi)⁻¹ * (m * (√(∫ t in (0 : ℝ)..2 * Real.pi, a t) *
          √(∫ t in (0 : ℝ)..2 * Real.pi, b t))) := by
          refine mul_le_mul_of_nonneg_left (first.trans ?_) (inv_pos.mpr pos).le
          exact mul_le_mul_of_nonneg_left second m0
      _ = m * √((2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..2 * Real.pi, a t) *
          √((2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..2 * Real.pi, b t) := by
          rw [Real.sqrt_mul (inv_pos.mpr pos).le, Real.sqrt_mul (inv_pos.mpr pos).le]
          conv_lhs => rw [inv]
          ring
      _ = m * ‖x‖ * ‖y‖ := by
          rw [show (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..2 * Real.pi, a t = ‖x‖ ^ 2 from meanOne hT x,
            show (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..2 * Real.pi, b t = ‖y‖ ^ 2 from meanOne hT y,
            Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  refine ContinuousLinearMap.opNorm_le_bound _ m0 fun x => ?_
  set z := (Polynomial.aeval T p) x with hz
  have h := form x z
  rw [← hz, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, sq] at h
  rcases (norm_nonneg z).eq_or_lt with e | e
  · rw [← e]; positivity
  · exact le_of_mul_le_mul_right h e

/-- `ana.hilbert.von-neumann.proof`. For a bounded operator `T` with `‖T‖ ≤ 1` on a complex Hilbert
space and a complex polynomial `p`, the maximum `m` of `|p|` on the unit circle exists and
`‖p(T)‖ ≤ m`. The last step replaces `T` by `rT` with `0 < r < 1` and lets `r → 1`. -/
theorem vonNeumann {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (hT : ‖T‖ ≤ 1) (p : ℂ[X]) :
    ∃ m : ℝ, IsGreatest {v : ℝ | ∃ z : ℂ, ‖z‖ = 1 ∧ ‖p.eval z‖ = v} m ∧
      ‖Polynomial.aeval T p‖ ≤ m := by
  obtain ⟨z, hz, h⟩ := (isCompact_sphere (0 : ℂ) 1).exists_isMaxOn
    ⟨1, by simp⟩ (p.continuous.norm.continuousOn)
  have hm : ∀ w : ℂ, ‖w‖ = 1 → ‖p.eval w‖ ≤ ‖p.eval z‖ := fun w hw => h (by simpa using hw)
  refine ⟨‖p.eval z‖, ⟨⟨z, by simpa using hz, rfl⟩, ?_⟩, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact hm w hw
  rcases hT.lt_or_eq with lt | one
  · exact strict lt p hm
  have c : Continuous fun r : ℝ => ‖Polynomial.aeval ((r : ℂ) • T) p‖ := by
    simp_rw [Polynomial.aeval_eq_sum_range]
    fun_prop
  have lim : Tendsto (fun r : ℝ => ‖Polynomial.aeval ((r : ℂ) • T) p‖) (𝓝[<] 1)
      (𝓝 ‖Polynomial.aeval T p‖) := by
    have := (c.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
    simpa using this
  refine le_of_tendsto lim ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
  refine strict ?_ p hm
  rw [norm_smul, one, mul_one, norm_real, Real.norm_of_nonneg hr.1.le]
  exact hr.2

end Arche.Lessons.HilbertSpaces.VonNeumann

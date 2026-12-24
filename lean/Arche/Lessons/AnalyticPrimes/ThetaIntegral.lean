import Arche.Lessons.AnalyticPrimes.ThetaContinuation
import Arche.Lessons.AnalyticPrimes.Newman

namespace Arche.Lessons.AnalyticPrimes.ThetaIntegral
open Real Chebyshev Finset Filter Topology MeasureTheory ThetaContinuation
noncomputable section

def error (t : ℝ) := theta (exp t) * exp (-t) - 1

/-- nt.analytic.theta-integral.proof, boundedness and the finite exponential substitution. -/
theorem substitution :
    (∀ x ≥ (1:ℝ), theta x ≤ x * log 4) ∧ Measurable error ∧
    (∀ t : ℝ, |error t| ≤ log 4 + 1) ∧
    ∀ T : ℝ, (∫ t in (0:ℝ)..T, error t) =
      ∫ x in (1:ℝ)..exp T, (theta x - x) / x^2 := by
  refine ⟨fun x hx => by rw [mul_comm]; exact theta_le_log4_mul_x (by linarith),
    ((theta_mono.measurable.comp measurable_exp).mul
      (measurable_exp.comp measurable_id.neg)).sub measurable_const, ?_, ?_⟩
  · intro t
    have hu := mul_le_mul_of_nonneg_right (theta_le_log4_mul_x (exp_pos t).le) (exp_pos (-t)).le
    rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one] at hu
    unfold error
    rw [abs_le]
    constructor <;> linarith [mul_nonneg (theta_nonneg (exp t)) (exp_pos (-t)).le,
      log_nonneg (show (1:ℝ) ≤ 4 by norm_num)]
  · intro T
    have h := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
      (a := 0) (b := T) (g := fun x => (theta x - x) / x^2)
      continuous_exp.continuousOn (fun t _ => hasDerivAt_exp t) (fun t _ => (exp_pos t).le)
    rw [exp_zero] at h
    rw [← h]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [error, Function.comp_apply, exp_neg]
    field_simp

/-- The function `ln p · x^{-s-1}` for `x ≥ p`, and `0` for `x < p`. -/
private def F (s : ℂ) (n : ℕ) :=
  (Set.Ici (n:ℝ)).indicator (fun x : ℝ => (c n : ℂ) * (x:ℂ) ^ (-s-1))

private lemma count (s : ℂ) {x : ℝ} (hx : 1 ≤ x) :
    ∑' n, F s n x = (theta x : ℂ) * (x:ℂ) ^ (-s-1) := by
  have E (n : ℕ) : x ∈ Set.Ici (n:ℝ) ↔ n ∈ Finset.range (⌊x⌋₊+1) := by
    rw [Set.mem_Ici, ← Nat.le_floor_iff (by linarith), Finset.mem_range, Nat.lt_succ_iff]
  rw [tsum_eq_sum (f := fun n => F s n x) (s := Finset.range (⌊x⌋₊+1)) fun n hn =>
    Set.indicator_of_notMem (mt (E n).mp hn) _]
  have e : ∀ n ∈ Finset.range (⌊x⌋₊+1), F s n x = (c n : ℂ) * (x:ℂ)^(-s-1) := fun n hn =>
    Set.indicator_of_mem ((E n).mpr hn) _
  rw [Finset.sum_congr rfl e, ← Finset.sum_mul, ← Complex.ofReal_sum]
  congr 2
  rw [theta_eq_sum_Icc, Finset.sum_filter, Finset.range_eq_Ico]
  exact Finset.sum_congr (by ext; simp) fun n _ => rfl

private lemma cut {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : ℝ → V) {n : ℕ}
    (hn : 1 ≤ n) : (∫ x in Set.Ici (1:ℝ), (Set.Ici (n:ℝ)).indicator f x) =
      ∫ x in Set.Ioi (n:ℝ), f x := by
  rw [setIntegral_indicator measurableSet_Ici, Set.inter_eq_right.mpr
    (Set.Ici_subset_Ici.mpr (by exact_mod_cast hn)), integral_Ici_eq_integral_Ioi]

/-- `ln p · p^{-s} = s ∫_p^∞ ln p · x^{-s-1} dx`. -/
private lemma single {s : ℂ} (hs : 1 < s.re) (n : ℕ) :
    (c n : ℂ) * (n:ℂ)^(-s) = s * ∫ x in Set.Ici (1:ℝ), F s n x := by
  by_cases h : n.Prime
  · have nz : s ≠ 0 := by rintro rfl; simp at hs; linarith
    unfold F
    rw [cut _ h.one_le, integral_const_mul,
      integral_Ioi_cpow_of_lt (by simp; linarith) (by exact_mod_cast h.pos), sub_add_cancel,
      Complex.ofReal_natCast]
    field_simp
  · simp [F, c, h]

/-- `Φ(s) = s ∫_1^∞ ϑ(x) x^{-s-1} dx`: the sum and the integral are exchanged. -/
theorem mellin {s : ℂ} (hs : 1 < s.re) :
    Φ s = s * ∫ x in Set.Ioi (1:ℝ), (theta x : ℂ) * (x:ℂ)^(-s-1) := by
  have ha : (-s-1).re < -1 := by simp; linarith
  rw [Φ, tsum_congr (single hs), tsum_mul_left, integral_tsum_of_summable_integral_norm,
    setIntegral_congr_fun measurableSet_Ici (fun x hx => count s hx),
    integral_Ici_eq_integral_Ioi]
  · intro n
    exact (((integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr
      (integrableOn_Ioi_cpow_of_lt ha zero_lt_one)).const_mul _).indicator measurableSet_Ici
  · refine ((c_sum hs).div_const s.re).congr fun n => ?_
    by_cases h : n.Prime
    · have pos : (0:ℝ) < n := by exact_mod_cast h.pos
      simp only [F, norm_indicator_eq_indicator_norm]
      rw [cut _ h.one_le, setIntegral_congr_fun measurableSet_Ioi
        (g := fun x : ℝ => c n * x ^ (-s.re-1)) (fun x hx => by
          rw [norm_mul, Complex.norm_of_nonneg (c_nonneg n),
            Complex.norm_cpow_eq_rpow_re_of_pos (pos.trans hx), Complex.sub_re, Complex.neg_re,
            Complex.one_re]), integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) pos,
        sub_add_cancel, neg_div_neg_eq, mul_div_assoc]
    · simp [F, c, h]

/-- The substitution `x = e^t` in the transform. -/
theorem laplace {s : ℂ} (hs : 1 < s.re) :
    Φ s = s * ∫ t in Set.Ioi (0:ℝ), (theta (exp t) : ℂ) * Complex.exp (-s * t) := by
  rw [mellin hs]
  congr 1
  have h := integral_comp_exp_Ioi (fun x : ℝ => (theta x : ℂ) * (x:ℂ)^(-s-1)) 0
  rw [exp_zero] at h
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  have nz : ((exp t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (exp_pos t).ne'
  rw [Complex.real_smul, Complex.cpow_def_of_ne_zero nz, ← Complex.ofReal_log (exp_pos t).le,
    log_exp, Complex.ofReal_exp, mul_left_comm, ← Complex.exp_add]
  congr 2
  ring

/-- The transform of the error `f(t) = ϑ(e^t)e^{-t} - 1`, for `Re z > 0`. -/
theorem transform {z : ℂ} (hz : 0 < z.re) :
    ∫ t in Set.Ioi (0:ℝ), (error t : ℂ) * Complex.exp (-z * t) =
      1 / (z+1) * (Φ (z+1) - 1/z - 1) := by
  obtain ⟨-, me, be, -⟩ := substitution
  have hz' : (-z).re < 0 := by simpa using hz
  have I1 := integrableOn_exp_mul_complex_Ioi hz' 0
  have I2 : IntegrableOn (fun t : ℝ => (error t : ℂ) * Complex.exp (-z * t)) (Set.Ioi 0) :=
    Integrable.bdd_mul I1 (Complex.measurable_ofReal.comp me).aestronglyMeasurable
      (Eventually.of_forall fun t => by
        rw [Complex.norm_real]; exact be t)
  have hs : 1 < (z+1).re := by simpa using hz
  have nz : z ≠ 0 := by rintro rfl; simp at hz
  have nz1 : z + 1 ≠ 0 := by intro h; rw [h] at hs; simp at hs; linarith
  have e : ∀ t : ℝ, (theta (exp t) : ℂ) * Complex.exp (-(z+1) * t) =
      (error t : ℂ) * Complex.exp (-z * t) + Complex.exp (-z * t) := by
    intro t
    have : Complex.exp (-(z+1) * t) = Complex.exp (-t) * Complex.exp (-z * t) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [this, error]
    push_cast
    ring
  have L := laplace hs
  simp_rw [e] at L
  rw [integral_add I2 I1, integral_exp_mul_complex_Ioi hz' 0] at L
  rw [L]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  field_simp
  ring

/-- nt.analytic.theta-integral.proof. The bound for `ϑ`, and the convergence of the integral for
real `X → ∞`. Here `theta x` is Mathlib's sum of `log p` over the primes `p ≤ x`. -/
theorem thetaIntegral :
    (∀ x ≥ (1:ℝ), theta x ≤ x * log 4) ∧
    ∃ L : ℝ, Tendsto (fun X : ℝ => ∫ x in (1:ℝ)..X, (theta x - x) / x^2) atTop (𝓝 L) := by
  obtain ⟨bound, me, be, sub⟩ := substitution
  refine ⟨bound, ?_⟩
  obtain ⟨W, oW, hW, hW', dΨ, eΨ⟩ := ThetaContinuation.continuation
  -- the continuation of the transform, on the shifted open set
  let G : ℂ → ℂ := fun z => 1 / (z+1) * (Ψ (z+1) - 1)
  have hG : DifferentiableOn ℂ G ((fun z => z+1) ⁻¹' W) := by
    intro z hz
    have hs : 1/2 < (z+1).re := hW' _ hz
    have nz : z + 1 ≠ 0 := by intro h; rw [h] at hs; simp at hs; linarith
    have a : DifferentiableAt ℂ (fun w : ℂ => w+1) z := differentiableAt_id.add_const 1
    have d : DifferentiableAt ℂ (fun w => Ψ (w+1)) z :=
      DifferentiableAt.comp (g := Ψ) z (dΨ.differentiableAt (oW.mem_nhds hz)) a
    exact (((differentiableAt_const 1).div a nz).mul (d.sub_const 1)).differentiableWithinAt
  have N := Newman.newman (f := fun t => (error t : ℂ)) (G := G)
    ((Complex.measurable_ofReal.comp me).comp measurable_subtypeVal)
    ⟨log 4 + 1, fun t _ => by rw [Complex.norm_real]; exact be t⟩
    (oW.preimage (continuous_id.add continuous_const))
    (fun z (hz : 0 ≤ z.re) => hW (show 1 ≤ (z+1).re by simpa using hz)) hG
    (fun z hz => by
      rw [transform hz]
      have := eΨ (z+1) (by simpa using hz)
      rw [add_sub_cancel_right] at this
      simp only [G, ← this])
  refine ⟨(G 0).re, ?_⟩
  have M := (Complex.continuous_re.tendsto _).comp (N.comp tendsto_log_atTop)
  refine M.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with X hX
  rw [Function.comp_apply, Function.comp_apply, intervalIntegral.integral_ofReal,
    Complex.ofReal_re, sub, exp_log hX]

end
end Arche.Lessons.AnalyticPrimes.ThetaIntegral

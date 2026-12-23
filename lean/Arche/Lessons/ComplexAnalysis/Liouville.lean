import Mathlib

open Polynomial Metric MeasureTheory Complex Set
open scoped Real
namespace Arche.Lessons.ComplexAnalysis.Liouville

noncomputable def a (f : ℂ → ℂ) (k : ℕ) := iteratedDeriv k f 0 / (k.factorial : ℂ)

lemma expansion {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z : ℂ) :
    HasSum (fun k => a f k * z^k) (f z) := by
  convert Complex.hasSum_taylorSeries_of_entire hf 0 z using 1
  funext k
  simp [a, smul_eq_mul, div_eq_mul_inv]
  ring

lemma vanish {f : ℂ → ℂ} (hf : Differentiable ℂ f) (n : ℕ) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ z, ‖f z‖ ≤ C * (1 + ‖z‖)^n) (k : ℕ) (hk : n < k) : a f k = 0 := by
  have bound (r : ℝ) (hr : 1 ≤ r) : ‖a f k‖ * r ≤ C * 2^n := by
    have hr' : 0 < r := by linarith
    have est := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
      (c := 0) (C := C * (1+r)^n) k hr' hf.diffContOnCl
      (fun z hz => by simpa [show ‖z‖ = r by simpa [mem_sphere] using hz] using h z)
    have fac : 0 < (k.factorial : ℝ) := by positivity
    have ck : ‖a f k‖ * r^k ≤ C * (1+r)^n := by
      simp only [a, norm_div, Complex.norm_natCast]
      rw [div_mul_eq_mul_div, div_le_iff₀ fac, mul_comm _ (k.factorial : ℝ)]
      exact (le_div_iff₀ (by positivity)).mp est
    apply le_of_mul_le_mul_right _ (show 0 < r^n by positivity)
    calc
      _ = ‖a f k‖ * r^(n+1) := by rw [pow_succ]; ring
      _ ≤ ‖a f k‖ * r^k := by gcongr; omega
      _ ≤ _ := ck
      _ ≤ C * (2*r)^n := by gcongr; linarith
      _ = _ := by rw [mul_pow, mul_assoc]
  by_contra hn
  have hp := norm_pos_iff.mpr hn
  obtain ⟨r, hr⟩ := exists_gt (max 1 (C * 2^n / ‖a f k‖))
  exact (not_lt_of_ge (bound r ((max_lt_iff.mp hr).1.le)))
    (by rw [mul_comm _ r]; exact (div_lt_iff₀ hp).mp ((max_lt_iff.mp hr).2))

/-- x.ana.complex.polynomial-growth.solution -/
theorem growth {f : ℂ → ℂ} (hf : Differentiable ℂ f) (n : ℕ) {B : ℝ} (hb : 0 < B)
    (h : ∀ z, ‖f z‖ ≤ B * (1 + ‖z‖)^n) :
    (∀ k > n, a f k = 0) ∧ ∃ p : ℂ[X], p.natDegree ≤ n ∧ ∀ z, p.eval z = f z := by
  have hv := vanish hf n hb.le h
  refine ⟨hv, ∑ k ∈ Finset.range (n+1), C (a f k) * X^k,
    natDegree_sum_le_of_forall_le _ _ ?_, ?_⟩
  · intro i hi
    exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  · intro z
    simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    exact (hasSum_sum_of_ne_finset_zero (fun k hk => by
      rw [hv k (by simp at hk; omega), zero_mul])).unique (expansion hf z)

/-- ana.complex.liouville.proof-by-coefficients -/
theorem coefficients {f : ℂ → ℂ} (hf : Differentiable ℂ f) {M : ℝ}
    (h : ∀ z, ‖f z‖ ≤ M) (z : ℂ) : f z = f 0 := by
  have hv := vanish hf 0 ((norm_nonneg _).trans (h 0)) (by simpa using h)
  simpa [a] using (expansion hf z).unique (hasSum_single 0 fun k hk => by
    rw [hv k (Nat.pos_of_ne_zero hk), zero_mul])

/-- ana.complex.false-real-liouville.witness -/
theorem sine :
    (∀ x : ℝ, HasSum (fun n : ℕ => (-1)^n * x^(2*n+1) / (2*n+1).factorial) (Real.sin x)) ∧
    (∀ x, |Real.sin x| ≤ 1) ∧ Real.sin (π/2) ≠ Real.sin 0 ∧
    (∀ z : ℂ, HasSum (fun n : ℕ => (-1)^n * z^(2*n+1) / (2*n+1).factorial) (sin z)) ∧
    Differentiable ℂ sin ∧ sin (π/2) ≠ sin 0 ∧
    (∀ M : ℝ, ∃ z, M < ‖sin z‖) ∧
    ∀ y : ℝ, 0 < y → sin (I*y) = (exp (-y) - exp y)/(2*I) ∧
      ‖sin (I*y)‖ = (Real.exp y - Real.exp (-y))/2 := by
  have ne : sin (π/2) ≠ sin 0 := by simp
  refine ⟨Real.hasSum_sin, Real.abs_sin_le_one, by simp, Complex.hasSum_sin,
    Complex.differentiable_sin, ne, ?_, ?_⟩
  · intro M
    by_contra! h
    exact ne (coefficients Complex.differentiable_sin h _)
  · intro y hy
    rw [mul_comm I, sin_mul_I]
    constructor
    · rw [Complex.sinh, eq_div_iff (by simp : (2:ℂ)*I ≠ 0)]
      linear_combination (exp y - exp (-y)) * Complex.I_sq
    · rw [norm_mul, norm_I, mul_one, ← ofReal_sinh, norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.sinh_pos_iff.mpr hy), Real.sinh_eq]

lemma area (z : ℂ) {R : ℝ} (hr : 0 < R) : volume.real (ball z R) = R^2 * π := by
  simp [Measure.real, Complex.volume_ball, ENNReal.toReal_ofReal hr.le, NNReal.pi]
  exact Or.inl rfl

lemma disc {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z : ℂ) {R : ℝ} (hr : 0 < R) :
    ∫ x in ball z R, f x = (R^2 * π) • f z := by
  let g := fun x => f x - f z
  have hg : Differentiable ℂ g := hf.sub (differentiable_const _)
  have circ (r : ℝ) : ∫ t in Ioo (-π) π, g (circleMap z r t) = 0 := by
    have e : Real.circleAverage g z r = g z := hg.diffContOnCl.circleAverage
    rw [Real.circleAverage_eq_integral_add (-π),
      intervalIntegral.integral_comp_add_right (fun t => g (circleMap z r t)),
      zero_add, show 2*π + -π = π by ring,
      intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      show g z = 0 by simp [g], smul_eq_zero] at e
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc]
    exact e.resolve_left (by positivity)
  have zero : ∫ x in ball z R, g x = 0 := by
    rw [← integral_indicator measurableSet_ball, ← integral_add_left_eq_self _ z,
      ← Complex.integral_comp_polarCoord_symm, polarCoord_target, Measure.volume_eq_prod]
    by_cases h : IntegrableOn (fun p : ℝ × ℝ =>
        p.1 • (ball z R).indicator g (z + Complex.polarCoord.symm p))
        (Ioi 0 ×ˢ Ioo (-π) π) (volume.prod volume)
    · rw [setIntegral_prod _ h]
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro r hr0
      have he (t : ℝ) : z + Complex.polarCoord.symm (r,t) = circleMap z r t := by
        simp [Complex.polarCoord_symm_apply, circleMap, Complex.exp_ofReal_mul_I]
      have hm (t : ℝ) : circleMap z r t ∈ ball z R ↔ r < R := by
        rw [mem_ball, mem_sphere.mp (circleMap_mem_sphere z (le_of_lt hr0) t)]
      by_cases hR : r < R
      · simp only [he, indicator_of_mem ((hm _).mpr hR), integral_smul, circ, smul_zero]
      · simp only [he, indicator_of_notMem (mt (hm _).mp hR), smul_zero, integral_zero]
    · exact integral_undef h
  have hi : IntegrableOn f (closedBall z R) volume := hf.continuous.continuousOn.integrableOn_compact (isCompact_closedBall z R)
  unfold g at zero
  rw [integral_sub (hi.mono_set ball_subset_closedBall)
    (integrableOn_const (measure_ball_lt_top.ne)), setIntegral_const, area z hr] at zero
  exact sub_eq_zero.mp zero


/-- ana.complex.liouville.proof-by-averages -/
theorem averages {f : ℂ → ℂ} (hf : Differentiable ℂ f) {M : ℝ}
    (h : ∀ z, ‖f z‖ ≤ M) (z : ℂ) : f z = f 0 := by
  have hm := (norm_nonneg _).trans (h z)
  by_contra hn
  have hd := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  let d := dist z 0
  have h0 : 0 ≤ d := dist_nonneg
  obtain ⟨R, hr⟩ := exists_gt (max 1 (2*M*(2*d+d^2)/‖f z - f 0‖))
  have hr1 := (max_lt_iff.mp hr).1
  have hp : 0 < R := by linarith
  let U := ball z R ∪ ball (0:ℂ) R
  have hi (x : ℂ) : IntegrableOn f (ball x R) volume :=
    (hf.continuous.continuousOn.integrableOn_compact (isCompact_closedBall x R)).mono_set
      ball_subset_closedBall
  have hu : IntegrableOn f U volume := (hi z).union (hi 0)
  let A := ∫ x in U, f x
  have err (x : ℂ) (hx : ball x R ⊆ U) (hy : U ⊆ ball x (R+d)) :
      ‖A - (R^2*π) • f x‖ ≤ M*((R+d)^2*π - R^2*π) := by
    unfold A
    rw [← disc hf x hp, ← setIntegral_sdiff measurableSet_ball hu hx]
    have sub : U \ ball x R ⊆ ball x (R+d) \ ball x R := fun _ h => ⟨hy h.1, h.2⟩
    have fin : volume (ball x (R+d)) ≠ ⊤ := measure_ball_lt_top.ne
    have fin' : volume (ball x (R+d) \ ball x R) ≠ ⊤ := (lt_of_le_of_lt (measure_mono Set.sdiff_subset) (lt_top_iff_ne_top.mpr fin)).ne
    refine (norm_setIntegral_le_of_norm_le_const
      (lt_of_le_of_lt (measure_mono sub) (lt_top_iff_ne_top.mpr fin')) (fun y _ => h y)).trans ?_
    apply mul_le_mul_of_nonneg_left _ hm
    convert measureReal_mono sub fin' using 1
    rw [measureReal_sdiff (ball_subset_ball (by linarith)) measurableSet_ball fin,
      area x (by positivity), area x hp]
  have ez := err z subset_union_left (union_subset (ball_subset_ball (by linarith))
    (fun y hy => (dist_triangle y 0 z).trans_lt (by
      rw [dist_comm 0 z]; exact add_lt_add_left (mem_ball.mp hy) _)))
  have eo := err 0 subset_union_right (union_subset
    (fun y hy => (dist_triangle y z 0).trans_lt (add_lt_add_left (mem_ball.mp hy) _))
    (ball_subset_ball (by linarith)))
  have e := (norm_sub_le _ _).trans (add_le_add eo ez)
  rw [sub_sub_sub_cancel_left, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)] at e
  have big := (div_lt_iff₀ hd).mp (max_lt_iff.mp hr).2
  have gt := mul_lt_mul_of_pos_left big (show 0 < R*π by positivity)
  have ex := mul_nonneg (show 0 ≤ M*d^2*π by positivity) (sub_nonneg.mpr hr1.le)
  linarith only [e, gt, ex]
end Arche.Lessons.ComplexAnalysis.Liouville

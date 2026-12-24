import Mathlib
open Metric Filter Set Topology
namespace Arche.Lessons.FourierSeries.Disc
open scoped ContDiff

open MeasureTheory ComplexConjugate
noncomputable section
abbrev A := AddCircle (1 : ℝ)
abbrev μ : Measure A := AddCircle.haarAddCircle
abbrev F := C(Circle, ℂ)
def w (x : A) := AddCircle.toCircle x
@[fun_prop] lemma cw : Continuous w := by unfold w; fun_prop

lemma integ {E : Type*} [NormedAddCommGroup E] {g : A → E} (h : Continuous g) :
    Integrable g μ := h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def a (f : F) := AddCircle.fourierCoeff (fun x : A => f (w x))
def P (c : ℕ → ℂ) (z : ℂ) := ∑' n, c n * z^n
def u (f : F) (z : ℂ) :=
  P (fun n => a f n) z + P (fun n => a f (-n)) (conj z) - a f 0
def K (z : ℂ) (y : Circle) := (1-‖z‖^2)/‖(y : ℂ)-z‖^2

lemma power (n : ℕ) (x : A) :
    AddCircle.fourier n x = (w x : ℂ)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, AddCircle.fourier_add, ih, pow_succ]
    simp [w, AddCircle.fourier_apply]

lemma geometric (f : F) (v : A → ℂ) (hv : Continuous v) (unit : ∀ t, ‖v t‖ = 1)
    (z : ℂ) (hz : ‖z‖ < 1) :
    P (fun n => ∫ t, v t ^ n * f (w t) ∂μ) z =
    ∫ t, (1-z*v t)⁻¹ * f (w t) ∂μ := by
  let G (n : ℕ) (t : A) := (z*v t)^n * f (w t)
  have summ := (summable_geometric_of_lt_one (norm_nonneg z) hz).mul_right ‖f‖
  have h : HasSum (fun n => ∫ t, G n t ∂μ) (∫ t, (1-z*v t)⁻¹ * f (w t) ∂μ) := by
    apply hasSum_integral_of_dominated_convergence (fun n _ => ‖z‖^n * ‖f‖)
    · exact fun n => (integ (g := G n) (by unfold G; fun_prop)).aestronglyMeasurable
    · intro n
      filter_upwards with t
      simp only [G, norm_mul, norm_pow, unit, mul_one]
      exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (by positivity)
    · exact Eventually.of_forall fun _ => summ
    · exact integrable_const _
    · filter_upwards with t
      exact (hasSum_geometric_of_norm_lt_one (show ‖z*v t‖ < 1 by simpa [norm_mul, unit])).mul_right _
  rw [P, ← h.tsum_eq]
  apply tsum_congr
  intro n
  rw [← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with t
  unfold G
  ring

lemma kernel (z : ℂ) (hz : ‖z‖ < 1) (y : Circle) :
    (1-z*conj (y : ℂ))⁻¹ + (1-conj z*y)⁻¹ - 1 = (K z y : ℂ) := by
  have h : (y : ℂ) ≠ z := by intro e; rw [← e, Circle.norm_coe] at hz; exact lt_irrefl _ hz
  have hn : (y : ℂ)-z ≠ 0 := sub_ne_zero.mpr h
  have hy : (y : ℂ)*conj (y : ℂ) = 1 := by rw [Complex.mul_conj, ← Complex.sq_norm]; simp
  have eq : 1-z*conj (y : ℂ) = ((y : ℂ)-z)*conj (y : ℂ) := by rw [sub_mul, hy]
  have eq' : 1-conj z*y = conj ((y : ℂ)-z)*y := by rw [map_sub, sub_mul, mul_comm (conj (y : ℂ)), hy]
  unfold K
  rw [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one, Complex.sq_norm,
    Complex.sq_norm, ← Complex.mul_conj, ← Complex.mul_conj, eq, eq']
  have ny := left_ne_zero_of_mul (hy.trans_ne one_ne_zero)
  have nc := right_ne_zero_of_mul (hy.trans_ne one_ne_zero)
  have nd := (map_ne_zero (starRingEnd ℂ)).mpr hn
  rw [mul_inv, mul_inv, show (conj (y : ℂ))⁻¹ = y from inv_eq_of_mul_eq_one_left hy,
    show (y : ℂ)⁻¹ = conj (y : ℂ) from inv_eq_of_mul_eq_one_right hy]
  field_simp
  rw [map_sub]
  linear_combination hy

/-- ana.fourier.disc.proof (a). The two half-series share their constant term. -/
theorem poisson (f : F) {z : ℂ} (hz : ‖z‖ < 1) :
    u f z = ∫ t, (K z (w t) : ℂ) * f (w t) ∂μ := by
  have hp := geometric f (fun t => conj (w t : ℂ)) (by fun_prop) (by simp) z hz
  have hm := geometric f (fun t => (w t : ℂ)) (by fun_prop) (by simp) (conj z) (by simpa)
  have ip : Integrable (fun t => (1-z*conj (w t : ℂ))⁻¹ * f (w t)) μ := by
    apply integ
    have ne (t : A) : 1-z*conj (w t : ℂ) ≠ 0 := sub_ne_zero.mpr (by
      intro h; have := congrArg norm h; simp at this; linarith)
    fun_prop (disch := exact ne _)
  have im : Integrable (fun t => (1-conj z*(w t : ℂ))⁻¹ * f (w t)) μ := by
    apply integ
    have ne (t : A) : 1-conj z*(w t : ℂ) ≠ 0 := sub_ne_zero.mpr (by
      intro h; have := congrArg norm h; simp at this; linarith)
    fun_prop (disch := exact ne _)
  simp only [u, a, AddCircle.fourierCoeff, smul_eq_mul, neg_neg, neg_zero,
    AddCircle.fourier_zero, one_mul, AddCircle.fourier_neg, power, map_pow]
  have hs := integral_sub (ip.add im) (integ (g := fun t => f (w t)) (by fun_prop))
  simp only [Pi.add_apply] at hs
  rw [hp, hm, ← integral_add ip im, ← hs]
  apply integral_congr_ae
  filter_upwards with t
  rw [← kernel z hz]
  ring

lemma coeff (f : F) (i : ℤ) : ‖a f i‖ ≤ ‖f‖ := by
  apply (norm_integral_le_integral_norm _).trans
  have cmp (t : A) : ‖AddCircle.fourier (-i) t • f (w t)‖ ≤ ‖f‖ := by
    simpa [norm_smul, AddCircle.fourier_apply] using f.norm_coe_le_norm (w t)
  exact (integral_mono (integ (by fun_prop)) (integrable_const _) cmp).trans (by simp)

lemma analytic (f : F) (i : ℕ → ℤ) {z : ℂ} (hz : ‖z‖ < 1) :
    AnalyticAt ℂ (P (fun n => a f (i n))) z := by
  obtain ⟨r, hr, h1⟩ := exists_between hz
  have sm := (summable_geometric_of_lt_one ((norm_nonneg _).trans hr.le) h1).mul_left ‖f‖
  apply DifferentiableOn.analyticAt (s := ball (0:ℂ) r) _ (isOpen_ball.mem_nhds (by simpa))
  apply Complex.differentiableOn_tsum_of_summable_norm
    (F := fun n (v : ℂ) => a f (i n) * v^n) sm (by intro n; fun_prop) isOpen_ball
  intro n v hv
  rw [mem_ball, dist_zero_right] at hv
  rw [norm_mul, norm_pow]
  exact mul_le_mul (coeff f _) (pow_le_pow_left₀ (norm_nonneg _) hv.le _) (by positivity) (norm_nonneg _)


-- Twice differentiate the partial sums on a smaller open disc.
lemma twice (f : F) (i : ℕ → ℤ) {z : ℂ} (hz : ‖z‖ < 1) :
    deriv (deriv (P (fun n => a f (i n)))) z =
    ∑' n : ℕ, a f (i n) * n * (↑(n-1 : ℕ) : ℂ) * z^(n-2) := by
  obtain ⟨r, hr, h1⟩ := exists_between hz
  let G (n : ℕ) (v : ℂ) := a f (i n) * v^n
  have sm := (summable_geometric_of_lt_one ((norm_nonneg _).trans hr.le) h1).mul_left ‖f‖
  have hu := (tendstoUniformlyOn_tsum sm (f := G) (s := ball (0:ℂ) r) (by
    intro n v hv
    rw [mem_ball, dist_zero_right] at hv
    unfold G
    rw [norm_mul, norm_pow]
    exact mul_le_mul (coeff f _) (pow_le_pow_left₀ (norm_nonneg _) hv.le _) (by positivity)
      (norm_nonneg _))).tendstoLocallyUniformlyOn
  have dg (n : ℕ) : Differentiable ℂ (G n) := by unfold G; fun_prop
  have ds (s : Finset ℕ) : Differentiable ℂ (fun v => ∑ n ∈ s, G n v) :=
    Differentiable.fun_sum fun n _ => dg n
  have hd := hu.deriv (Eventually.of_forall fun s => (ds s).differentiableOn) isOpen_ball
  have hdd := hd.deriv (Eventually.of_forall fun s => (ds s).deriv.differentiableOn) isOpen_ball
  symm
  apply HasSum.tsum_eq
  rw [HasSum]
  convert! hdd.tendsto_at (show z ∈ ball (0:ℂ) r by simpa) using 1
  ext1 s
  change _ = deriv (deriv (fun v => ∑ n ∈ s, G n v)) z
  rw [show deriv (fun v => ∑ n ∈ s, G n v) = (fun v => ∑ n ∈ s, deriv (G n) v)
    from funext fun v => deriv_fun_sum fun n _ => dg n v,
    deriv_fun_sum (fun n _ => (dg n).deriv z)]
  apply Finset.sum_congr rfl
  intro n _
  rw [show deriv (G n) = (fun v => a f (i n) * ((n:ℂ)*v^(n-1))) from
    funext fun v => ((hasDerivAt_pow n v).const_mul _).deriv]
  rw [((hasDerivAt_pow (n-1) z).const_mul (n:ℂ) |>.const_mul (a f (i n))).deriv]
  rw [Nat.sub_sub]
  ring

-- Restrict a holomorphic power series to a line. Each derivative contributes d.
lemma line {p : ℂ → ℂ} {z : ℂ} (h : AnalyticAt ℂ p z) (d : ℂ) :
    HasDerivAt (deriv (fun t : ℝ => p (z + t*d))) (deriv (deriv p) z * d^2) 0 := by
  have rule (g : ℂ → ℂ) (t : ℝ) (hg : AnalyticAt ℂ g (z+t*d)) :
      HasDerivAt (fun s : ℝ => g (z+s*d)) (deriv g (z+t*d)*d) t := by
    have hh := ((hasDerivAt_id' (t : ℂ)).mul_const d).const_add z
    simpa [Function.comp_def] using (hg.differentiableAt.hasDerivAt.comp (t : ℂ) hh).comp_ofReal
  have h0 := (rule (deriv p) 0 (by simpa using h.deriv)).mul_const d
  simp only [Complex.ofReal_zero, zero_mul, add_zero, mul_assoc, ← sq] at h0
  apply h0.congr_of_eventuallyEq
  have ht : Tendsto (fun t : ℝ => z+t*d) (𝓝 0) (𝓝 z) := by
    simpa using (show Continuous (fun t : ℝ => z+t*d) by fun_prop).tendsto 0
  filter_upwards [ht.eventually h.eventually_analyticAt] with t ht'
  exact (rule p t ht').deriv

def second (p : ℂ → ℂ) (z d : ℂ) := deriv (deriv (fun t : ℝ => p (z+t*d))) 0

/-- ana.fourier.disc.proof (b). The two coordinate second derivatives cancel. -/
theorem harmonic (f : F) {z : ℂ} (hz : ‖z‖ < 1) :
    ContDiffAt ℝ ∞ (u f) z ∧ second (u f) z 1 + second (u f) z Complex.I = 0 := by
  let p := P (fun n => a f n)
  let q := P (fun n => a f (-n))
  have hp : AnalyticAt ℂ p z := analytic f _ hz
  have hq : AnalyticAt ℂ q (conj z) := analytic f _ (by simpa)
  constructor
  · exact (((hp.contDiffAt.restrict_scalars ℝ).add
      ((hq.contDiffAt.restrict_scalars ℝ).comp z (Complex.conjCLE.contDiff.contDiffAt : ContDiffAt ℝ ∞ (conj : ℂ → ℂ) z))).sub
      contDiffAt_const)
  have formula (d : ℂ) : second (u f) z d =
      deriv (deriv p) z * d^2 + deriv (deriv q) (conj z) * (conj d)^2 := by
    unfold second
    have hl := (line hp d).add (line hq (conj d))
    apply HasDerivAt.deriv
    apply hl.congr_of_eventuallyEq
    have ht : Tendsto (fun t : ℝ => z+t*d) (𝓝 0) (𝓝 z) := by
      simpa using (show Continuous (fun t : ℝ => z+t*d) by fun_prop).tendsto 0
    filter_upwards [ht.eventually hp.eventually_analyticAt,
      ((continuous_star.tendsto z).comp ht).eventually hq.eventually_analyticAt] with t ht' hq'
    change AnalyticAt ℂ p (z+t*d) at ht'
    have dp : DifferentiableAt ℝ (fun s : ℝ => p (z+s*d)) t :=
      (ht'.differentiableAt.restrictScalars ℝ).comp (g := p) t (by fun_prop : DifferentiableAt ℝ (fun s : ℝ => z+s*d) t)
    have dq : DifferentiableAt ℝ (fun s : ℝ => q (conj z+s*conj d)) t := by
      have hh : AnalyticAt ℂ q (conj z+t*conj d) := by
        change AnalyticAt ℂ q (conj (z+t*d)) at hq'
        simpa using hq'
      exact (hh.differentiableAt.restrictScalars ℝ).comp (g := q) t (by fun_prop : DifferentiableAt ℝ (fun s : ℝ => conj z+s*conj d) t)
    simp only [u, map_add, map_mul, Complex.conj_ofReal, deriv_sub_const]
    exact deriv_add dp dq
  rw [formula, formula]
  unfold p q
  rw [twice f _ hz, twice f _ (show ‖conj z‖ < 1 by simpa)]
  simp [Complex.I_sq]
  ring

lemma mass {z : ℂ} (hz : ‖z‖ < 1) : ∫ t, K z (w t) ∂μ = 1 := by
  have h := poisson (ContinuousMap.const Circle (1:ℂ)) hz
  simp only [u, P, a, ContinuousMap.const_apply, AddCircle.fourierCoeff_const,
    mul_one, integral_complex_ofReal] at h
  have aux (b : ℂ) (i : ℕ → ℤ) (hi : ∀ n, i n = 0 ↔ n = 0) :
      (∑' n, (Pi.single (0:ℤ) (1:ℂ) : ℤ → ℂ) (i n) * b^n) = 1 := by
    rw [tsum_eq_single 0]
    · simp [(hi 0).mpr rfl]
    · intro n hn
      simp [Pi.single_eq_of_ne (mt (hi n).mp hn)]
  rw [aux _ _ (by simp), aux _ _ (by simp)] at h
  exact Complex.ofReal_injective (by simpa using h.symm)

def extension (f : F) (z : ℂ) :=
  if h : ‖z‖ = 1 then f ⟨z, by apply mem_sphere.mpr; simpa using h⟩ else u f z

/-- ana.fourier.disc.proof (c). Concentration in chord distance on the unit circle. -/
theorem boundary (f : F) : ContinuousOn (extension f) (closedBall 0 1) := by
  intro x hx
  rw [mem_closedBall, dist_zero_right] at hx
  rcases hx.eq_or_lt with he | hi
  · let y : Circle := ⟨x, by apply mem_sphere.mpr; simpa using he⟩
    have val : extension f x = f y := by simp [extension, he, y]
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨d, hd, near⟩ := Metric.continuousAt_iff.mp (f.continuousAt (x := y)) (ε/2) (by positivity)
    let R (z : ℂ) := (1-‖z‖^2)/(d/2)^2 * (2*‖f‖)
    have cr : Continuous R := by unfold R; fun_prop
    obtain ⟨r, hr, small⟩ := Metric.continuousAt_iff.mp (cr.continuousAt (x := x)) (ε/2) (by positivity)
    refine ⟨min r (d/2), by positivity, ?_⟩
    intro z hz hzx
    rw [val]
    rw [mem_closedBall, dist_zero_right] at hz
    obtain ⟨hrz, hdz⟩ := lt_min_iff.mp hzx
    unfold extension
    split_ifs with h
    · exact (near (show dist (⟨z, by apply mem_sphere.mpr; simpa using h⟩ : Circle) y < d from
        (show dist z x < d by linarith))).trans (by linarith)
    have h1 := hz.lt_of_ne h
    have pos (v : Circle) : 0 ≤ K z v :=
      div_nonneg (by nlinarith [norm_nonneg z]) (sq_nonneg _)
    have ck : Continuous (fun t => K z (w t)) := by
      have ne (t : A) : ‖(w t : ℂ)-z‖^2 ≠ 0 := by
        apply pow_ne_zero
        apply norm_ne_zero_iff.mpr
        exact sub_ne_zero.mpr (by intro eq; rw [← eq, Circle.norm_coe] at h1; exact lt_irrefl _ h1)
      unfold K
      fun_prop (disch := exact ne _)
    have bound (t : A) :
        ‖(K z (w t) : ℂ) * (f (w t)-f y)‖ ≤ K z (w t)*(ε/2) + R z := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pos _)]
      have hn : 0 ≤ 1-‖z‖^2 := by nlinarith [norm_nonneg z]
      by_cases ht : dist (w t) y < d
      · have ht' := near ht
        rw [dist_eq_norm] at ht'
        exact (mul_le_mul_of_nonneg_left ht'.le (pos _)).trans (le_add_of_nonneg_right
          (by unfold R; positivity))
      have far : d/2 ≤ ‖(w t : ℂ)-z‖ := by
        change ¬dist (w t : ℂ) x < d at ht
        rw [← dist_eq_norm]
        linarith [dist_triangle (w t : ℂ) z x]
      apply le_add_of_nonneg_of_le (mul_nonneg (pos _) (half_pos hε).le)
      exact mul_le_mul (div_le_div_of_nonneg_left hn (by positivity)
        (pow_le_pow_left₀ (by positivity) far 2))
        ((norm_sub_le _ _).trans (by linarith [f.norm_coe_le_norm (w t), f.norm_coe_le_norm y]))
        (norm_nonneg _) (by positivity)
    have id : (∫ t, (K z (w t) : ℂ)*f y ∂μ) = f y := by
      rw [integral_mul_const, integral_complex_ofReal, mass h1, Complex.ofReal_one, one_mul]
    rw [dist_eq_norm, poisson f h1]
    conv_lhs => arg 1; rhs; rw [← id]
    rw [← integral_sub (integ (by fun_prop)) (integ (by fun_prop))]
    simp_rw [← mul_sub]
    refine (norm_integral_le_integral_norm _).trans_lt ((integral_mono
      (integ (by fun_prop)) (integ (by fun_prop)) bound).trans_lt ?_)
    rw [integral_add (integ (by fun_prop)) (integrable_const _), integral_mul_const, mass h1,
      integral_const, probReal_univ, one_smul, one_mul]
    have hs := small hrz
    rw [show R x = 0 by simp [R, he], Real.dist_eq, sub_zero] at hs
    linarith [le_abs_self (R z)]
  · apply ContinuousAt.continuousWithinAt
    apply (harmonic f hi).1.continuousAt.congr
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hi)] with z hz
    simp [extension, ne_of_lt hz]

/-- ana.fourier.disc.proof. Poisson representation, harmonicity and boundary extension. -/
theorem disc (f : F) :
    (∀ z : ℂ, ‖z‖ < 1 → u f z = ∫ t, (K z (w t) : ℂ) * f (w t) ∂μ) ∧
    (∀ z : ℂ, ‖z‖ < 1 → ContDiffAt ℝ ∞ (u f) z ∧
      second (u f) z 1 + second (u f) z Complex.I = 0) ∧
    ContinuousOn (extension f) (closedBall 0 1) :=
  ⟨fun _ h => poisson f h, fun _ h => harmonic f h, boundary f⟩

end
end Arche.Lessons.FourierSeries.Disc

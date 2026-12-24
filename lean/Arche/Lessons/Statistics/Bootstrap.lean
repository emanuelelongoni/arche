import Arche.Lessons.Statistics.SharedB
import Arche.Lessons.Statistics.Uniform
import Arche.Lessons.LimitTheorems.CltCharacteristic
import Arche.Lessons.LimitTheorems.Levy
import Arche.Lessons.MeasureTheory.StrongLaw

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal
noncomputable section
namespace Arche.Lessons.Statistics.Bootstrap
open SharedB

/-- The mean of the first `n` values. -/
def avg (x : ℕ → ℝ) (n : ℕ) : ℝ := (∑ i ∈ Finset.range n, x i) / n

/-- The variance of the first `n` values. -/
def spread (x : ℕ → ℝ) (n : ℕ) : ℝ := (∑ i ∈ Finset.range n, (x i - avg x n) ^ 2) / n

/-- The mean of the bootstrap sample with the indices `J`. -/
def star (x : ℕ → ℝ) (n : ℕ) (J : Fin n → Fin n) : ℝ := (∑ j, x (J j)) / n

/-- The bootstrap distribution function at `t`, for fixed data `x`. -/
def bootCdf (x : ℕ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  (boot n).real {J | √n * (star x n J - avg x n) ≤ t}

/-! ### Elementary estimates -/

/-- The remainder after the quadratic term. -/
def rem (y : ℝ) : ℂ := Complex.exp (Complex.I * y) - 1 - Complex.I * y + (y : ℂ) ^ 2 / 2

lemma rem_nonneg {y : ℝ} (hy : 0 ≤ y) : ‖rem y‖ ≤ y ^ 3 / 6 := by
  have d0 (x : ℝ) : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := by
    simpa using (hasDerivAt_id' x).ofReal_comp
  have dl (x : ℝ) : HasDerivAt (fun y : ℝ => Complex.I * (y : ℂ)) Complex.I x := by
    simpa using (d0 x).const_mul Complex.I
  have de (x : ℝ) : HasDerivAt (fun y : ℝ => Complex.exp (Complex.I * y))
      (Complex.exp (Complex.I * x) * Complex.I) x := (dl x).cexp
  have lift {f f' : ℝ → ℂ} {B B' : ℝ → ℝ} (f0 : f 0 = 0) (B0 : B 0 = 0)
      (df : ∀ x, HasDerivAt f (f' x) x) (dB : ∀ x, HasDerivAt B (B' x) x)
      (le : ∀ x, 0 ≤ x → ‖f' x‖ ≤ B' x) (x : ℝ) (hx : 0 ≤ x) : ‖f x‖ ≤ B x :=
    image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := x)
      (fun y _ => (df y).continuousAt.continuousWithinAt)
      (fun y _ => (df y).hasDerivWithinAt) (by simp [f0, B0]) dB (fun y hy => le y hy.1)
      ⟨hx, le_rfl⟩
  have h1 := lift (f := fun y : ℝ => Complex.exp (Complex.I * y) - 1) (B := fun y => y)
    (by simp) rfl (fun x => (de x).sub_const 1) (fun x => hasDerivAt_id' x) fun x _ => by
      rw [norm_mul, Complex.norm_exp_I_mul_ofReal, Complex.norm_I, mul_one]
  have h2 := lift (f := fun y : ℝ => Complex.exp (Complex.I * y) - 1 - Complex.I * y)
    (B := fun y => y ^ 2 / 2) (by simp) (by simp)
    (fun x => ((de x).sub_const 1).sub (dl x))
    (fun x => by simpa using (hasDerivAt_pow 2 x).div_const 2) fun x hx => by
      rw [show Complex.exp (Complex.I * x) * Complex.I - Complex.I =
        (Complex.exp (Complex.I * x) - 1) * Complex.I by ring, norm_mul, Complex.norm_I, mul_one]
      simpa using h1 x hx
  refine lift (f := rem) (f' := fun x => (Complex.exp (Complex.I * x) - 1 - Complex.I * x) *
      Complex.I) (B := fun y => y ^ 3 / 6) (B' := fun x => x ^ 2 / 2) (by simp [rem]) (by simp)
    (fun x => ?_) (fun x => ?_) (fun x hx => ?_) y hy
  · refine ((((de x).sub_const 1).sub (dl x)).add (((d0 x).pow 2).div_const 2)).congr_deriv ?_
    have := Complex.I_mul_I
    push_cast
    linear_combination (x : ℂ) * this
  · convert (hasDerivAt_pow 3 x).div_const 6 using 1
    push_cast; ring
  · rw [norm_mul, Complex.norm_I, mul_one]; exact h2 x hx

/-- The cubic bound of the remainder, for all real numbers. -/
lemma rem_le (y : ℝ) : ‖rem y‖ ≤ |y| ^ 3 / 6 := by
  rcases le_total 0 y with h | h
  · rw [abs_of_nonneg h]; exact rem_nonneg h
  · have c : rem y = (starRingEnd ℂ) (rem (-y)) := by
      simp only [rem, map_add, map_sub, map_one, map_mul, map_div₀, map_pow, Complex.conj_I,
        Complex.conj_ofReal, ← Complex.exp_conj, map_ofNat]
      push_cast
      ring_nf
    rw [c, RCLike.norm_conj, abs_of_nonpos h]
    exact rem_nonneg (by linarith)

/-- The quadratic bound for the exponential function on the negative axis. -/
lemma exp_quadratic {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ Real.exp (-y) - 1 + y ∧ Real.exp (-y) - 1 + y ≤ y ^ 2 / 2 := by
  constructor
  · linarith [Real.add_one_le_exp (-y)]
  · have a := Real.quadratic_le_exp_of_nonneg hy
    have p := Real.exp_pos (-y)
    have q : Real.exp (-y) * Real.exp y = 1 := by rw [← Real.exp_add]; simp
    have r : Real.exp (-y) * (1 + y + y ^ 2 / 2) ≤ 1 := by
      exact (mul_le_mul_of_nonneg_left a p.le).trans_eq q
    have s : 1 ≤ (1 - y + y ^ 2 / 2) * (1 + y + y ^ 2 / 2) := by nlinarith [sq_nonneg (y ^ 2)]
    have t := le_of_mul_le_mul_right (r.trans s) (by positivity)
    linarith

/-! ### Step 2: the bootstrap distribution for one outcome -/

/-- The mean over the choice of the indices is an average. -/
lemma boot_integral (n : ℕ) (f : (Fin (n + 1) → Fin (n + 1)) → ℂ) :
    ∫ J, f J ∂boot (n + 1) = (∑ J, f J) / ((n + 1 : ℕ) : ℂ) ^ (n + 1) := by
  rw [integral_fintype Integrable.of_finite, Finset.sum_div]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [measureReal_def, boot, uniformOn_univ, Measure.count_singleton, ENNReal.toReal_div,
    Complex.real_smul]
  simp only [Fintype.card_fun, Fintype.card_fin, ENNReal.toReal_one, ENNReal.toReal_natCast]
  push_cast
  ring

/-- The law of the bootstrap error for `n + 1` fixed values. -/
def bootLaw (x : ℕ → ℝ) (n : ℕ) : Measure ℝ :=
  (boot (n + 1)).map fun J => √((n + 1 : ℕ) : ℝ) * (star x (n + 1) J - avg x (n + 1))

instance (x : ℕ → ℝ) (n : ℕ) : IsProbabilityMeasure (bootLaw x n) :=
  (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance

lemma bootLaw_cdf (x : ℕ → ℝ) (n : ℕ) (t : ℝ) : cdf (bootLaw x n) t = bootCdf x (n + 1) t := by
  rw [cdf_eq_real, bootLaw, map_measureReal_apply Measurable.of_discrete measurableSet_Iic]
  rfl

/-- The characteristic function of one centred and scaled draw. -/
def oneDraw (x : ℕ → ℝ) (N : ℕ) (u : ℝ) : ℂ :=
  (∑ i ∈ Finset.range N, Complex.exp (Complex.I * ((u * (x i - avg x N) / √N : ℝ) : ℂ))) / N

/-- By independence the characteristic function is a power. -/
lemma bootLaw_charFun (x : ℕ → ℝ) (n : ℕ) (u : ℝ) :
    charFun (bootLaw x n) u = oneDraw x (n + 1) u ^ (n + 1) := by
  have N0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have r := Real.sqrt_pos.mpr N0
  have rr := Real.mul_self_sqrt N0.le
  have e (J : Fin (n + 1) → Fin (n + 1)) :
      Complex.exp (u * ((√((n + 1 : ℕ) : ℝ) * (star x (n + 1) J - avg x (n + 1)) : ℝ) : ℂ) *
        Complex.I) = ∏ j, Complex.exp (Complex.I *
          ((u * (x (J j) - avg x (n + 1)) / √((n + 1 : ℕ) : ℝ) : ℝ) : ℂ)) := by
    rw [← Complex.exp_sum, ← Finset.mul_sum, ← Complex.ofReal_sum]
    have : ∑ j, u * (x (J j) - avg x (n + 1)) / √((n + 1 : ℕ) : ℝ) =
        u * (√((n + 1 : ℕ) : ℝ) * (star x (n + 1) J - avg x (n + 1))) := by
      rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_sub_distrib, star]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [div_eq_iff r.ne']
      have : √((n + 1 : ℕ) : ℝ) * √((n + 1 : ℕ) : ℝ) *
          ((∑ j, x (J j)) / ((n + 1 : ℕ) : ℝ) - avg x (n + 1)) =
          (∑ j, x (J j)) - ((n + 1 : ℕ) : ℝ) * avg x (n + 1) := by
        rw [rr]; field_simp
      linear_combination (-u) * this
    rw [this]
    congr 1
    push_cast
    ring
  rw [charFun_apply_real, bootLaw, integral_map Measurable.of_discrete.aemeasurable (by fun_prop)]
  simp only [e]
  rw [boot_integral, oneDraw, div_pow, ← Fin.sum_univ_eq_sum_range
    (fun i => Complex.exp (Complex.I * ((u * (x i - avg x (n + 1)) / √((n + 1 : ℕ) : ℝ) : ℝ) : ℂ))),
    Fintype.sum_pow]

variable {x : ℕ → ℝ} {C : ℝ}

lemma avg_le (hx : ∀ i, |x i| ≤ C) {N : ℕ} (hN : 0 < N) : |avg x N| ≤ C := by
  have N0 : (0 : ℝ) < N := by exact_mod_cast hN
  rw [avg, abs_div, abs_of_pos N0, div_le_iff₀ N0]
  calc _ ≤ ∑ i ∈ Finset.range N, C :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hx i)
    _ = _ := by simp; ring

/-- Step 2, the estimate of `aₙ`. The centred draws have the mean zero and the variance `Vₙ`. -/
lemma oneDraw_close (hx : ∀ i, |x i| ≤ C) {N : ℕ} (hN : 0 < N) (u : ℝ) :
    ‖oneDraw x N u - ((1 - u ^ 2 * spread x N / (2 * N) : ℝ) : ℂ)‖ ≤
      (2 * C * |u| / √N) ^ 3 / 6 := by
  have N0 : (0 : ℝ) < N := by exact_mod_cast hN
  have NC : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have r := Real.sqrt_pos.mpr N0
  let y (i : ℕ) : ℝ := u * (x i - avg x N) / √N
  have c0 : 0 ≤ C := (abs_nonneg _).trans (hx 0)
  have y1 : ∑ i ∈ Finset.range N, y i = 0 := by
    simp only [y]
    rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, avg, mul_div_cancel₀ _ N0.ne']
    simp
  have y2 : (∑ i ∈ Finset.range N, y i ^ 2) = u ^ 2 * spread x N := by
    simp only [y, div_pow, mul_pow, Real.sq_sqrt N0.le, spread]
    rw [← Finset.sum_div, ← Finset.mul_sum, mul_div_assoc]
  have e : oneDraw x N u - ((1 - u ^ 2 * spread x N / (2 * N) : ℝ) : ℂ) =
      (∑ i ∈ Finset.range N, rem (y i)) / N := by
    have s : ∑ i ∈ Finset.range N, rem (y i) =
        (∑ i ∈ Finset.range N, Complex.exp (Complex.I * (y i : ℂ))) - N -
          Complex.I * ((∑ i ∈ Finset.range N, y i : ℝ) : ℂ) +
          ((∑ i ∈ Finset.range N, y i ^ 2 : ℝ) : ℂ) / 2 := by
      simp only [rem, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, mul_one, ← Finset.mul_sum, ← Finset.sum_div]
      push_cast
      rfl
    have o : oneDraw x N u =
        (∑ i ∈ Finset.range N, Complex.exp (Complex.I * (y i : ℂ))) / N := rfl
    rw [s, y1, y2, o]
    push_cast
    field_simp
    ring
  have bound (i : ℕ) : |y i| ≤ 2 * C * |u| / √N := by
    have t : |x i - avg x N| ≤ 2 * C := by
      have := abs_sub (x i) (avg x N)
      linarith [hx i, avg_le hx hN]
    simp only [y]
    rw [abs_div, abs_mul, abs_of_pos r]
    refine div_le_div_of_nonneg_right ?_ r.le
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right t (abs_nonneg u)
  rw [e, norm_div, Complex.norm_natCast, div_le_iff₀ N0]
  calc _ ≤ ∑ i ∈ Finset.range N, (2 * C * |u| / √N) ^ 3 / 6 :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (rem_le _).trans (by
          gcongr; exact bound i))
    _ = _ := by simp; ring

lemma oneDraw_norm (x : ℕ → ℝ) {N : ℕ} (hN : 0 < N) (u : ℝ) : ‖oneDraw x N u‖ ≤ 1 := by
  have N0 : (0 : ℝ) < N := by exact_mod_cast hN
  rw [oneDraw, norm_div, Complex.norm_natCast, div_le_one N0]
  refine (norm_sum_le _ _).trans ?_
  simp only [Complex.norm_exp_I_mul_ofReal]
  simp

/-- Step 2, the characteristic functions converge to that of the normal law. -/
lemma powers_converge (hx : ∀ i, |x i| ≤ C) {v : ℝ} (hv : 0 ≤ v)
    (hV : Tendsto (spread x) atTop (𝓝 v)) (u : ℝ) :
    Tendsto (fun N => oneDraw x N u ^ N) atTop (𝓝 ((Real.exp (-(u ^ 2 * v / 2)) : ℝ) : ℂ)) := by
  let R (N : ℕ) : ℝ := (2 * C * |u|) ^ 3 / 6 * (1 / √N) + (u ^ 2 / 2 * |spread x N - v| +
    u ^ 4 * v ^ 2 / 8 * (1 / N))
  have R0 : Tendsto R atTop (𝓝 0) := by
    have a : Tendsto (fun N : ℕ => 1 / √(N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have b : Tendsto (fun N => |spread x N - v|) atTop (𝓝 0) := by
      simpa using (hV.sub_const v).abs
    have c := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa [R] using (a.const_mul ((2 * C * |u|) ^ 3 / 6)).add
      ((b.const_mul (u ^ 2 / 2)).add (c.const_mul (u ^ 4 * v ^ 2 / 8)))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ R0
  filter_upwards [eventually_gt_atTop 0] with N hN
  have N0 : (0 : ℝ) < N := by exact_mod_cast hN
  have r := Real.sqrt_pos.mpr N0
  have rr := Real.sq_sqrt N0.le
  set w := u ^ 2 * v / (2 * N) with hw
  have w0 : 0 ≤ w := by positivity
  let b : ℝ := Real.exp (-w)
  have bN : b ^ N = Real.exp (-(u ^ 2 * v / 2)) := by
    simp only [b]
    rw [← Real.exp_natCast_mul]
    congr 1
    rw [hw]; field_simp
  have b1 : ‖(b : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (by linarith)
  have close : ‖((1 - u ^ 2 * spread x N / (2 * N) : ℝ) : ℂ) - (b : ℂ)‖ ≤
      u ^ 2 * |spread x N - v| / (2 * N) + u ^ 4 * v ^ 2 / (8 * N ^ 2) := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have q := exp_quadratic w0
    have s : 1 - u ^ 2 * spread x N / (2 * N) - b =
        -(u ^ 2 * (spread x N - v) / (2 * N)) - (Real.exp (-w) - 1 + w) := by
      simp only [b]; rw [hw]; ring
    have t : |u ^ 2 * (spread x N - v) / (2 * N)| = u ^ 2 * |spread x N - v| / (2 * N) := by
      rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg u), abs_of_pos (by positivity : 0 < 2 * (N : ℝ))]
    have t' : w ^ 2 / 2 = u ^ 4 * v ^ 2 / (8 * N ^ 2) := by rw [hw]; field_simp; ring
    rw [s]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg, t, abs_of_nonneg q.1, ← t']
    linarith [q.2]
  rw [← bN]
  push_cast
  refine (LimitTheorems.CltCharacteristic.powers (oneDraw_norm x hN u) b1 N).trans ?_
  have tri := norm_sub_le_norm_sub_add_norm_sub (oneDraw x N u)
    ((1 - u ^ 2 * spread x N / (2 * N) : ℝ) : ℂ) (b : ℂ)
  calc (N : ℝ) * ‖oneDraw x N u - b‖ ≤ N * ((2 * C * |u| / √N) ^ 3 / 6 +
        (u ^ 2 * |spread x N - v| / (2 * N) + u ^ 4 * v ^ 2 / (8 * N ^ 2))) :=
        mul_le_mul_of_nonneg_left (tri.trans (add_le_add (oneDraw_close hx hN u) close)) N0.le
    _ = R N := by
        have cube : (N : ℝ) * (2 * C * |u| / √N) ^ 3 = (2 * C * |u|) ^ 3 * (1 / √N) := by
          rw [div_pow]
          field_simp
          rw [rr]
          ring
        simp only [R]
        rw [mul_add, mul_add, ← mul_div_assoc, cube]
        field_simp

/-- Step 2. For fixed bounded data whose variances converge to `v`, the bootstrap distribution
functions converge to the normal one, by the theorem of Lévy. -/
lemma fixed_data (hx : ∀ i, |x i| ≤ C) {v : ℝ≥0}
    (hV : Tendsto (spread x) atTop (𝓝 (v : ℝ))) (cont : Continuous (cdf (gaussianReal 0 v)))
    (t : ℝ) : Tendsto (fun n => cdf (bootLaw x n) t) atTop (𝓝 (cdf (gaussianReal 0 v) t)) := by
  have lim (u : ℝ) : Tendsto (fun n => charFun (bootLaw x n) u) atTop
      (𝓝 (charFun (gaussianReal 0 v) u)) := by
    have g : charFun (gaussianReal 0 v) u = ((Real.exp (-(u ^ 2 * v / 2)) : ℝ) : ℂ) := by
      rw [charFun_gaussianReal]
      push_cast
      congr 1
      simp
      ring
    rw [g]
    simp only [bootLaw_charFun]
    exact (powers_converge hx v.2 hV u).comp (tendsto_add_atTop_nat 1)
  obtain ⟨σ, pσ, eσ, conv⟩ := LimitTheorems.Levy.continuity (bootLaw x) lim
    (LimitTheorems.Levy.basic _).1.continuousAt
  have same : cdf σ = cdf (gaussianReal 0 v) := LimitTheorems.Levy.uniqueness eσ
  have := conv t (by rw [same]; exact cont.continuousAt)
  rwa [same] at this

/-- The distribution function of a law without atoms is continuous. -/
lemma cdf_continuous (ν : Measure ℝ) [IsProbabilityMeasure ν] (h : ∀ t, ν {t} = 0) :
    Continuous (cdf ν) := by
  rw [continuous_iff_continuousAt]
  intro t
  have e : Uniform.left ν t = cdf ν t := by
    rw [cdf_eq_real, Uniform.left, ← Set.Iio_union_right,
      measureReal_union (by simp) (measurableSet_singleton t)]
    simp [measureReal_def, h t]
  rw [continuousAt_iff_continuous_left'_right']
  exact ⟨by have := Uniform.left_tendsto ν t; rwa [e] at this,
    ((cdf ν).right_continuous t).mono Set.Ioi_subset_Ici_self⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → ℝ}

/-- Step 1. The variance of the data converges, by the strong law for `Xᵢ` and `Xᵢ²`. -/
lemma variance_converges (mX : ∀ i, Measurable (X i)) (ind : iIndepFun X P)
    (same : ∀ i, P.map (X i) = P.map (X 0)) (hC : ∀ i ω, |X i ω| ≤ C) :
    ∀ᵐ ω ∂P, Tendsto (spread fun i => X i ω) atTop
      (𝓝 (∫ ω, (X 0 ω - ∫ ω', X 0 ω' ∂P) ^ 2 ∂P)) := by
  obtain ⟨ω₀⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  have c0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 ω₀)
  have law {g : ℝ → ℝ} (mg : Measurable g) {K : ℝ} (hK : ∀ i ω, |g (X i ω)| ≤ K) :
      ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, g (X i ω)) / n) atTop
        (𝓝 (∫ ω, g (X 0 ω) ∂P)) := by
    apply MeasureTheory.StrongLaw.averages (X := fun i ω => g (X i ω)) (M := K ^ 4)
      (ind.comp (fun _ => g) fun _ => mg) (fun i => mg.comp (mX i))
    · exact fun i => MemLp.of_bound (mg.comp (mX i)).aestronglyMeasurable K
        (Eventually.of_forall (hK i))
    · intro i
      rw [← integral_map (f := g) (mX i).aemeasurable mg.aestronglyMeasurable, same i,
        integral_map (mX 0).aemeasurable mg.aestronglyMeasurable]
    · intro i
      calc _ ≤ ∫ _ω, K ^ 4 ∂P := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun ω => ?_)
              (integrable_const _) (Eventually.of_forall fun ω => ?_)
            · change 0 ≤ g (X i ω) ^ 4
              positivity
            · change g (X i ω) ^ 4 ≤ K ^ 4
              rw [← Even.pow_abs (by decide : Even 4)]
              exact pow_le_pow_left₀ (abs_nonneg _) (hK i ω) 4
        _ = _ := by simp
  have one := law measurable_id hC
  have two := law (g := fun x => x ^ 2) (by fun_prop) (K := C ^ 2) fun i ω => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hC i ω) 2
  have i1 : Integrable (X 0) P :=
    Integrable.of_bound (mX 0).aestronglyMeasurable C (Eventually.of_forall (hC 0))
  have i2 : Integrable (fun ω => X 0 ω ^ 2) P :=
    Integrable.of_bound ((mX 0).pow_const 2).aestronglyMeasurable (C ^ 2)
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hC 0 ω) 2)
  have v : ∫ ω, (X 0 ω - ∫ ω', X 0 ω' ∂P) ^ 2 ∂P =
      (∫ ω, X 0 ω ^ 2 ∂P) - (∫ ω, X 0 ω ∂P) ^ 2 := by
    set a := ∫ ω, X 0 ω ∂P with ha
    have e (ω : Ω) : (X 0 ω - a) ^ 2 = X 0 ω ^ 2 - 2 * a * X 0 ω + a ^ 2 := by ring
    simp only [e]
    rw [integral_add (f := fun ω => X 0 ω ^ 2 - 2 * a * X 0 ω) (i2.sub (i1.const_mul _))
      (integrable_const _), integral_sub i2 (i1.const_mul _), integral_const_mul, ← ha]
    simp
    ring
  filter_upwards [one, two] with ω a b
  rw [v]
  refine (b.sub (a.pow 2)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have n0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [id, spread]
  set M := avg (fun i => X i ω) n with hM
  have S : ∑ i ∈ Finset.range n, X i ω = n * M := by
    rw [hM, avg]; field_simp
  have e (i : ℕ) : (X i ω - M) ^ 2 = X i ω ^ 2 - 2 * M * X i ω + M ^ 2 := by ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, S,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp
  ring

/-- Step 3, the central limit theorem for the original observations. -/
lemma original (mX : ∀ i, Measurable (X i)) (ind : iIndepFun X P)
    (same : ∀ i, P.map (X i) = P.map (X 0)) (hC : ∀ i ω, |X i ω| ≤ C) {m : ℝ}
    (mean : ∫ ω, X 0 ω ∂P = m) {v : ℝ≥0} (var : ∫ ω, (X 0 ω - m) ^ 2 ∂P = v)
    (atom : ∀ t, gaussianReal 0 v {t} = 0) (t : ℝ) :
    Tendsto (fun n : ℕ => cdf (P.map fun ω => √n * (avg (fun i => X i ω) n - m)) t) atTop
      (𝓝 (cdf (gaussianReal 0 v) t)) := by
  have id' (i : ℕ) : IdentDistrib (X i) (X 0) P P :=
    ⟨(mX i).aemeasurable, (mX 0).aemeasurable, same i⟩
  have lp : MemLp (X 0) 2 P :=
    MemLp.of_bound (mX 0).aestronglyMeasurable C (Eventually.of_forall (hC 0))
  have V : Var[X 0; P].toNNReal = v := by
    rw [variance_eq_integral (mX 0).aemeasurable, mean, var, Real.toNNReal_coe]
  have c := tendstoInDistribution_inv_sqrt_mul_sum_sub (Y := id)
    (P' := gaussianReal 0 v) (by rw [V]; exact HasLaw.id) lp ind id'
  have mM (n : ℕ) : Measurable fun ω => √n * (avg (fun i => X i ω) n - m) := by
    unfold avg
    exact (((Finset.measurable_fun_sum _ fun i _ => mX i).div_const _).sub_const _).const_mul _
  have p := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' c.tendsto
    (E := Set.Iic t) (by
      rw [frontier_Iic]
      simpa using atom t)
  have p' := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp p
  simp only [Measure.coe_toProbabilityMeasure, Measure.map_id] at p'
  rw [cdf_eq_real]
  refine p'.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have := (Measure.isProbabilityMeasure_map_iff (μ := P) (mM n).aemeasurable).mpr inferInstance
  rw [cdf_eq_real]
  simp only [Function.comp_apply, measureReal_def]
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have r := Real.sqrt_pos.mpr n0
  have rr := Real.mul_self_sqrt n0.le
  congr 3
  funext ω
  rw [mean, avg, inv_mul_eq_iff_eq_mul₀ r.ne', ← mul_assoc, rr]
  field_simp

/-- prob.statistics.bootstrap.proof. For almost every outcome the bootstrap distribution of the
error of the mean has a distance from the true one that tends to zero, and both converge
uniformly to the normal distribution function. -/
theorem bootstrap (mX : ∀ i, Measurable (X i)) (ind : iIndepFun X P)
    (same : ∀ i, P.map (X i) = P.map (X 0)) (hC : ∀ i ω, |X i ω| ≤ C) {m s : ℝ} (hs : 0 < s)
    (mean : ∫ ω, X 0 ω ∂P = m) (var : ∫ ω, (X 0 ω - m) ^ 2 ∂P = s ^ 2) :
    (∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ => ⨆ t, |bootCdf (fun i => X i ω) n t -
        P.real {ω' | √n * (avg (fun i => X i ω') n - m) ≤ t}|) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => ⨆ t, |bootCdf (fun i => X i ω) n t -
        (gaussianReal 0 ⟨s ^ 2, sq_nonneg s⟩).real (Set.Iic t)|) atTop (𝓝 0)) ∧
    Tendsto (fun n : ℕ => ⨆ t, |P.real {ω' | √n * (avg (fun i => X i ω') n - m) ≤ t} -
      (gaussianReal 0 ⟨s ^ 2, sq_nonneg s⟩).real (Set.Iic t)|) atTop (𝓝 0) := by
  set v : ℝ≥0 := ⟨s ^ 2, sq_nonneg s⟩ with hv
  have v0 : v ≠ 0 := fun h => (pow_pos hs 2).ne' (congrArg NNReal.toReal h)
  have atom (t : ℝ) : gaussianReal 0 v {t} = 0 := by
    have := nullSingletonClass_gaussianReal (μ := 0) v0
    exact measure_singleton t
  have cont := cdf_continuous (gaussianReal 0 v) atom
  let ρ (n : ℕ) : Measure ℝ := P.map fun ω => √n * (avg (fun i => X i ω) n - m)
  have mM (n : ℕ) : Measurable fun ω => √n * (avg (fun i => X i ω) n - m) := by
    unfold avg
    exact (((Finset.measurable_fun_sum _ fun i _ => mX i).div_const _).sub_const _).const_mul _
  have pρ (n : ℕ) : IsProbabilityMeasure (ρ n) :=
    (Measure.isProbabilityMeasure_map_iff (mM n).aemeasurable).mpr inferInstance
  have cρ (n : ℕ) (t : ℝ) : cdf (ρ n) t =
      P.real {ω' | √n * (avg (fun i => X i ω') n - m) ≤ t} := by
    rw [cdf_eq_real, map_measureReal_apply (mM n) measurableSet_Iic]; rfl
  have true_side : Tendsto (fun n => Uniform.dist (ρ n) (gaussianReal 0 v)) atTop (𝓝 0) :=
    (Uniform.uniform _).2 cont ρ pρ (original mX ind same hC mean var atom)
  refine ⟨?_, ?_⟩
  · filter_upwards [variance_converges mX ind same hC] with ω hω
    rw [mean, var] at hω
    have boot_side : Tendsto (fun n => Uniform.dist (bootLaw (fun i => X i ω) n)
        (gaussianReal 0 v)) atTop (𝓝 0) :=
      (Uniform.uniform _).2 cont _ inferInstance (fixed_data (fun i => hC i ω) hω cont)
    constructor
    · rw [← tendsto_add_atTop_iff_nat 1]
      have sum := boot_side.add (true_side.comp (tendsto_add_atTop_nat 1))
      rw [add_zero] at sum
      refine squeeze_zero (fun n => Real.iSup_nonneg fun t => abs_nonneg _) (fun n => ?_) sum
      refine ciSup_le fun t => ?_
      rw [← bootLaw_cdf, ← cρ]
      have a := Uniform.le_dist (gaussianReal 0 v) (bootLaw (fun i => X i ω) n) t
      have b := Uniform.le_dist (gaussianReal 0 v) (ρ (n + 1)) t
      rw [abs_sub_comm] at b
      exact (abs_sub_le _ (cdf (gaussianReal 0 v) t) _).trans (add_le_add a b)
    · rw [← tendsto_add_atTop_iff_nat 1]
      refine boot_side.congr fun n => iSup_congr fun t => ?_
      rw [bootLaw_cdf, cdf_eq_real]
  · refine true_side.congr fun n => iSup_congr fun t => ?_
    rw [cρ, cdf_eq_real]

end Arche.Lessons.Statistics.Bootstrap

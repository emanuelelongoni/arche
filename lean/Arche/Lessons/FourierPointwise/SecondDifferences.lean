import Mathlib
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Sinc

open MeasureTheory Filter Topology
noncomputable section
open scoped Real

namespace Arche.Lessons.FourierPointwise.SecondDifferences

/-- Riemann's weight: `u(0) = 1` and `u(t) = (sin πt / πt)²` for `t ≠ 0`. -/
def u (t : ℝ) : ℝ := if t = 0 then 1 else (Real.sin (π * t) / (π * t)) ^ 2

lemma u_sinc : u = fun t => Real.sinc (π * t) ^ 2 := by
  funext t
  by_cases h : t = 0
  · simp [u, h]
  · rw [u, ite_eq_right h, Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero h)]

@[simp] lemma u_zero : u 0 = 1 := by simp [u]

/-- Step 1. The weight has a continuous derivative. -/
lemma u_smooth : ContDiff ℝ 1 u := by
  rw [u_sinc]
  exact (Real.contDiff_sinc.comp (contDiff_const.mul contDiff_id)).pow 2

lemma u_deriv (t : ℝ) : HasDerivAt u (deriv u t) t :=
  (u_smooth.differentiable one_ne_zero t).hasDerivAt

/-- The absolute value of the derivative. -/
def v (t : ℝ) : ℝ := |deriv u t|

lemma v_cont : Continuous v := (u_smooth.continuous_deriv le_rfl).abs
lemma v_pos (t : ℝ) : 0 ≤ v t := abs_nonneg _

/-- Step 1. The bound of the derivative for `t ≥ 1`. -/
lemma v_le {t : ℝ} (ht : 1 ≤ t) : v t ≤ t ^ (-2 : ℝ) := by
  have h0 : 0 < t := by linarith
  have hπ := Real.pi_gt_three
  have hp : π * t ≠ 0 := by positivity
  have d : HasDerivAt u (2 * Real.sin (π*t) * Real.cos (π*t) / (π * t^2)
      - 2 * Real.sin (π*t) ^ 2 / (π ^ 2 * t ^ 3)) t := by
    have h1 : HasDerivAt (fun y : ℝ => π * y) π t := by
      simpa using (hasDerivAt_id t).const_mul π
    have h2 := ((h1.sin.div h1 hp).pow 2)
    refine (h2.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [eventually_ne_nhds h0.ne'] with y hy
      simp [u, hy]
    · simp only [Pi.div_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; field_simp
  rw [v, d.deriv, Real.rpow_neg h0.le, Real.rpow_two]
  have s1 : |2 * Real.sin (π*t) * Real.cos (π*t)| ≤ 1 := by
    rw [← Real.sin_two_mul]; exact Real.abs_sin_le_one _
  have s2 : Real.sin (π*t) ^ 2 ≤ 1 := Real.sin_sq_le_one _
  have b1 : |2 * Real.sin (π*t) * Real.cos (π*t) / (π * t^2)| ≤ 1 / 3 * (t^2)⁻¹ := by
    rw [abs_div, abs_of_pos (by positivity : 0 < π * t^2), div_le_iff₀ (by positivity)]
    refine s1.trans ?_
    rw [show 1 / 3 * (t^2)⁻¹ * (π * t^2) = π / 3 by field_simp]
    linarith
  have b2 : |2 * Real.sin (π*t) ^ 2 / (π ^ 2 * t ^ 3)| ≤ 2 / 9 * (t^2)⁻¹ := by
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    rw [show 2 / 9 * (t^2)⁻¹ * (π ^ 2 * t ^ 3) = 2 / 9 * π ^ 2 * t by field_simp]
    nlinarith
  have := abs_sub (2 * Real.sin (π*t) * Real.cos (π*t) / (π * t^2))
    (2 * Real.sin (π*t) ^ 2 / (π ^ 2 * t ^ 3))
  have : 0 ≤ (t^2)⁻¹ := by positivity
  linarith

/-- Step 1. The total change is finite. -/
lemma v_int : IntegrableOn v (Set.Ioi 0) := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ((v_cont.integrableOn_Icc (a := 0) (b := 1)).mono_set Set.Ioc_subset_Icc_self) ?_
  refine (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) one_pos).mono'
    v_cont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (v_pos t)]
  exact v_le (le_of_lt ht)

/-- The total change `V` of the weight. -/
def V : ℝ := ∫ t in Set.Ioi 0, v t

lemma V_pos : 0 ≤ V := integral_nonneg v_pos

lemma part_le {b : ℝ} (hb : 0 ≤ b) : ∫ t in (0:ℝ)..b, v t ≤ V := by
  rw [intervalIntegral.integral_of_le hb]
  exact setIntegral_mono_set v_int (Eventually.of_forall v_pos)
    (Eventually.of_forall fun _ hx => Set.Ioc_subset_Ioi_self hx)

lemma change {x y : ℝ} (h : x ≤ y) : |u x - u y| ≤ ∫ t in x..y, v t := by
  rw [abs_sub_comm, ← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => u_deriv t)
    ((u_smooth.continuous_deriv le_rfl).intervalIntegrable _ _)]
  exact intervalIntegral.abs_integral_le_integral_abs h

lemma u_lim {h : ℝ} (hh : 0 < h) : Tendsto (fun N : ℕ => u (N * h)) atTop (𝓝 0) := by
  have t : Tendsto (fun N : ℕ => (N : ℝ) * h) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hh
  have t2 : Tendsto (fun y : ℝ => 1 / (π * y)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop Real.pi_pos)
  have t3 := (t2.pow 2).comp t
  rw [zero_pow two_ne_zero] at t3
  refine squeeze_zero' (Eventually.of_forall fun N => by rw [u_sinc]; positivity) ?_ t3
  filter_upwards [eventually_gt_atTop 0] with N hN
  have : (N : ℝ) * h ≠ 0 := by positivity
  simp only [u, this, ite_false, Function.comp, div_pow]
  exact div_le_div_of_nonneg_right (by simpa using Real.sin_sq_le_one _) (by positivity)

/-- Step 2. Partial summation. -/
lemma abel (a : ℕ → ℂ) (h : ℝ) (N : ℕ) :
    ∑ n ∈ Finset.range (N+1), a n * u (n * h) =
      (∑ k ∈ Finset.range (N+1), a k) * u (N * h) +
      ∑ n ∈ Finset.range N, (∑ k ∈ Finset.range (n+1), a k) * ((u (n * h) - u ((n+1 : ℕ) * h) : ℝ) : ℂ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ a (N+1), Finset.sum_range_succ
      (fun n => (∑ k ∈ Finset.range (n+1), a k) * ((u (n * h) - u ((n+1 : ℕ) * h) : ℝ) : ℂ)) N]
    push_cast; ring

lemma pieces (h : ℝ) (N : ℕ) :
    ∑ n ∈ Finset.range N, ∫ t in (n * h)..((n+1 : ℕ) * h), v t = ∫ t in (0:ℝ)..(N * h), v t := by
  have := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := v)
    (a := fun n : ℕ => (n : ℝ) * h) (n := N) fun k _ => v_cont.intervalIntegrable _ _
  simpa using this

/-- Step 2 for the sum zero. -/
lemma riemann_zero (a : ℕ → ℂ) (ha : Tendsto (fun N => ∑ n ∈ Finset.range N, a n) atTop (𝓝 0)) :
    ∃ G : ℝ → ℂ, (∀ h, 0 < h →
      Tendsto (fun N => ∑ n ∈ Finset.range N, a n * u (n * h)) atTop (𝓝 (G h))) ∧
      Tendsto G (𝓝[>] 0) (𝓝 0) := by
  let p : ℕ → ℂ := fun n => ∑ k ∈ Finset.range (n+1), a k
  have hp : Tendsto p atTop (𝓝 0) := (tendsto_add_atTop_iff_nat 1).mpr ha
  obtain ⟨T, hT⟩ : ∃ T, ∀ n, ‖p n‖ ≤ T := by
    obtain ⟨T, hT⟩ := (Metric.isBounded_range_of_tendsto p hp).exists_norm_le
    exact ⟨T, fun n => hT _ ⟨n, rfl⟩⟩
  have hT0 : 0 ≤ T := (norm_nonneg _).trans (hT 0)
  let d : ℝ → ℕ → ℝ := fun h n => u (n * h) - u ((n+1 : ℕ) * h)
  let W : ℝ → ℕ → ℝ := fun h n => ∫ t in (n * h)..((n+1 : ℕ) * h), v t
  have le {h : ℝ} (hh : 0 < h) (n : ℕ) : (n : ℝ) * h ≤ (n+1 : ℕ) * h :=
    mul_le_mul_of_nonneg_right (by push_cast; linarith) hh.le
  have dW {h : ℝ} (hh : 0 < h) (n : ℕ) : |d h n| ≤ W h n := change (le hh n)
  have W0 {h : ℝ} (hh : 0 < h) (n : ℕ) : 0 ≤ W h n := (abs_nonneg _).trans (dW hh n)
  have sumW {h : ℝ} (hh : 0 < h) (N : ℕ) : ∑ n ∈ Finset.range N, W h n ≤ V := by
    simp only [W, pieces]; exact part_le (by positivity)
  have sW {h : ℝ} (hh : 0 < h) : Summable (W h) := summable_of_sum_range_le (W0 hh) (sumW hh)
  have nb {h : ℝ} (hh : 0 < h) (n : ℕ) : ‖p n * (d h n : ℂ)‖ ≤ ‖p n‖ * W h n := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (dW hh n) (norm_nonneg _)
  have sn {h : ℝ} (hh : 0 < h) : Summable fun n => ‖p n‖ * W h n :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (norm_nonneg _) (W0 hh n))
      (fun n => mul_le_mul_of_nonneg_right (hT n) (W0 hh n)) ((sW hh).mul_left T)
  refine ⟨fun h => ∑' n, p n * (d h n : ℂ), fun h hh => ?_, ?_⟩
  · rw [← tendsto_add_atTop_iff_nat 1]
    simp only [abel]
    have t1 : Tendsto (fun N => p N * (u (N * h) : ℂ)) atTop (𝓝 0) := by
      have := hp.mul (Complex.continuous_ofReal.tendsto 0 |>.comp (u_lim hh))
      simpa using this
    have t2 := (Summable.of_norm_bounded (sn hh) (nb hh)).hasSum.tendsto_sum_nat
    have t3 := t1.add t2
    rw [zero_add] at t3
    exact t3
  · rw [NormedAddGroup.tendsto_nhds_zero]
    intro η hη
    have hV := V_pos
    let ε := η / (2 * (V + 1))
    have hε : 0 < ε := by positivity
    have small : ε * V < η / 2 := by
      have : ε * (V + 1) = η / 2 := by simp only [ε]; field_simp
      nlinarith
    obtain ⟨m, hm⟩ := eventually_atTop.mp ((NormedAddGroup.tendsto_nhds_zero.mp hp) ε hε)
    have t : Tendsto (fun h : ℝ => T * ∫ t in (0:ℝ)..(m * h), v t) (𝓝[>] 0) (𝓝 0) := by
      have c : Continuous fun h : ℝ => T * ∫ t in (0:ℝ)..(m * h), v t :=
        continuous_const.mul ((intervalIntegral.continuous_primitive
          (fun a b => v_cont.intervalIntegrable a b) 0).comp (by fun_prop))
      have := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa using this
    filter_upwards [t.eventually (gt_mem_nhds (half_pos hη)), self_mem_nhdsWithin] with h h1 hh
    replace hh : 0 < h := hh
    have bound : ‖∑' n, p n * (d h n : ℂ)‖ ≤ T * (∫ t in (0:ℝ)..(m * h), v t) + ε * V := by
      refine (tsum_of_norm_bounded (sn hh).hasSum (nb hh)).trans ?_
      rw [← (sn hh).sum_add_tsum_nat_add m]
      refine add_le_add ?_ ?_
      · rw [← pieces, Finset.mul_sum]
        exact Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_right (hT n) (W0 hh n)
      · have s1 : Summable fun n => W h (n + m) := (summable_nat_add_iff m).mpr (sW hh)
        have s2 : Summable fun n => ‖p (n+m)‖ * W h (n + m) :=
          (summable_nat_add_iff (f := fun n => ‖p n‖ * W h n) m).mpr (sn hh)
        have l : ∑' n, ‖p (n+m)‖ * W h (n+m) ≤ ∑' n, ε * W h (n+m) :=
          s2.tsum_le_tsum (fun n => mul_le_mul_of_nonneg_right (hm _ (by omega)).le (W0 hh _))
            (s1.mul_left ε)
        refine l.trans ?_
        rw [tsum_mul_left]
        refine mul_le_mul_of_nonneg_left ?_ hε.le
        have e := (sW hh).sum_add_tsum_nat_add m
        have : ∑' n, W h n ≤ V := Real.tsum_le_of_sum_range_le (W0 hh) (sumW hh)
        have : 0 ≤ ∑ n ∈ Finset.range m, W h n := Finset.sum_nonneg fun n _ => W0 hh n
        linarith
    linarith

/-- ana.fourier-pointwise.second-differences.proof (a). Riemann's way to sum a series. -/
theorem riemann (a : ℕ → ℂ) (s : ℂ)
    (ha : Tendsto (fun N => ∑ n ∈ Finset.range N, a n) atTop (𝓝 s)) :
    ∃ G : ℝ → ℂ, (∀ h, 0 < h →
      Tendsto (fun N => ∑ n ∈ Finset.range N, a n * u (n * h)) atTop (𝓝 (G h))) ∧
      Tendsto G (𝓝[>] 0) (𝓝 s) := by
  let b : ℕ → ℂ := fun n => a n - if n = 0 then s else 0
  have sb (N : ℕ) : ∑ n ∈ Finset.range (N+1), b n = ∑ n ∈ Finset.range (N+1), a n - s := by
    simp [b, Finset.sum_sub_distrib]
  have hb : Tendsto (fun N => ∑ n ∈ Finset.range N, b n) atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    simp only [sb]
    simpa using ((tendsto_add_atTop_iff_nat 1).mpr ha).sub_const s
  obtain ⟨G, h1, h2⟩ := riemann_zero b hb
  refine ⟨fun h => G h + s, fun h hh => ?_, by simpa using h2.add_const s⟩
  rw [← tendsto_add_atTop_iff_nat 1]
  refine (((tendsto_add_atTop_iff_nat 1).mpr (h1 h hh)).add_const s).congr fun N => ?_
  have : ∑ n ∈ Finset.range (N+1), (if n = 0 then s else 0) * (u (n * h) : ℂ) = s := by
    rw [Finset.sum_eq_single 0] <;> simp
  simp only [b, sub_mul, Finset.sum_sub_distrib, this, sub_add_cancel]

/-- The hypothesis of Schwarz's lemma for a real function. -/
def Flat (F : ℝ → ℝ) : Prop :=
  ∀ x, Tendsto (fun h : ℝ => (F (x+h) + F (x-h) - 2 * F x) / h ^ 2) (𝓝[≠] 0) (𝓝 0)

/-- Step 3. A small parabola moves the maximum inside. -/
lemma below {H : ℝ → ℝ} (hc : Continuous H) (hf : Flat H) {a b : ℝ} (ha : H a = 0) (hb : H b = 0)
    {c : ℝ} (hac : a < c) (hcb : c < b) : H c ≤ 0 := by
  by_contra! pos
  let ε := H c / (2 * (b - a) ^ 2)
  have hab : 0 < b - a := by linarith
  have hε : 0 < ε := by positivity
  let H₁ : ℝ → ℝ := fun x => H x + ε * ((x - a) * (x - b))
  have h1c : 0 < H₁ c := by
    have e : ε * (b - a) ^ 2 = H c / 2 := by simp only [ε]; field_simp
    have : -((c - a) * (c - b)) ≤ (b - a) ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_left this hε.le
    simp only [H₁]; linarith
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (by linarith : a ≤ b))
    (show ContinuousOn H₁ (Set.Icc a b) from (by fun_prop : Continuous H₁).continuousOn)
  have hxc : H₁ c ≤ H₁ x := hmax ⟨hac.le, hcb.le⟩
  have xa : a < x := lt_of_le_of_ne hx.1 (by rintro rfl; simp [H₁, ha] at hxc; linarith)
  have xb : x < b := lt_of_le_of_ne hx.2 (by rintro rfl; simp [H₁, hb] at hxc; linarith)
  have : (0 : ℝ) ≤ -(2 * ε) := by
    refine le_of_tendsto (hf x) ?_
    have small : ∀ᶠ h : ℝ in 𝓝[≠] 0, |h| < min (x - a) (b - x) := by
      refine eventually_nhdsWithin_of_eventually_nhds ?_
      have := (continuous_abs.tendsto (0:ℝ)).eventually
        (gt_mem_nhds (show |(0:ℝ)| < min (x - a) (b - x) by
          rw [abs_zero]; exact lt_min (by linarith) (by linarith)))
      exact this
    filter_upwards [small, self_mem_nhdsWithin] with h hh h0
    have h0' : 0 < h ^ 2 := by have : h ≠ 0 := h0; positivity
    obtain ⟨l1, l2⟩ := lt_min_iff.mp hh
    have := abs_lt.mp l1
    have := abs_lt.mp l2
    have p1 : H₁ (x+h) ≤ H₁ x := hmax ⟨by linarith, by linarith⟩
    have p2 : H₁ (x-h) ≤ H₁ x := hmax ⟨by linarith, by linarith⟩
    rw [div_le_iff₀ h0']
    simp only [H₁] at p1 p2
    linarith
  linarith

/-- Step 3 for real functions. -/
lemma schwarz_real {F : ℝ → ℝ} (hc : Continuous F) (hf : Flat F) : ∃ a b, ∀ x, F x = a * x + b := by
  have chord (a b : ℝ) (hab : a < b) (x : ℝ) (ha : a < x) (hb : x < b) :
      F x = F a + (F b - F a) / (b - a) * (x - a) := by
    let m := (F b - F a) / (b - a)
    let H : ℝ → ℝ := fun y => F y - (F a + m * (y - a))
    have Ha : H a = 0 := by simp [H]
    have Hb : H b = 0 := by
      have : b - a ≠ 0 := by linarith
      simp only [H, m]; field_simp; ring
    have Hc : Continuous H := by fun_prop
    have Hf : Flat H := fun y => (hf y).congr fun h => by simp only [H]; congr 1; ring
    have Hf' : Flat (fun y => -H y) := fun y => by
      simpa using (Hf y).neg.congr fun h => by rw [← neg_div]; congr 1; ring
    have p := below Hc Hf Ha Hb ha hb
    have q := below Hc.neg Hf' (by simp [Ha]) (by simp [Hb]) ha hb
    rw [Pi.neg_apply] at q
    have : H x = 0 := le_antisymm p (by linarith)
    simp only [H, m] at this
    linarith
  refine ⟨F 1 - F 0, F 0, fun x => ?_⟩
  let A := |x| + 2
  have hx := abs_le.mp (le_refl |x|)
  have hx0 := abs_nonneg x
  have c := chord (-A) A (by simp only [A]; linarith)
  have cx := c x (by simp only [A]; linarith) (by simp only [A]; linarith)
  have c0 := c 0 (by simp only [A]; linarith) (by simp only [A]; linarith)
  have c1 := c 1 (by simp only [A]; linarith) (by simp only [A]; linarith)
  rw [cx, c0, c1]; ring

/-- ana.fourier-pointwise.second-differences.proof (b). Schwarz's lemma. -/
theorem schwarz (F : ℝ → ℂ) (hc : Continuous F)
    (hf : ∀ x : ℝ, Tendsto (fun h : ℝ => (F (x+h) + F (x-h) - 2 * F x) / (h : ℂ) ^ 2) (𝓝[≠] 0) (𝓝 0)) :
    ∃ a b : ℂ, ∀ x : ℝ, F x = a * x + b := by
  obtain ⟨a, b, h1⟩ := schwarz_real (F := fun x => (F x).re) (by fun_prop) fun x => by
    refine ((Complex.continuous_re.tendsto 0).comp (hf x)).congr fun h => ?_
    simp only [Function.comp, ← Complex.ofReal_pow, Complex.div_ofReal_re]
    simp
  obtain ⟨a', b', h2⟩ := schwarz_real (F := fun x => (F x).im) (by fun_prop) fun x => by
    refine ((Complex.continuous_im.tendsto 0).comp (hf x)).congr fun h => ?_
    simp only [Function.comp, ← Complex.ofReal_pow, Complex.div_ofReal_im]
    simp
  refine ⟨⟨a, a'⟩, ⟨b, b'⟩, fun x => Complex.ext ?_ ?_⟩
  · simpa using h1 x
  · simpa using h2 x

/-- ana.fourier-pointwise.second-differences.proof. Both lemmas: Riemann's way to sum a series
gives the usual sum, and a continuous function with small second differences is a line. -/
theorem secondDifferences :
    (∀ (a : ℕ → ℂ) (s : ℂ), Tendsto (fun N => ∑ n ∈ Finset.range N, a n) atTop (𝓝 s) →
      ∃ G : ℝ → ℂ, (∀ h, 0 < h →
        Tendsto (fun N => ∑ n ∈ Finset.range N, a n * u (n * h)) atTop (𝓝 (G h))) ∧
        Tendsto G (𝓝[>] 0) (𝓝 s)) ∧
    (∀ F : ℝ → ℂ, Continuous F →
      (∀ x : ℝ, Tendsto (fun h : ℝ => (F (x+h) + F (x-h) - 2 * F x) / (h : ℂ) ^ 2)
        (𝓝[≠] 0) (𝓝 0)) → ∃ a b : ℂ, ∀ x : ℝ, F x = a * x + b) :=
  ⟨riemann, schwarz⟩

end Arche.Lessons.FourierPointwise.SecondDifferences

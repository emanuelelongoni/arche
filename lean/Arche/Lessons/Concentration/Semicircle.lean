import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.ContinuousMap.Weierstrass
import Arche.Lessons.Concentration.WignerMoments

/-!
The semicircle law. The moments of the half circle are the Catalan numbers, and for a sequence of
finite families of reals the convergence of all moments to them gives the convergence of the
proportions in all intervals. Both parts are deterministic; the only input about random matrices is
the theorem `WignerMoments.moments`.
-/

namespace Arche.Lessons.Concentration.Semicircle

open Finset MeasureTheory Filter Topology Real
open WignerMoments (limitMoment limitMoment_even)

/-! ### Step 1: the moments of the half circle -/

/-- The density of the half circle; the root is `0` outside `[-2, 2]`. -/
noncomputable def density (x : ℝ) : ℝ := 1 / (2 * π) * √(4 - x ^ 2)

theorem density_continuous : Continuous density := by unfold density; fun_prop

theorem density_nonneg (x : ℝ) : 0 ≤ density x := by unfold density; positivity

theorem density_le (x : ℝ) : density x ≤ 1 := by
  have h1 : √(4 - x ^ 2) ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; nlinarith [sq_nonneg x]
  have h2 := Real.two_le_pi
  rw [density, one_div, inv_mul_le_iff₀ (by positivity)]
  linarith

/-- `J_l`, the integral of `sin ^ (2 l)`. -/
noncomputable def J (l : ℕ) : ℝ := ∫ θ in (-(π / 2))..(π / 2), sin θ ^ (2 * l)

theorem J_zero : J 0 = π := by simp [J]

theorem J_succ (l : ℕ) : J (l + 1) = (2 * l + 1) / (2 * l + 2) * J l := by
  rw [J, J, show 2 * (l + 1) = 2 * l + 2 by ring, integral_sin_pow]
  simp

/-- The substitution `x = 2 sin θ`. -/
theorem substitution (l : ℕ) : ∫ x in (-2 : ℝ)..2, x ^ (2 * l) * density x =
    2 ^ (2 * l + 1) / π * ∫ θ in (-(π / 2))..(π / 2), sin θ ^ (2 * l) * cos θ ^ 2 := by
  have h := intervalIntegral.integral_comp_mul_deriv (a := -(π / 2)) (b := π / 2)
    (f := fun θ => 2 * sin θ) (f' := fun θ => 2 * cos θ) (g := fun x => x ^ (2 * l) * density x)
    (fun θ _ => (hasDerivAt_sin θ).const_mul 2) (by fun_prop)
    ((continuous_pow _).mul density_continuous)
  simp only [Function.comp_def, sin_neg, sin_pi_div_two, mul_neg, mul_one] at h
  rw [← h, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ hθ => ?_
  rw [Set.uIcc_of_le (by linarith [pi_pos])] at hθ
  have hc : 0 ≤ cos θ := cos_nonneg_of_mem_Icc hθ
  have hr : √(4 - (2 * sin θ) ^ 2) = 2 * cos θ := by
    rw [show 4 - (2 * sin θ) ^ 2 = (2 * cos θ) ^ 2 by nlinarith [sin_sq_add_cos_sq θ],
      Real.sqrt_sq (by linarith)]
  simp only [density, hr]
  have := pi_ne_zero
  field_simp
  ring

theorem even_moment (l : ℕ) : ∫ x in (-2 : ℝ)..2, x ^ (2 * l) * density x =
    2 ^ (2 * l + 1) / π * (J l / (2 * l + 2)) := by
  rw [substitution]
  congr 1
  have h1 : ∫ θ in (-(π / 2))..(π / 2), sin θ ^ (2 * l) * cos θ ^ 2 = J l - J (l + 1) := by
    rw [J, J, ← intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    change _ = sin θ ^ (2 * l) - sin θ ^ (2 * (l + 1))
    rw [cos_sq']; ring
  rw [h1, J_succ]
  field_simp
  ring

theorem catalan_step (l : ℕ) :
    (catalan (l + 1) : ℝ) = 2 * (2 * l + 1) / (l + 2) * catalan l := by
  have h1 := Nat.succ_mul_centralBinom_succ l
  rw [← succ_mul_catalan_eq_centralBinom, ← succ_mul_catalan_eq_centralBinom] at h1
  have h2 : ((l : ℝ) + 1) * ((l + 1 + 1) * catalan (l + 1)) =
      2 * (2 * l + 1) * ((l + 1) * catalan l) := by exact_mod_cast h1
  have h3 : ((l : ℝ) + 1) * ((l + 2) * catalan (l + 1)) =
      (l + 1) * (2 * (2 * l + 1) * catalan l) := by linarith
  have h4 := mul_left_cancel₀ (by positivity) h3
  field_simp
  linarith

theorem even_catalan (l : ℕ) : ∫ x in (-2 : ℝ)..2, x ^ (2 * l) * density x = catalan l := by
  induction l with
  | zero =>
    rw [even_moment, J_zero]
    simp
  | succ l ih =>
    rw [even_moment] at ih
    rw [even_moment, J_succ, catalan_step, ← ih]
    have := pi_ne_zero
    push_cast
    field_simp
    ring

/-- Step 1. -/
theorem half_circle (k : ℕ) : ∫ x in (-2 : ℝ)..2, x ^ k * density x = limitMoment k := by
  rcases Nat.even_or_odd k with he | ho
  · obtain ⟨l, rfl⟩ := he
    rw [← two_mul, limitMoment_even, even_catalan]
  · have h := intervalIntegral.integral_comp_neg (a := (-2 : ℝ)) (b := 2)
      (fun x => x ^ k * density x)
    simp only [density, neg_sq, ho.neg_pow, neg_mul, intervalIntegral.integral_neg, neg_neg] at h
    rw [limitMoment, ite_eq_right (Nat.not_even_iff_odd.mpr ho)]
    simp only [density]
    linarith

theorem limitMoment_le (l : ℕ) : limitMoment (2 * l) ≤ 4 ^ l := by
  rw [limitMoment_even]
  have h1 : catalan l ≤ l.centralBinom := by
    rw [← succ_mul_catalan_eq_centralBinom]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos l)
  have h2 : l.centralBinom ≤ 2 ^ (2 * l) := Nat.choose_le_two_pow _ _
  rw [pow_mul] at h2
  exact_mod_cast h1.trans h2

/-! ### Step 2: continuous functions -/

section Deterministic

variable (x : ∀ n : ℕ, Fin n → ℝ)

/-- The mean of the values of `g` at the `n` points of the family number `n`. -/
noncomputable def mean (n : ℕ) (g : ℝ → ℝ) : ℝ := (1 / n : ℝ) * ∑ i, g (x n i)

theorem mean_mono (n : ℕ) {f g : ℝ → ℝ} (h : ∀ y, f y ≤ g y) : mean x n f ≤ mean x n g :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => h _) (by positivity)

theorem mean_poly (H : ∀ k, Tendsto (fun n => mean x n (· ^ k)) atTop (𝓝 (limitMoment k)))
    (p : Polynomial ℝ) :
    Tendsto (fun n => mean x n p.eval) atTop (𝓝 (∫ y in (-2 : ℝ)..2, p.eval y * density y)) := by
  have h1 (n) : mean x n p.eval = ∑ k ∈ range (p.natDegree + 1), p.coeff k * mean x n (· ^ k) := by
    simp only [mean, Polynomial.eval_eq_sum_range, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have h2 : ∫ y in (-2 : ℝ)..2, p.eval y * density y =
      ∑ k ∈ range (p.natDegree + 1), p.coeff k * limitMoment k := by
    simp only [Polynomial.eval_eq_sum_range, sum_mul, mul_assoc]
    have hi (k : ℕ) (_ : k ∈ range (p.natDegree + 1)) : IntervalIntegrable
        (fun y => p.coeff k * (y ^ k * density y)) volume (-2) 2 :=
      (continuous_const.mul ((continuous_pow k).mul density_continuous)).intervalIntegrable _ _
    rw [intervalIntegral.integral_finsetSum hi]
    exact sum_congr rfl fun k _ => by rw [intervalIntegral.integral_const_mul, half_circle]
  simp_rw [h1, h2]
  exact tendsto_finsetSum _ fun k _ => (H k).const_mul _

/-- Outside a bounded interval a polynomial is dominated by an even power. -/
theorem poly_growth (p : Polynomial ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ y : ℝ, 1 ≤ |y| → |p.eval y| ≤ C * y ^ (2 * p.natDegree) := by
  refine ⟨∑ k ∈ range (p.natDegree + 1), |p.coeff k|, by positivity, fun y hy => ?_⟩
  rw [Polynomial.eval_eq_sum_range, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
  rw [abs_mul, abs_pow, pow_mul, ← sq_abs, ← pow_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hy (by rw [mem_range] at hk; omega))
    (abs_nonneg _)

theorem density_mass : ∫ y in (-2 : ℝ)..2, density y = 1 := by
  have := half_circle 0
  simpa [limitMoment] using this

/-- Step 2, for one sequence of families whose moments converge. -/
theorem mean_continuous (H : ∀ k, Tendsto (fun n => mean x n (· ^ k)) atTop (𝓝 (limitMoment k)))
    (g : ℝ → ℝ) (hg : Continuous g) (hb : ∃ R, ∀ y, R < |y| → g y = 0) :
    Tendsto (fun n => mean x n g) atTop (𝓝 (∫ y in (-2 : ℝ)..2, g y * density y)) := by
  obtain ⟨R₀, hR₀⟩ := hb
  set R := max R₀ 3
  have hR3 : 3 ≤ R := le_max_right _ _
  have hR (y) (hy : R < |y|) : g y = 0 := hR₀ y ((le_max_left _ _).trans_lt hy)
  rw [Metric.tendsto_nhds]
  intro δ hδ
  set ε := δ / 5
  have hε : 0 < ε := by positivity
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-R) R g hg.continuousOn ε hε
  obtain ⟨C, hC, hgrow⟩ := poly_growth p
  set j := p.natDegree
  -- the choice of the exponent `i`
  obtain ⟨i, hi⟩ : ∃ i : ℕ, C * 4 ^ j * (4 / 9 : ℝ) ^ i < ε := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 4 / 9)
      (by norm_num)).const_mul (C * 4 ^ j)
    rw [mul_zero] at this
    exact (this.eventually (gt_mem_nhds hε)).exists
  have tail (y : ℝ) : |g y - p.eval y| ≤ ε + C * (R ^ (2 * i))⁻¹ * y ^ (2 * (j + i)) := by
    have h0 : 0 ≤ y ^ (2 * (j + i)) := by rw [pow_mul]; positivity
    by_cases hy : |y| ≤ R
    · have := hp y (abs_le.mp hy)
      rw [abs_sub_comm] at this
      have : 0 ≤ C * (R ^ (2 * i))⁻¹ * y ^ (2 * (j + i)) := by positivity
      linarith
    · rw [not_le] at hy
      rw [hR y hy, zero_sub, abs_neg]
      refine (hgrow y (by linarith)).trans ?_
      have h1 : R ^ (2 * i) ≤ y ^ (2 * i) := by
        rw [pow_mul y, ← sq_abs, ← pow_mul]; exact pow_le_pow_left₀ (by linarith) hy.le _
      have h2 : 1 ≤ (R ^ (2 * i))⁻¹ * y ^ (2 * i) := by
        rw [inv_mul_eq_div, one_le_div (by positivity)]; exact h1
      have h3 : 0 ≤ C * y ^ (2 * j) := by rw [pow_mul]; positivity
      calc C * y ^ (2 * j) ≤ C * y ^ (2 * j) * ((R ^ (2 * i))⁻¹ * y ^ (2 * i)) :=
            le_mul_of_one_le_right h3 h2
        _ = C * (R ^ (2 * i))⁻¹ * y ^ (2 * (j + i)) := by rw [mul_add, pow_add]; ring
        _ ≤ _ := by linarith
  have close (n : ℕ) : |mean x n g - mean x n p.eval| ≤
      ε + C * (R ^ (2 * i))⁻¹ * mean x n (· ^ (2 * (j + i))) := by
    calc |mean x n g - mean x n p.eval|
        = |(1 / n : ℝ) * ∑ k, (g (x n k) - p.eval (x n k))| := by
          rw [mean, mean, sum_sub_distrib, mul_sub]
      _ ≤ (1 / n : ℝ) * ∑ k, (ε + C * (R ^ (2 * i))⁻¹ * (x n k) ^ (2 * (j + i))) := by
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / n)]
          exact mul_le_mul_of_nonneg_left
            ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => tail _)) (by positivity)
      _ = (1 / n : ℝ) * (n * ε) + C * (R ^ (2 * i))⁻¹ * mean x n (· ^ (2 * (j + i))) := by
          rw [sum_add_distrib, mean, ← mul_sum, sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          ring
      _ ≤ _ := by
          gcongr
          rcases Nat.eq_zero_or_pos n with rfl | hn
          · simpa using hε.le
          · have : (0 : ℝ) < n := by exact_mod_cast hn
            exact le_of_eq (by field_simp)
  have small : C * (R ^ (2 * i))⁻¹ * limitMoment (2 * (j + i)) < ε := by
    refine lt_of_le_of_lt ?_ hi
    have h1 : (R ^ (2 * i))⁻¹ ≤ ((9 : ℝ) ^ i)⁻¹ := by
      refine inv_anti₀ (by positivity) ?_
      rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by nlinarith) _
    calc C * (R ^ (2 * i))⁻¹ * limitMoment (2 * (j + i))
        ≤ C * ((9 : ℝ) ^ i)⁻¹ * 4 ^ (j + i) := by
          have h2 := limitMoment_le (j + i)
          have h3 : 0 ≤ limitMoment (2 * (j + i)) := by rw [limitMoment_even]; positivity
          gcongr
      _ = C * 4 ^ j * (4 / 9 : ℝ) ^ i := by rw [pow_add, div_pow]; ring
  have integrals : |(∫ y in (-2 : ℝ)..2, p.eval y * density y) -
      ∫ y in (-2 : ℝ)..2, g y * density y| ≤ ε := by
    have hpc : Continuous fun y => p.eval y * density y := p.continuous.mul density_continuous
    have hgc : Continuous fun y => g y * density y := hg.mul density_continuous
    rw [← intervalIntegral.integral_sub (hpc.intervalIntegrable _ _) (hgc.intervalIntegrable _ _)]
    calc _ ≤ ∫ y in (-2 : ℝ)..2, |p.eval y * density y - g y * density y| :=
          intervalIntegral.abs_integral_le_integral_abs (by norm_num)
      _ ≤ ∫ y in (-2 : ℝ)..2, ε * density y := by
          refine intervalIntegral.integral_mono_on (by norm_num)
            ((hpc.sub hgc).abs.intervalIntegrable _ _)
            ((continuous_const.mul density_continuous).intervalIntegrable _ _) fun y hy => ?_
          rw [← sub_mul, abs_mul, abs_of_nonneg (density_nonneg y)]
          exact mul_le_mul_of_nonneg_right
            (hp y ⟨by linarith [hy.1], by linarith [hy.2]⟩).le (density_nonneg y)
      _ = ε := by rw [intervalIntegral.integral_const_mul, density_mass, mul_one]
  have ev1 := ((H (2 * (j + i))).const_mul (C * (R ^ (2 * i))⁻¹)).eventually (gt_mem_nhds small)
  have ev2 := Metric.tendsto_nhds.mp (mean_poly x H p) ε hε
  filter_upwards [ev1, ev2] with n h1 h2
  rw [Real.dist_eq] at h2 ⊢
  have h3 := close n
  have e : δ = 5 * ε := by simp only [ε]; ring
  rw [abs_le] at h3 integrals
  rw [abs_lt] at h2 ⊢
  constructor <;> linarith [h3.1, h3.2, integrals.1, integrals.2, h2.1, h2.2]

/-! ### Step 3: intervals -/

/-- A continuous function with values in `[0, 1]`, equal to `1` on `[a, b]` and to `0` outside
`(a - η, b + η)`. -/
noncomputable def bump (a b η : ℝ) (y : ℝ) : ℝ := max 0 (min 1 (min (y - a + η) (b + η - y) / η))

theorem bump_continuous (a b η : ℝ) : Continuous (bump a b η) := by unfold bump; fun_prop

theorem bump_nonneg (a b η y : ℝ) : 0 ≤ bump a b η y := le_max_left _ _

theorem bump_le (a b η y : ℝ) : bump a b η y ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem bump_one {a b η y : ℝ} (hη : 0 < η) (h : y ∈ Set.Icc a b) : bump a b η y = 1 := by
  have : 1 ≤ min (y - a + η) (b + η - y) / η := by
    rw [one_le_div hη]; exact le_min (by linarith [h.1]) (by linarith [h.2])
  rw [bump, min_eq_left this, max_eq_right zero_le_one]

theorem bump_zero {a b η y : ℝ} (hη : 0 < η) (h : y ≤ a - η ∨ b + η ≤ y) : bump a b η y = 0 := by
  have : min (y - a + η) (b + η - y) / η ≤ 0 := by
    apply div_nonpos_of_nonpos_of_nonneg _ hη.le
    rcases h with h | h
    · exact (min_le_left _ _).trans (by linarith)
    · exact (min_le_right _ _).trans (by linarith)
  rw [bump, max_eq_left ((min_le_right _ _).trans this)]

theorem bump_bounded {a b η : ℝ} (hη : 0 < η) : ∃ R, ∀ y, R < |y| → bump a b η y = 0 := by
  refine ⟨|a - η| + |b + η|, fun y hy => bump_zero hη ?_⟩
  by_contra hcon
  push Not at hcon
  have h1 := neg_abs_le (a - η)
  have h2 := le_abs_self (b + η)
  have h3 := abs_nonneg (a - η)
  have h4 := abs_nonneg (b + η)
  have : |y| ≤ |a - η| + |b + η| := abs_le.mpr ⟨by linarith [hcon.1], by linarith [hcon.2]⟩
  linarith

/-- The two functions differ only near the ends of the interval. -/
theorem bump_gap {a b η : ℝ} (hη : 0 < η) :
    ∫ y in (-2 : ℝ)..2, (bump a b η y - bump (a + η) (b - η) η y) * density y ≤ 4 * η := by
  let F : ℝ → ℝ := fun y => (Set.Icc (a - η) (a + η)).indicator 1 y +
    (Set.Icc (b - η) (b + η)).indicator 1 y
  have i1 (c d : ℝ) : Integrable ((Set.Icc c d).indicator (1 : ℝ → ℝ)) :=
    (integrable_indicator_iff measurableSet_Icc).mpr continuous_one.integrableOn_Icc
  have hF : Integrable F := (i1 _ _).add (i1 _ _)
  have hF0 (y) : 0 ≤ F y := add_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  have hc : Continuous fun y => (bump a b η y - bump (a + η) (b - η) η y) * density y :=
    ((bump_continuous _ _ _).sub (bump_continuous _ _ _)).mul density_continuous
  have point (y) : (bump a b η y - bump (a + η) (b - η) η y) * density y ≤ F y := by
    have h1 := bump_le a b η y
    have h2 := bump_nonneg (a + η) (b - η) η y
    have hd0 := density_nonneg y
    have hd1 := density_le y
    have n1 : 0 ≤ (Set.Icc (a - η) (a + η)).indicator (1 : ℝ → ℝ) y :=
      Set.indicator_nonneg (fun _ _ => zero_le_one) _
    have n2 : 0 ≤ (Set.Icc (b - η) (b + η)).indicator (1 : ℝ → ℝ) y :=
      Set.indicator_nonneg (fun _ _ => zero_le_one) _
    by_cases hU : y ∈ Set.Icc (a - η) (a + η) ∨ y ∈ Set.Icc (b - η) (b + η)
    · have : 1 ≤ F y := by
        rcases hU with hU | hU
        · simp only [F, Set.indicator_of_mem hU, Pi.one_apply]; linarith
        · simp only [F, Set.indicator_of_mem hU, Pi.one_apply]; linarith
      refine le_trans ?_ this
      nlinarith
    · push Not at hU
      have : bump a b η y - bump (a + η) (b - η) η y = 0 := by
        simp only [Set.mem_Icc, not_and, not_le] at hU
        rcases lt_or_ge y (a - η) with h | h
        · rw [bump_zero hη (.inl h.le), bump_zero hη (.inl (by linarith)), sub_zero]
        · have h3 := hU.1 h
          rcases lt_or_ge y (b - η) with h' | h'
          · rw [bump_one hη ⟨by linarith, by linarith⟩, bump_one hη ⟨h3.le, h'.le⟩, sub_self]
          · have h4 := hU.2 h'
            rw [bump_zero hη (.inr h4.le), bump_zero hη (.inr (by linarith)), sub_zero]
      rw [this, zero_mul]; exact hF0 y
  rw [intervalIntegral.integral_of_le (by norm_num)]
  calc _ ≤ ∫ y in Set.Ioc (-2 : ℝ) 2, F y :=
        setIntegral_mono (hc.integrableOn_Ioc) hF.integrableOn point
    _ ≤ ∫ y, F y := setIntegral_le_integral hF (.of_forall hF0)
    _ = 4 * η := by
        simp only [F]
        rw [integral_add (i1 _ _) (i1 _ _), integral_indicator_one measurableSet_Icc,
          integral_indicator_one measurableSet_Icc, Real.volume_real_Icc_of_le (by linarith),
          Real.volume_real_Icc_of_le (by linarith)]
        ring

/-- Step 3, for one sequence of families whose moments converge. -/
theorem mean_interval (H : ∀ k, Tendsto (fun n => mean x n (· ^ k)) atTop (𝓝 (limitMoment k)))
    (a b : ℝ) :
    Tendsto (fun n => (#{i | x n i ∈ Set.Icc a b} : ℝ) / n) atTop
      (𝓝 (1 / (2 * π) * ∫ y in Set.Icc a b ∩ Set.Icc (-2) 2, √(4 - y ^ 2))) := by
  let q : ℝ → ℝ := (Set.Icc a b).indicator 1
  have prop (n) : (#{i | x n i ∈ Set.Icc a b} : ℝ) / n = mean x n q := by
    simp only [mean, q, Set.indicator_apply, Pi.one_apply]
    rw [sum_boole, one_div, div_eq_inv_mul]
  have target : 1 / (2 * π) * ∫ y in Set.Icc a b ∩ Set.Icc (-2) 2, √(4 - y ^ 2) =
      ∫ y in (-2 : ℝ)..2, q y * density y := by
    rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc,
      ← integral_const_mul, Set.inter_comm, ← setIntegral_indicator measurableSet_Icc]
    refine integral_congr_ae (.of_forall fun y => ?_)
    by_cases hy : y ∈ Set.Icc a b <;> simp [q, hy, density]
  simp_rw [prop]
  rw [target, Metric.tendsto_nhds]
  intro ε hε
  set η := ε / 8
  have hη : 0 < η := by positivity
  let h := bump a b η
  let g := bump (a + η) (b - η) η
  have gq (y) : g y ≤ q y := by
    by_cases hy : y ∈ Set.Icc a b
    · simpa [q, hy] using bump_le _ _ _ _
    · have : g y = 0 := by
        apply bump_zero hη
        by_contra hcon
        push Not at hcon
        exact hy ⟨by linarith [hcon.1], by linarith [hcon.2]⟩
      simp [q, hy, this]
  have qh (y) : q y ≤ h y := by
    by_cases hy : y ∈ Set.Icc a b
    · simp [q, hy, h, bump_one hη hy]
    · simpa [q, hy] using bump_nonneg _ _ _ _
  have hgc : Continuous fun y => g y * density y := (bump_continuous _ _ _).mul density_continuous
  have hhc : Continuous fun y => h y * density y := (bump_continuous _ _ _).mul density_continuous
  have hqi : IntervalIntegrable (fun y => q y * density y) volume (-2) 2 := by
    have : (fun y => q y * density y) = (Set.Icc a b).indicator density := by
      funext y; by_cases hy : y ∈ Set.Icc a b <;> simp [q, hy]
    rw [this, intervalIntegrable_iff]
    exact (density_continuous.integrableOn_uIoc).indicator measurableSet_Icc
  have I1 : ∫ y in (-2 : ℝ)..2, g y * density y ≤ ∫ y in (-2 : ℝ)..2, q y * density y :=
    intervalIntegral.integral_mono (by norm_num) (hgc.intervalIntegrable _ _) hqi
      fun y => mul_le_mul_of_nonneg_right (gq y) (density_nonneg y)
  have I2 : ∫ y in (-2 : ℝ)..2, q y * density y ≤ ∫ y in (-2 : ℝ)..2, h y * density y :=
    intervalIntegral.integral_mono (by norm_num) hqi (hhc.intervalIntegrable _ _)
      fun y => mul_le_mul_of_nonneg_right (qh y) (density_nonneg y)
  have I3 : (∫ y in (-2 : ℝ)..2, h y * density y) - ∫ y in (-2 : ℝ)..2, g y * density y ≤
      4 * η := by
    rw [← intervalIntegral.integral_sub (hhc.intervalIntegrable _ _) (hgc.intervalIntegrable _ _)]
    simpa only [sub_mul] using bump_gap (a := a) (b := b) hη
  have e1 := Metric.tendsto_nhds.mp
    (mean_continuous x H g (bump_continuous _ _ _) (bump_bounded hη)) η hη
  have e2 := Metric.tendsto_nhds.mp
    (mean_continuous x H h (bump_continuous _ _ _) (bump_bounded hη)) η hη
  filter_upwards [e1, e2] with n h1 h2
  have m1 := mean_mono x n gq
  have m2 := mean_mono x n qh
  rw [Real.dist_eq, abs_lt] at h1 h2 ⊢
  have e : ε = 8 * η := by simp only [η]; ring
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end Deterministic

/-! ### The theorem -/

open WignerMoments (IsWigner matrix)

/-- The trace of a power is the sum of the powers of the eigenvalues. -/
theorem trace_eigenvalues {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (k : ℕ) :
    (A ^ k).trace = ∑ i, hA.eigenvalues i ^ k := by
  conv_lhs => rw [hA.spectral_theorem, ← map_pow, Unitary.conjStarAlgAut_apply,
    Matrix.trace_mul_cycle, Matrix.diagonal_pow]
  simp [Matrix.trace_diagonal]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {a : ℕ → ℕ → Ω → ℝ}

omit [IsProbabilityMeasure μ] in
theorem isHermitian (ha : IsWigner a μ) (n : ℕ) (ω : Ω) : (matrix a n ω).IsHermitian := by
  ext i j
  simp [matrix, ha.symm i j]

/-- **Wigner's semicircle law.** Almost surely, for all `c < d` at once, the proportion of the
eigenvalues of `W_n` in `[c, d]`, counted with multiplicity, tends to the mass of the half circle
over `[c, d]`. prob.concentration.semicircle.proof -/
theorem semicircle (ha : IsWigner a μ) : ∀ᵐ ω ∂μ, ∀ c d : ℝ, c < d →
    Tendsto (fun n : ℕ => (#{i | (isHermitian ha n ω).eigenvalues i ∈ Set.Icc c d} : ℝ) / n) atTop
      (𝓝 (1 / (2 * π) * ∫ y in Set.Icc c d ∩ Set.Icc (-2) 2, √(4 - y ^ 2))) := by
  filter_upwards [ae_all_iff.mpr (WignerMoments.moments ha)] with ω hω c d _
  refine mean_interval (fun n => (isHermitian ha n ω).eigenvalues) (fun k => ?_) c d
  refine (hω k).congr fun n => ?_
  rw [trace_eigenvalues (isHermitian ha n ω)]
  rfl

end Arche.Lessons.Concentration.Semicircle

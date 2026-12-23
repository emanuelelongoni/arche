import Mathlib.NumberTheory.ArithmeticFunction.Liouville
import Mathlib.NumberTheory.LSeries.SumCoeff
import Arche.Lessons.AnalyticPrimes.LineOne
import TauCeti.NumberTheory.LSeries.Newman.Tauberian

namespace Arche.Lessons.SieveMethods.FalseParity
open Finset Filter Topology MeasureTheory
open ArithmeticFunction (liouville liouville_apply liouville_apply_one liouville_apply_mul)

/-- The summatory function of the Liouville function. -/
noncomputable def L (u : ℝ) : ℝ := ∑ n ∈ Icc 1 ⌊u⌋₊, (liouville n : ℝ)

lemma abs_liouville (n : ℕ) : |(liouville n : ℝ)| ≤ 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [liouville_apply hn]; push_cast; rw [abs_pow, abs_neg, abs_one, one_pow]

lemma abs_L {u : ℝ} (hu : 0 ≤ u) : |L u| ≤ u := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ 1 fun n _ => abs_liouville n).trans ?_)
  rw [nsmul_one, Nat.card_Icc, Nat.add_sub_cancel]
  exact Nat.floor_le hu

/-- The summatory function changes slowly. -/
lemma L_sub {y u : ℝ} (hy : 0 ≤ y) (hu : y ≤ u) : |L u - L y| ≤ u - y + 1 := by
  have hf := Nat.floor_mono hu
  have h : L u = L y + ∑ n ∈ Ioc ⌊y⌋₊ ⌊u⌋₊, (liouville n : ℝ) := by
    rw [L, L, ← sum_union]
    · refine sum_congr ?_ fun _ _ => rfl
      ext n; simp only [mem_union, mem_Icc, mem_Ioc]; omega
    · exact disjoint_left.mpr fun n h1 h2 => by
        have := mem_Icc.mp h1; have := mem_Ioc.mp h2; omega
  rw [h, add_sub_cancel_left]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ 1 fun n _ => abs_liouville n).trans ?_)
  rw [nsmul_one, Nat.card_Ioc, Nat.cast_sub hf]
  linarith [Nat.floor_le (hy.trans hu), Nat.lt_floor_add_one y]

section zeta
open Complex

/-- The Euler products: the Dirichlet series of `λ` is `ζ(2s) / ζ(s)`. -/
theorem series {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => (liouville n : ℂ)) s = riemannZeta (2*s) / riemannZeta s := by
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  let f : ℕ →*₀ ℂ :=
    { toFun := fun n => (liouville n : ℂ) * (n:ℂ)^(-s)
      map_zero' := by simp
      map_one' := by simp [liouville_apply_one]
      map_mul' := fun a b => by
        rw [liouville_apply_mul, Nat.cast_mul, natCast_mul_cpow]; push_cast; ring }
  have hsum : Summable fun n => ‖f n‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      (summable_riemannZetaSummand hs)
    change ‖(liouville n : ℂ) * (n:ℂ)^(-s)‖ ≤ ‖(n:ℂ)^(-s)‖
    rw [norm_mul]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    have := abs_liouville n
    rwa [← Real.norm_eq_abs, ← Complex.norm_real, ofReal_intCast] at this
  have h1 := EulerProduct.eulerProduct_completely_multiplicative_hasProd hsum
  have h2 := riemannZeta_eulerProduct_hasProd hs
  have h3 := riemannZeta_eulerProduct_hasProd (s := 2*s) (by simp; linarith)
  have hp : (fun p : Nat.Primes => (1 - (p:ℂ)^(-(2*s)))⁻¹) =
      fun p : Nat.Primes => (1 - f p)⁻¹ * (1 - (p:ℂ)^(-s))⁻¹ := by
    funext p
    have e1 : f p = -(p:ℂ)^(-s) := by
      change (liouville (p:ℕ) : ℂ) * _ = _
      rw [liouville_apply p.2.ne_zero, ArithmeticFunction.cardFactors_apply_prime p.2]; simp
    have e2 : (p:ℂ)^(-(2*s)) = (p:ℂ)^(-s) * (p:ℂ)^(-s) := by
      rw [← cpow_add _ _ (by exact_mod_cast p.2.ne_zero)]; congr 1; ring
    rw [e1, e2, ← mul_inv]; congr 1; ring
  rw [hp] at h3
  have h4 := h3.unique (h1.mul h2)
  have h5 : LSeries (fun n => (liouville n : ℂ)) s = ∑' n, f n := by
    refine tsum_congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← cpow_neg]; rfl
  rw [h5, h4, mul_div_cancel_right₀ _ (riemannZeta_ne_zero_of_one_lt_re hs)]

/-- The entire function `(s - 1) ζ(s)`, with the value 1 at `s = 1`. -/
noncomputable def E : ℂ → ℂ := Function.update (fun s => (s - 1) * riemannZeta s) 1 1

lemma E_ne {s : ℂ} (hs : s ≠ 1) : E s = (s - 1) * riemannZeta s := Function.update_of_ne hs _ _

lemma E_diff : Differentiable ℂ E := by
  have h : ∀ s : ℂ, s ≠ 1 → DifferentiableAt ℂ E s := fun s hs => by
    refine (((differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hs))).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hs] with t ht using E_ne ht
  intro s
  by_cases hs : s = 1
  · subst hs
    refine (analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_).differentiableAt
    · filter_upwards [self_mem_nhdsWithin] with t ht using h t ht
    · exact continuousAt_update_same.mpr riemannZeta_residue_one
  · exact h s hs

/-- By the theorem on the line `Re s = 1` the function has no zeros there. -/
lemma E_line {z : ℂ} (hz : z.re = 0) : E (z + 1) ≠ 0 := by
  by_cases h : z = 0
  · subst h; rw [zero_add, E, Function.update_self]; exact one_ne_zero
  · rw [E_ne (by simpa using h), add_sub_cancel_right]
    refine mul_ne_zero h ?_
    have e : z = I * z.im := by
      apply Complex.ext <;> simp [hz]
    have := AnalyticPrimes.LineOne.nonzero z.im fun h0 => h (by rw [e, h0]; simp)
    rwa [← e, add_comm] at this

/-- The holomorphic function `ζ(2s) / (s ζ(s))` in the variable `z = s - 1`. -/
noncomputable def g (z : ℂ) : ℂ := riemannZeta (2*(z+1)) * z / (E (z+1) * (z+1))

lemma g_analytic {z : ℂ} (hz : z.re = 0) : AnalyticAt ℂ g z := by
  have hz1 : z + 1 ≠ 0 := fun h => by have := congrArg re h; simp [hz] at this
  have h1 : AnalyticAt ℂ (fun z : ℂ => z + 1) z := analyticAt_id.add analyticAt_const
  have h2 : AnalyticAt ℂ (fun z : ℂ => riemannZeta (2*(z+1))) z := by
    refine AnalyticAt.comp (g := riemannZeta) (f := fun z : ℂ => 2*(z+1))
      (analyticOn_riemannZeta _ ?_) (analyticAt_const.mul h1)
    intro h
    have := congrArg re (show 2*(z+1) = 1 from h)
    simp [hz] at this
  have h3 : AnalyticAt ℂ (fun z : ℂ => E (z+1)) z :=
    AnalyticAt.comp (g := E) (f := fun z : ℂ => z+1) (E_diff.analyticAt _) h1
  exact (h2.mul analyticAt_id).div (h3.mul h1)
    (mul_ne_zero (E_line hz) hz1)

/-- The bounded function to which Newman's theorem is applied. -/
noncomputable def f (t : ℝ) : ℝ := L (Real.exp t) * Real.exp (-t)

lemma f_bound (t : ℝ) : |f t| ≤ 1 := by
  rw [f, abs_mul, abs_of_pos (Real.exp_pos _), Real.exp_neg, ← div_eq_mul_inv,
    div_le_one (Real.exp_pos _)]
  exact abs_L (Real.exp_pos _).le

lemma f_measurable : Measurable f := by
  have : Measurable L :=
    (measurable_from_nat (f := fun m => ∑ n ∈ Icc 1 m, (liouville n : ℝ))).comp Nat.measurable_floor
  exact (this.comp Real.measurable_exp).mul (Real.measurable_exp.comp measurable_neg)

/-- Partial summation and the substitution `u = e ^ t`, `s = z + 1`. -/
lemma laplace {z : ℂ} (hz : 0 < z.re) :
    g z = ∫ t in Set.Ici (0:ℝ), (f t : ℂ) * cexp (-z * t) := by
  have hs : 1 < (z+1).re := by simpa using hz
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have hz1 : z + 1 ≠ 0 := by intro h; rw [h] at hs; norm_num at hs
  have hO : (fun n : ℕ => ∑ k ∈ Icc 1 n, ‖(liouville k : ℂ)‖) =O[atTop] fun n => (n:ℝ)^(1:ℝ) := by
    refine Asymptotics.isBigO_of_le _ fun n => ?_
    rw [Real.rpow_one, Real.norm_natCast, Real.norm_of_nonneg (sum_nonneg fun _ _ => norm_nonneg _)]
    refine (sum_le_card_nsmul _ _ 1 fun k _ => ?_).trans (by simp)
    have := abs_liouville k
    rwa [← Real.norm_eq_abs, ← Complex.norm_real, ofReal_intCast] at this
  have h1 := LSeries_eq_mul_integral' (fun n => (liouville n : ℂ)) zero_le_one hs hO
  rw [series hs] at h1
  have h2 : g z = ∫ t in Set.Ioi (1:ℝ), (∑ k ∈ Icc 1 ⌊t⌋₊, (liouville k : ℂ)) * t^(-(z+1+1)) := by
    rw [g, E_ne (by simpa using hz0), add_sub_cancel_right]
    have := riemannZeta_ne_zero_of_one_lt_re hs
    rw [div_eq_iff this] at h1
    rw [h1]
    field_simp
  have himg : Real.exp '' Set.Ioi 0 = Set.Ioi 1 := by
    ext u
    constructor
    · rintro ⟨t, ht, rfl⟩; exact Real.one_lt_exp_iff.mpr ht
    · intro hu
      exact ⟨Real.log u, Real.log_pos hu, Real.exp_log (zero_lt_one.trans hu)⟩
  rw [h2, ← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun t _ => (Real.hasDerivAt_exp t).hasDerivWithinAt) Real.exp_injective.injOn,
    integral_Ici_eq_integral_Ioi]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  have e1 : ((Real.exp t : ℝ) : ℂ) ^ (-(z+1+1)) = cexp (t * (-(z+1+1))) := by
    rw [cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos t).ne'), ← ofReal_log (Real.exp_pos t).le,
      Real.log_exp]
  rw [e1, abs_of_pos (Real.exp_pos t), real_smul, f, L]
  push_cast
  rw [show (t:ℂ) * (-(z+1+1)) = -t + (-t) + (-z*t) by ring, exp_add, exp_add]
  have : cexp t * cexp (-t) = 1 := by rw [← exp_add]; simp
  linear_combination (∑ k ∈ Icc 1 ⌊Real.exp t⌋₊, (liouville k : ℂ)) * cexp (-t) * cexp (-z*t) * this

/-- By Newman's theorem the integral of `L(u) / u ^ 2` converges, in the variable `u = e ^ t`. -/
theorem converges : ∃ l : ℝ, Tendsto (fun T : ℝ => ∫ t in (0:ℝ)..T, f t) atTop (𝓝 l) := by
  have h := TauCeti.LSeries.newmanLaplace_tendsto_integral_of_analyticAt (f := fun t => (f t : ℂ)) (G := g) (M := 1)
    (continuous_ofReal.measurable.comp f_measurable).aestronglyMeasurable
    (fun t _ => by rw [norm_real]; exact f_bound t) (fun z hz => g_analytic hz)
    (fun z hz => laplace hz)
  refine ⟨(g 0).re, ?_⟩
  have h' := (continuous_re.tendsto _).comp h
  refine h'.congr fun T => ?_
  simp only [Function.comp_apply]
  rw [intervalIntegral.integral_ofReal, ofReal_re]

end zeta

lemma f_integrable (a b : ℝ) : IntervalIntegrable f volume a b := by
  refine (intervalIntegrable_const (c := (1:ℝ))).mono_fun f_measurable.aestronglyMeasurable ?_
  exact Eventually.of_forall fun t => by simpa using f_bound t

/-- A large value of `L` (or of `-L`) at `y` makes the integral over a block after `y` large. -/
lemma block {η y c : ℝ} (hη : 0 < η) (hy : 6 / η ≤ y) (hc : c = 1 ∨ c = -1)
    (h : η * y ≤ c * L y) :
    Real.log (1 + η/2) * (η / 3 / (1 + η/2)) ≤
      c * ∫ t in (Real.log y)..(Real.log y + Real.log (1 + η/2)), f t := by
  have hy0 : 0 < y := lt_of_lt_of_le (by positivity) hy
  have h6 : 6 ≤ η * y := by rw [div_le_iff₀ hη] at hy; linarith
  have hl : 0 ≤ Real.log (1 + η/2) := Real.log_nonneg (by linarith)
  have hle : Real.log y ≤ Real.log y + Real.log (1 + η/2) := by linarith
  have hconst : Real.log (1 + η/2) * (η / 3 / (1 + η/2)) =
      ∫ _t in (Real.log y)..(Real.log y + Real.log (1 + η/2)), η / 3 / (1 + η/2) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [hconst, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hle intervalIntegrable_const
    ((f_integrable _ _).const_mul c) fun t ht => ?_
  set u := Real.exp t with hu
  have hu0 : 0 < u := Real.exp_pos t
  have h1 : y ≤ u := by rw [← Real.exp_log hy0]; exact Real.exp_le_exp.mpr ht.1
  have h2 : u ≤ (1 + η/2) * y := by
    rw [mul_comm, ← Real.exp_log hy0, ← Real.exp_log (show 0 < 1 + η/2 by linarith), ← Real.exp_add]
    exact Real.exp_le_exp.mpr ht.2
  have h3 : η / 3 * y ≤ c * L u := by
    have := abs_le.mp (L_sub hy0.le h1)
    rcases hc with rfl | rfl <;> linarith [this.1, this.2]
  rw [f, Real.exp_neg, ← mul_assoc, ← div_eq_mul_inv, ← hu, div_le_div_iff₀ (by linarith) hu0]
  calc η / 3 * u ≤ η / 3 * ((1 + η/2) * y) := mul_le_mul_of_nonneg_left h2 (by linarith)
    _ = η / 3 * y * (1 + η/2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h3 (by linarith)

/-- nt.sieves.false-parity.witness, first part: the mean of the Liouville function is zero. -/
theorem mean : Tendsto (fun y : ℝ => L y / y) atTop (𝓝 0) := by
  obtain ⟨l, hlim⟩ := converges
  rw [Metric.tendsto_nhds]
  intro η hη
  have hd : 0 < Real.log (1 + η/2) := Real.log_pos (by linarith)
  have hc : 0 < Real.log (1 + η/2) * (η / 3 / (1 + η/2)) := by positivity
  have h1 : Tendsto (fun T : ℝ => ∫ t in T..(T + Real.log (1 + η/2)), f t) atTop (𝓝 0) := by
    have := (hlim.comp (tendsto_atTop_add_const_right _ (Real.log (1 + η/2)) tendsto_id)).sub hlim
    rw [sub_self] at this
    refine this.congr fun T => ?_
    exact intervalIntegral.integral_interval_sub_left (f_integrable _ _) (f_integrable _ _)
  have h2 := (Metric.tendsto_nhds.mp (h1.comp Real.tendsto_log_atTop)) _ hc
  filter_upwards [h2, eventually_ge_atTop (6/η)] with y hy h6
  have hy0 : 0 < y := lt_of_lt_of_le (by positivity) h6
  simp only [Function.comp_apply, Real.dist_eq, sub_zero] at hy ⊢
  rw [abs_div, abs_of_pos hy0, div_lt_iff₀ hy0]
  by_contra hcon
  rcases le_abs.mp (not_lt.mp hcon) with h | h
  · have := block hη h6 (Or.inl rfl) (by linarith)
    linarith [(abs_lt.mp hy).2]
  · have := block hη h6 (Or.inr rfl) (by linarith)
    linarith [(abs_lt.mp hy).1]

/-- The sums over the multiples of `d`. -/
lemma multiples (c x : ℝ) {d : ℕ} (hd : 0 < d) :
    ∑ n ∈ Icc 1 ⌊x⌋₊ with d ∣ n, (1 + c * (liouville n : ℝ)) =
      ⌊x/d⌋₊ + c * (liouville d * L (x/d)) := by
  have h : ∑ n ∈ Icc 1 ⌊x⌋₊ with d ∣ n, (1 + c * (liouville n : ℝ)) =
      ∑ m ∈ Icc 1 ⌊x/d⌋₊, (1 + c * (liouville (d*m) : ℝ)) := by
    rw [Nat.floor_div_natCast]
    refine (sum_bij' (fun m _ => d*m) (fun n _ => n/d) ?_ ?_ ?_ ?_ ?_).symm
    · intro m hm
      obtain ⟨h1, h2⟩ := mem_Icc.mp hm
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd h1,
        by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd).mp h2⟩, Nat.dvd_mul_right _ _⟩
    · intro n hn
      obtain ⟨h1, h2⟩ := mem_filter.mp hn
      obtain ⟨h3, h4⟩ := mem_Icc.mp h1
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h3 h2) hd, Nat.div_le_div_right h4⟩
    · exact fun m _ => Nat.mul_div_cancel_left m hd
    · exact fun n hn => Nat.mul_div_cancel' (mem_filter.mp hn).2
    · exact fun _ _ => rfl
  rw [h, sum_add_distrib, ← mul_sum, L, mul_sum]
  simp [liouville_apply_mul, mul_sum]

/-- nt.sieves.false-parity.witness, second part: for `c = 1`, `0` and `-1` the weight `1 + c λ`
is evenly distributed over the multiples of every `d ≤ √x`. -/
theorem distribution (c : ℝ) (hc : |c| ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ d : ℕ, 1 ≤ d → (d:ℝ) ≤ √x →
      |∑ n ∈ Icc 1 ⌊x⌋₊ with d ∣ n, (1 + c * (liouville n : ℝ)) - x/d| ≤ ε * (x/d) := by
  have h1 := Metric.tendsto_nhds.mp mean (ε/2) (by linarith)
  obtain ⟨Y, hY⟩ := eventually_atTop.mp h1
  have hs : Tendsto (fun x : ℝ => √x) atTop atTop := Real.tendsto_sqrt_atTop
  filter_upwards [hs.eventually_ge_atTop Y, hs.eventually_ge_atTop (2/ε), eventually_gt_atTop 0]
    with x h2 h3 hx d hd hdx
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd
  have h4 : √x ≤ x/d := by
    rw [le_div_iff₀ hd0]
    calc √x * d ≤ √x * √x := mul_le_mul_of_nonneg_left hdx (Real.sqrt_nonneg _)
      _ = x := Real.mul_self_sqrt hx.le
  set v := x/d with hv
  have hv0 : 0 < v := by positivity
  have h5 := hY v (h2.trans h4)
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hv0, div_lt_iff₀ hv0] at h5
  have h6 : 1 ≤ ε/2 * v := by
    have := h3.trans h4
    rw [div_le_iff₀ hε] at this; linarith
  rw [multiples c x hd, ← hv]
  have h7 : |c * (liouville d * L v)| ≤ ε/2 * v := by
    rw [abs_mul, abs_mul]
    calc |c| * (|(liouville d : ℝ)| * |L v|) ≤ 1 * (1 * |L v|) := by
          gcongr; exact abs_liouville d
      _ ≤ _ := by linarith
  have h8 : |(⌊v⌋₊:ℝ) - v| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [Nat.floor_le hv0.le, Nat.lt_floor_add_one v]
  rw [show (⌊v⌋₊:ℝ) + c * (liouville d * L v) - v = (⌊v⌋₊ - v) + c * (liouville d * L v) by ring]
  exact (abs_add_le _ _).trans (by linarith)

/-- The refuted claim nt.sieves.false-parity. -/
def Claim : Prop := ∀ w : ℝ → ℕ → ℝ, (∀ x, ∀ n ∈ Icc 1 ⌊x⌋₊, 0 ≤ w x n) →
  (∀ ε > 0, ∀ᶠ x : ℝ in atTop, ∀ d : ℕ, 1 ≤ d → (d:ℝ) ≤ √x →
    |∑ n ∈ Icc 1 ⌊x⌋₊ with d ∣ n, w x n - x/d| ≤ ε * (x/d)) →
  ∀ᶠ x : ℝ in atTop, 0 < ∑ p ∈ Icc 1 ⌊x⌋₊ with p.Prime, w x p

lemma at_prime {p : ℕ} (hp : p.Prime) : (liouville p : ℝ) = -1 := by
  rw [liouville_apply hp.ne_zero, ArithmeticFunction.cardFactors_apply_prime hp]; simp

/-- nt.sieves.false-parity.witness. The weights `1 + λ` satisfy the assumption, take the values
0 and 2 and vanish at all primes, so the claim is false. The weights `1 - λ` satisfy the same
assumption and count every prime twice. -/
theorem witness : ¬ Claim ∧
    (∀ n : ℕ, n ≠ 0 → (1 + (liouville n : ℝ) = 0 ∨ 1 + (liouville n : ℝ) = 2)) ∧
    (∀ p : ℕ, p.Prime → 1 + (liouville p : ℝ) = 0 ∧ 1 - (liouville p : ℝ) = 2) ∧
    ∀ ε > 0, ∀ᶠ x : ℝ in atTop, ∀ d : ℕ, 1 ≤ d → (d:ℝ) ≤ √x →
      |∑ n ∈ Icc 1 ⌊x⌋₊ with d ∣ n, (1 + (liouville n : ℝ)) - x/d| ≤ ε * (x/d) ∧
      |∑ n ∈ Icc 1 ⌊x⌋₊ with d ∣ n, (1 - (liouville n : ℝ)) - x/d| ≤ ε * (x/d) := by
  have hdist : ∀ ε > 0, ∀ᶠ x : ℝ in atTop, ∀ d : ℕ, 1 ≤ d → (d:ℝ) ≤ √x →
      |∑ n ∈ Icc 1 ⌊x⌋₊ with d ∣ n, (1 + (liouville n : ℝ)) - x/d| ≤ ε * (x/d) ∧
      |∑ n ∈ Icc 1 ⌊x⌋₊ with d ∣ n, (1 - (liouville n : ℝ)) - x/d| ≤ ε * (x/d) := by
    intro ε hε
    filter_upwards [distribution 1 (by simp) hε, distribution (-1) (by simp) hε] with x h1 h2 d hd hdx
    have a := h1 d hd hdx
    have b := h2 d hd hdx
    simp only [one_mul, neg_mul, ← sub_eq_add_neg] at a b
    exact ⟨a, b⟩
  refine ⟨fun hclaim => ?_, fun n hn => ?_, fun p hp => ?_, hdist⟩
  · have h := hclaim (fun _ n => 1 + (liouville n : ℝ))
      (fun _ n _ => by linarith [(abs_le.mp (abs_liouville n)).1])
      (fun ε hε => (hdist ε hε).mono fun x hx d hd hdx => (hx d hd hdx).1)
    obtain ⟨x, hx⟩ := h.exists
    rw [sum_eq_zero fun p hp => by rw [at_prime (mem_filter.mp hp).2]; norm_num] at hx
    exact lt_irrefl _ hx
  · rw [liouville_apply hn]
    rcases neg_one_pow_eq_or ℤ (ArithmeticFunction.cardFactors n) with h | h <;> rw [h] <;> norm_num
  · rw [at_prime hp]; norm_num

end Arche.Lessons.SieveMethods.FalseParity

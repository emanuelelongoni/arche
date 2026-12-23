import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Arche.Lessons.SieveMethods.Shared

namespace Arche.Lessons.SieveMethods.LargeDuality
open Finset
open Arche.Lessons.SieveMethods.Shared

/-- nt.sieves.large.proof-by-duality, step 1: the dual inequality implies the inequality. -/
theorem dual {ι : Type*} (s : Finset ι) (α : ι → ℝ) (I : Finset ℤ) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ c : ι → ℂ, ∑ n ∈ I, ‖∑ r ∈ s, c r * e (n * α r)‖ ^ 2 ≤ K * ∑ r ∈ s, ‖c r‖ ^ 2)
    (a : ℤ → ℂ) :
    ∑ r ∈ s, ‖∑ n ∈ I, a n * e (n * α r)‖ ^ 2 ≤ K * ∑ n ∈ I, ‖a n‖ ^ 2 := by
  set S : ι → ℂ := fun r => ∑ n ∈ I, a n * e (n * α r) with hS
  set X := ∑ r ∈ s, ‖S r‖ ^ 2 with hX
  let c : ι → ℂ := fun r => (starRingEnd ℂ) (S r)
  let D : ℤ → ℂ := fun n => ∑ r ∈ s, c r * e (n * α r)
  have hX0 : 0 ≤ X := sum_nonneg fun _ _ => sq_nonneg _
  have hA0 : 0 ≤ ∑ n ∈ I, ‖a n‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have h1 : (X : ℂ) = ∑ n ∈ I, a n * D n := by
    have : ∀ r ∈ s, ((‖S r‖ ^ 2 : ℝ) : ℂ) = ∑ n ∈ I, a n * (c r * e (n * α r)) := by
      intro r _
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      conv_lhs => rw [hS]
      simp only [sum_mul]
      exact sum_congr rfl fun n _ => by simp only [c, hS]; ring
    rw [hX, Complex.ofReal_sum, sum_congr rfl this, sum_comm]
    exact sum_congr rfl fun n _ => (mul_sum _ _ _).symm
  have h2 : X ≤ ∑ n ∈ I, ‖a n‖ * ‖D n‖ := by
    calc X = ‖(X : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hX0]
      _ ≤ _ := by
        rw [h1]
        exact (norm_sum_le _ _).trans (sum_le_sum fun n _ => (norm_mul _ _).le)
  have h3 : X ^ 2 ≤ (∑ n ∈ I, ‖a n‖ ^ 2) * (K * X) := by
    refine (pow_le_pow_left₀ hX0 h2 2).trans ((sum_mul_sq_le_sq_mul_sq _ _ _).trans
      (mul_le_mul_of_nonneg_left ((h c).trans (le_of_eq ?_)) hA0))
    simp only [c, RCLike.norm_conj, hX]
  rcases hX0.eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · refine le_of_mul_le_mul_right ?_ h0
    linarith

/-- The weight `φ(x) = (sin (π δ x) / (π δ x))²` with `φ(0) = 1`. -/
noncomputable def φ (δ x : ℝ) : ℝ := Real.sinc (Real.pi * δ * x) ^ 2

/-- The triangle `Λ(t) = (1/δ) max (0, 1 - |t|/δ)`. -/
noncomputable def Λ (δ t : ℝ) : ℝ := 1 / δ * max 0 (1 - |t| / δ)

@[fun_prop] lemma continuous_Λ (δ : ℝ) : Continuous (Λ δ) := by unfold Λ; fun_prop

lemma Λ_zero {δ : ℝ} (hδ : 0 < δ) {t : ℝ} (ht : δ ≤ |t|) : Λ δ t = 0 := by
  rw [Λ, max_eq_left, mul_zero]
  linarith [(one_le_div hδ).mpr ht]

lemma Λ_pos {δ : ℝ} (hδ : 0 < δ) {t : ℝ} (h0 : 0 ≤ t) (ht : t ≤ δ) : Λ δ t = 1 / δ * (1 - t / δ) := by
  rw [Λ, abs_of_nonneg h0, max_eq_right]
  linarith [(div_le_one hδ).mpr ht]

/-- An integration by parts, on the half of the triangle where `t ≥ 0`. -/
lemma halfTriangle {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    ∫ t in (0:ℝ)..δ, 2 * (1 / δ * (1 - t / δ)) * Real.cos (2 * Real.pi * x * t) = φ δ x := by
  by_cases hx : x = 0
  · subst hx
    have hd : ∀ t ∈ Set.uIcc 0 δ, HasDerivAt (fun t : ℝ => 2 / δ * (t - t^2 / (2*δ)))
        (2 * (1 / δ * (1 - t / δ)) * Real.cos (2 * Real.pi * 0 * t)) t := by
      intro t _
      refine (((hasDerivAt_id t).sub (((hasDerivAt_id t).pow 2).div_const (2*δ))).const_mul
        (2/δ)).congr_deriv ?_
      simp; field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) _ _), φ, mul_zero, Real.sinc_zero]
    field_simp; ring
  · set w := 2 * Real.pi * x with hw
    have hw0 : w ≠ 0 := by positivity
    have hd : ∀ t ∈ Set.uIcc 0 δ, HasDerivAt
        (fun t : ℝ => 2 / δ * ((1 - t / δ) * (Real.sin (w * t) / w) - Real.cos (w * t) / (δ * w^2)))
        (2 * (1 / δ * (1 - t / δ)) * Real.cos (w * t)) t := by
      intro t _
      have h1 : HasDerivAt (fun t : ℝ => w * t) w t := by
        simpa using (hasDerivAt_id t).const_mul w
      have h2 : HasDerivAt (fun t : ℝ => 1 - t / δ) (-(1/δ)) t := by
        simpa using ((hasDerivAt_id t).div_const δ).const_sub 1
      refine (((h2.mul (h1.sin.div_const w)).sub (h1.cos.div_const (δ * w^2))).const_mul
        (2/δ)).congr_deriv ?_
      field_simp; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) _ _), φ,
      Real.sinc_of_ne_zero (by positivity)]
    have hc : Real.cos (w * δ) = 1 - 2 * Real.sin (Real.pi * δ * x) ^ 2 := by
      rw [show w * δ = 2 * (Real.pi * δ * x) by rw [hw]; ring, Real.cos_two_mul, Real.cos_sq']; ring
    rw [hc, mul_zero, Real.cos_zero, Real.sin_zero, hw]
    field_simp; ring

/-- The Fourier transform of the triangle is `φ`. -/
lemma triangle {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    ∫ t in -δ..δ, (Λ δ t : ℂ) * e (-(x * t)) = φ δ x := by
  have hneg : ∫ t in -δ..0, (Λ δ t : ℂ) * e (-(x * t)) = ∫ t in 0..δ, (Λ δ t : ℂ) * e (x * t) := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := δ)
      (fun t => (Λ δ t : ℂ) * e (-(x * t)))
    rw [neg_zero] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [Λ, abs_neg, mul_neg, neg_neg]
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), hneg,
    ← intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), ← halfTriangle hδ x,
    ← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le hδ.le] at ht
  rw [Λ_pos hδ ht.1 ht.2, ← mul_add]
  have : e (x * t) + e (-(x * t)) = 2 * (Real.cos (2 * Real.pi * x * t) : ℂ) := by
    rw [e, e, Complex.ofReal_cos, Complex.two_cos]
    congr 2 <;> · push_cast; ring
  rw [this]; push_cast; ring

lemma φ_nonneg (δ x : ℝ) : 0 ≤ φ δ x := sq_nonneg _

/-- The values of the weight at a shifted sequence of integers have a finite sum. -/
lemma φ_summable {δ : ℝ} (hδ : 0 < δ) (y : ℝ) : Summable fun n : ℤ => φ δ (n - y) := by
  have h := ((Real.summable_one_div_int_add_rpow (-y) 2).mpr one_lt_two).mul_left
    ((Real.pi * δ) ^ 2)⁻¹
  refine Summable.of_norm_bounded_eventually h ?_
  have hfin : {n : ℤ | (n:ℝ) = y}.Finite :=
    Set.Subsingleton.finite fun a ha b hb => by exact_mod_cast (ha.trans hb.symm : (a:ℝ) = b)
  refine Filter.mem_of_superset hfin.compl_mem_cofinite fun n hn => ?_
  have hn' : (n:ℝ) - y ≠ 0 := sub_ne_zero.mpr hn
  have hne : Real.pi * δ * (n - y) ≠ 0 := by positivity
  change ‖φ δ (n - y)‖ ≤ _
  rw [Real.norm_of_nonneg (φ_nonneg _ _), φ, Real.sinc_of_ne_zero hne, div_pow, Real.rpow_two,
    sq_abs, ← sub_eq_add_neg, one_div, ← mul_inv, ← mul_pow, div_eq_mul_inv]
  refine mul_le_of_le_one_left (by positivity) ?_
  nlinarith [Real.sin_sq_add_cos_sq (Real.pi * δ * (n - y)), sq_nonneg (Real.cos (Real.pi * δ * (n - y)))]

/-- The right side of step 2, a function of `β` with the period 1. -/
noncomputable def G (δ x₀ β : ℝ) : ℂ := ∑' k : ℤ, (Λ δ (β + k) : ℂ) * e (x₀ * (β + k))

lemma G_int (δ x₀ β : ℝ) (j : ℤ) : G δ x₀ (β + j) = G δ x₀ β := by
  rw [G, G, ← (Equiv.addLeft j).tsum_eq fun k : ℤ => (Λ δ (β + k) : ℂ) * e (x₀ * (β + k))]
  refine tsum_congr fun k => ?_
  simp only [Equiv.coe_addLeft, Int.cast_add, add_assoc]

/-- On the period around 0 only the term for `k = 0` remains. -/
lemma G_period {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1/2) (x₀ : ℝ) {β : ℝ} (h1 : -(1/2) ≤ β)
    (h2 : β ≤ 1/2) : G δ x₀ β = (Λ δ β : ℂ) * e (x₀ * β) := by
  rw [G, tsum_eq_single 0]
  · simp
  · intro k hk
    rw [Λ_zero hδ, Complex.ofReal_zero, zero_mul]
    rcases lt_or_gt_of_ne hk with h | h
    · have : (k:ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
      rw [abs_of_nonpos (by linarith)]; linarith
    · have : (1:ℝ) ≤ k := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]; linarith

/-- nt.sieves.large.proof-by-duality, step 2. -/
theorem weight {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1/2) (x₀ β : ℝ) :
    HasSum (fun n : ℤ => (φ δ (n - x₀) : ℂ) * e (n * β))
      (∑' k : ℤ, (Λ δ (β + k) : ℂ) * e (x₀ * (β + k))) := by
  let f : ℝ → ℂ := fun t => (Λ δ t : ℂ) * e (x₀ * t)
  have hf : Continuous f := by fun_prop
  have hend : f (-(1/2)) = f (-(1/2) + 1) := by
    have a : Λ δ (-(1/2)) = 0 := Λ_zero hδ (by rw [abs_neg, abs_of_pos (by norm_num)]; exact hδ2)
    have b : Λ δ (-(1/2) + 1) = 0 := Λ_zero hδ (by rw [abs_of_pos (by norm_num)]; linarith)
    simp only [f, a, b, Complex.ofReal_zero, zero_mul]
  have : Fact ((0:ℝ) < 1) := ⟨one_pos⟩
  let F : C(AddCircle (1:ℝ), ℂ) := ⟨AddCircle.liftIco 1 (-(1/2)) f,
    AddCircle.liftIco_continuous hend hf.continuousOn⟩
  -- the Fourier coefficients of the periodic function
  have hcoef : ∀ n : ℤ, AddCircle.fourierCoeff F n = φ δ (n - x₀) := by
    intro n
    have h1 : AddCircle.fourierCoeff F n = ∫ t in (-(1/2) : ℝ)..(-(1/2) + 1), (Λ δ t : ℂ) * e (-((n - x₀) * t)) := by
      change AddCircle.fourierCoeff (AddCircle.liftIco 1 (-(1/2)) f) n = _
      rw [AddCircle.fourierCoeff_liftIco_eq, AddCircle.fourierCoeffOn_eq_integral, add_sub_cancel_left, div_one, one_smul]
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [f]
      rw [AddCircle.fourier_coe_apply, smul_eq_mul, show -((n - x₀) * t) = x₀ * t + -(n * t) by ring, e_add,
        show e (-(n * t)) = Complex.exp (2 * Real.pi * Complex.I * (-n : ℤ) * t / ((-(1/2) + 1 - -(1/2) : ℝ) : ℂ)) by
          rw [e]; congr 1; push_cast; ring]
      ring_nf
    have hz : ∀ a b : ℝ, (∀ t ∈ Set.uIcc a b, δ ≤ |t|) →
        ∫ t in a..b, (Λ δ t : ℂ) * e (-((n - x₀) * t)) = 0 := by
      intro a b hab
      rw [intervalIntegral.integral_congr (g := fun _ => 0) fun t ht => ?_,
        intervalIntegral.integral_zero]
      simp only [Λ_zero hδ (hab t ht), Complex.ofReal_zero, zero_mul]
    have hi : ∀ a b : ℝ, IntervalIntegrable (fun t : ℝ => (Λ δ t : ℂ) * e (-((n - x₀) * t)))
        MeasureTheory.volume a b := fun a b => Continuous.intervalIntegrable (by fun_prop) _ _
    rw [h1, ← intervalIntegral.integral_add_adjacent_intervals (hi (-(1/2)) (-δ)) (hi (-δ) (-(1/2)+1)),
      ← intervalIntegral.integral_add_adjacent_intervals (hi (-δ) δ) (hi δ (-(1/2)+1)), triangle hδ,
      hz _ _ fun t ht => ?_, hz _ _ fun t ht => ?_, zero_add, add_zero]
    · rw [Set.uIcc_of_le (by linarith)] at ht
      exact ht.1.trans (le_abs_self t)
    · rw [Set.uIcc_of_le (by linarith)] at ht
      exact (by linarith [ht.2] : δ ≤ -t).trans (neg_le_abs t)
  have hsum : Summable (AddCircle.fourierCoeff F) := by
    rw [show AddCircle.fourierCoeff F = fun n : ℤ => ((φ δ (n - x₀) : ℝ) : ℂ) from funext hcoef]
    exact Complex.summable_ofReal.mpr (φ_summable hδ x₀)
  -- move `β` to the period around 0
  set j := ⌊β + 1/2⌋ with hj
  have b1 : -(1/2) ≤ β - j := by linarith [Int.floor_le (β + 1/2)]
  have b2 : β - j < 1/2 := by linarith [Int.lt_floor_add_one (β + 1/2)]
  have hv := AddCircle.hasSum_fourier_series_apply_of_summable hsum ((β - j : ℝ) : AddCircle (1:ℝ))
  have hF : F ((β - j : ℝ) : AddCircle (1:ℝ)) = G δ x₀ β := by
    change AddCircle.liftIco 1 (-(1/2)) f _ = _
    rw [AddCircle.liftIco_coe_apply ⟨b1, by linarith⟩, show f (β - j) = G δ x₀ (β - j) from
      (G_period hδ hδ2 x₀ b1 b2.le).symm, ← G_int _ _ _ j, sub_add_cancel]
  rw [hF] at hv
  change HasSum _ (G δ x₀ β)
  convert hv using 2 with n
  rw [hcoef, smul_eq_mul, AddCircle.fourier_coe_apply]
  congr 1
  rw [← e_add_int _ (-(n * j)), e]
  congr 1; push_cast; ring

/-- nt.sieves.large.proof-by-duality, step 3: with the weight different points are orthogonal. -/
theorem orthogonality {ι : Type*} (s : Finset ι) (α : ι → ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1/2)
    (hs : Separated s α δ) (x₀ : ℝ) (c : ι → ℂ) :
    HasSum (fun n : ℤ => φ δ (n - x₀) * ‖∑ r ∈ s, c r * e (n * α r)‖ ^ 2)
      (1 / δ * ∑ r ∈ s, ‖c r‖ ^ 2) := by
  classical
  have h1 : ∀ r ∈ s, ∀ t ∈ s, ∑' k : ℤ, (Λ δ (α r - α t + k) : ℂ) * e (x₀ * (α r - α t + k)) =
      if r = t then ((1 / δ : ℝ) : ℂ) else 0 := by
    intro r hr t ht
    split_ifs with h
    · subst h
      have := G_period hδ hδ2 x₀ (β := α r - α r) (by norm_num) (by norm_num)
      rw [G] at this
      rw [this, sub_self, mul_zero, e_zero, mul_one, Λ_pos hδ le_rfl hδ.le, zero_div, sub_zero, mul_one]
    · refine (tsum_congr fun k => ?_).trans tsum_zero
      rw [Λ_zero hδ, Complex.ofReal_zero, zero_mul]
      refine (hs r hr t ht h).trans ((round_le _ (-k)).trans (le_of_eq ?_))
      congr 1; push_cast; ring
  have h2 : HasSum (fun n : ℤ => ∑ r ∈ s, ∑ t ∈ s, c r * (starRingEnd ℂ) (c t) *
      ((φ δ (n - x₀) : ℂ) * e (n * (α r - α t))))
      (∑ r ∈ s, ∑ t ∈ s, c r * (starRingEnd ℂ) (c t) * if r = t then ((1 / δ : ℝ) : ℂ) else 0) :=
    hasSum_sum fun r hr => hasSum_sum fun t ht => by
      rw [← h1 r hr t ht]; exact (weight hδ hδ2 x₀ _).mul_left _
  rw [← Complex.hasSum_ofReal]
  convert h2 using 1
  · funext n
    rw [Complex.ofReal_mul, norm_sq_sum, mul_sum]
    refine sum_congr rfl fun r _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [← mul_sub]; ring
  · push_cast
    rw [mul_sum]
    refine sum_congr rfl fun r hr => ?_
    simp only [mul_ite, mul_zero]
    rw [sum_ite_eq, ite_eq_left hr, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; ring

/-- The lower bound for the weight near its centre. -/
lemma φ_ge {δ : ℝ} (hδ : 0 < δ) {x : ℝ} (hx : |x| ≤ 1 / (2 * δ)) : 4 / Real.pi ^ 2 ≤ φ δ x := by
  have hπ := Real.pi_pos
  have h1 : φ δ x = φ δ |x| := by
    rcases abs_choice x with h | h <;> rw [h]
    rw [φ, φ, mul_neg, Real.sinc_neg]
  rw [h1]
  rcases (abs_nonneg x).eq_or_lt with h0 | h0
  · rw [← h0, φ, mul_zero, Real.sinc_zero, one_pow, div_le_one (by positivity)]
    nlinarith [Real.two_le_pi]
  · have hu : 0 < Real.pi * δ * |x| := by positivity
    have hu2 : Real.pi * δ * |x| ≤ Real.pi / 2 := by
      calc _ ≤ Real.pi * δ * (1 / (2 * δ)) := by gcongr
        _ = _ := by field_simp
    rw [φ, Real.sinc_of_ne_zero hu.ne', show 4 / Real.pi ^ 2 = (2 / Real.pi) ^ 2 by ring]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    rw [le_div_iff₀ hu]; exact Real.mul_le_sin hu.le hu2

/-- nt.sieves.large.proof-by-duality, step 4. The large sieve inequality with the absolute
constant `c = π² / 4`. -/
theorem large {ι : Type*} (s : Finset ι) (α : ι → ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1/2)
    (hs : Separated s α δ) (M : ℤ) {N : ℕ} (hN : 1 ≤ N) (a : ℤ → ℂ) :
    ∑ r ∈ s, ‖trig M N a (α r)‖ ^ 2 ≤
      Real.pi ^ 2 / 4 * (N + δ⁻¹) * ∑ n ∈ Ioc M (M+N), ‖a n‖ ^ 2 := by
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  refine dual s α (Ioc M (M+N)) (by positivity) (fun c => ?_) a
  set A := ∑ r ∈ s, ‖c r‖ ^ 2
  have hA : 0 ≤ A := sum_nonneg fun _ _ => sq_nonneg _
  let D : ℤ → ℝ := fun n => ‖∑ r ∈ s, c r * e (n * α r)‖ ^ 2
  have hD : ∀ n, 0 ≤ D n := fun n => sq_nonneg _
  -- the centres of the intervals of length `1/δ`
  let J := ⌊(N - 1) * δ⌋₊ + 1
  let x : ℕ → ℝ := fun j => M + 1 + (j + 1/2) / δ
  have hJ : (J:ℝ) ≤ (N - 1) * δ + 1 := by
    have := Nat.floor_le (by nlinarith : 0 ≤ ((N:ℝ) - 1) * δ)
    simp only [J]; push_cast; linarith
  have hcover : ∀ n ∈ Ioc M (M+N), 1 ≤ Real.pi ^ 2 / 4 * ∑ j ∈ range J, φ δ (n - x j) := by
    intro n hn
    obtain ⟨n1, n2⟩ := mem_Ioc.mp hn
    have n1' : (M:ℝ) + 1 ≤ n := by exact_mod_cast n1
    have n2' : (n:ℝ) ≤ M + N := by exact_mod_cast n2
    have hu : 0 ≤ ((n:ℝ) - (M + 1)) * δ := mul_nonneg (by linarith) hδ.le
    set j := ⌊((n:ℝ) - (M + 1)) * δ⌋₊ with hj
    have hjJ : j ∈ range J := by
      refine mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_le_floor ?_))
      exact mul_le_mul_of_nonneg_right (by linarith) hδ.le
    have f1 := Nat.floor_le hu
    have f2 := Nat.lt_floor_add_one (((n:ℝ) - (M + 1)) * δ)
    rw [← hj] at f1 f2
    have hφ : 4 / Real.pi ^ 2 ≤ φ δ (n - x j) := by
      refine φ_ge hδ ?_
      have : (n:ℝ) - x j = (((n:ℝ) - (M + 1)) * δ - j - 1/2) / δ := by
        simp only [x]; field_simp; ring
      rw [this, abs_div, abs_of_pos hδ, show 1 / (2 * δ) = (1/2) / δ by field_simp]
      exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) hδ.le
    have := hφ.trans (single_le_sum (f := fun j => φ δ (n - x j)) (fun _ _ => φ_nonneg _ _) hjJ)
    calc (1:ℝ) = Real.pi ^ 2 / 4 * (4 / Real.pi ^ 2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
  calc ∑ n ∈ Ioc M (M+N), D n
      ≤ ∑ n ∈ Ioc M (M+N), (Real.pi ^ 2 / 4 * ∑ j ∈ range J, φ δ (n - x j)) * D n :=
        sum_le_sum fun n hn => le_mul_of_one_le_left (hD n) (hcover n hn)
    _ = Real.pi ^ 2 / 4 * ∑ j ∈ range J, ∑ n ∈ Ioc M (M+N), φ δ (n - x j) * D n := by
        rw [sum_comm, mul_sum]
        exact sum_congr rfl fun n _ => by rw [mul_assoc, sum_mul]
    _ ≤ Real.pi ^ 2 / 4 * ∑ _j ∈ range J, 1 / δ * A := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) (by positivity)
        exact sum_le_hasSum _ (fun n _ => mul_nonneg (φ_nonneg _ _) (hD n))
          (orthogonality s α hδ hδ2 hs (x j) c)
    _ = Real.pi ^ 2 / 4 * (J / δ) * A := by
        rw [sum_const, card_range, nsmul_eq_mul]; ring
    _ ≤ Real.pi ^ 2 / 4 * (N + δ⁻¹) * A := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) hA
        rw [div_le_iff₀ hδ, add_mul, inv_mul_cancel₀ hδ.ne']
        linarith

end Arche.Lessons.SieveMethods.LargeDuality

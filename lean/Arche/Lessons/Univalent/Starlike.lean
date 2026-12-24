import Arche.Lessons.Univalent.Littlewood
import Arche.Lessons.ComplexAnalysis.OpenMapping

/-! ana.univalent.starlike: images that are star-shaped with respect to `0`. -/

open Set Metric Filter Topology Complex MeasureTheory
open scoped ComplexConjugate Real
noncomputable section
namespace Arche.Lessons.Univalent.Starlike

open Arche.Lessons.Univalent.Defs Arche.Lessons.Univalent.Operations
open Arche.Lessons.Univalent.SharedA Arche.Lessons.ComplexAnalysis

variable {f g p : ℂ → ℂ} {z : ℂ} {r : ℝ}

/-- The image contains with each point the segment to `0`. -/
def Star (f : ℂ → ℂ) : Prop := ∀ w ∈ f '' D, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (t:ℂ) * w ∈ f '' D

/-- Step 1, the shrinking. The derivative of `|f⁻¹(t f(z))|²` at `t = 1` is not negative. -/
lemma shrink (h : S f) (st : Star f) (hz : z ∈ D) :
    0 ≤ (conj z * (f z / deriv f z)).re := by
  let k := Function.invFunOn f D
  obtain ⟨-, op, dk⟩ := Conformal.Injective.injective open_D h.diff h.inj
  have mem {x : ℂ} (hx : x ∈ D) : f x ∈ f '' D := mem_image_of_mem f hx
  have left {x : ℂ} (hx : x ∈ D) : k (f x) = x := h.inj.leftInvOn_invFunOn hx
  -- Schwarz's lemma for `ω_t`
  have small (t : ℝ) (t0 : 0 < t) (t1 : t ≤ 1) : ‖k (t * f z)‖ ≤ ‖z‖ := by
    refine (Schwarz.schwarz (f := fun x => k (t * f x))
      (dk.comp (h.diff.const_mul _) fun x hx => st _ (mem hx) t t0.le t1)
      (fun x hx => Function.invFunOn_mem (st _ (mem hx) t t0.le t1)) ?_).1 z hz
    have l0 := left zero_mem
    rw [h.zero] at l0
    rw [h.zero, mul_zero, l0]
  have one : ((1:ℝ):ℂ) * f z = f z := by simp
  have G := Distortion.pull_deriv h (w := f z) (t := 1) (by rw [one]; exact mem hz)
  rw [one, show Function.invFunOn f D (f z) = z from left hz] at G
  have H := G.norm_sq
  rw [show Function.invFunOn f D (((1:ℝ):ℂ) * f z) = z by rw [one]; exact left hz] at H
  have T := (hasDerivAt_iff_tendsto_slope.mp H).mono_left
    (nhdsWithin_mono (1:ℝ) (fun x (hx : x < 1) => hx.ne) : 𝓝[<] (1:ℝ) ≤ 𝓝[≠] 1)
  have N := ge_of_tendsto T (b := 0) (by
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one (α := ℝ))] with t ht
    rw [slope_def_field]
    refine div_nonneg_of_nonpos ?_ (by linarith [ht.2])
    rw [one, show Function.invFunOn f D (f z) = z from left hz, sub_nonpos]
    exact pow_le_pow_left₀ (norm_nonneg _) (small t ht.1 ht.2.le) 2)
  rw [Complex.inner, mul_comm (f z / deriv f z)] at N
  linarith

/-- Step 1. The function `p = z f'/f` with `p(0) = 1` is holomorphic with positive real part. -/
lemma positive (h : S f) (st : Star f) : ∃ p : ℂ → ℂ, DifferentiableOn ℂ p D ∧ p 0 = 1 ∧
    (∀ z ∈ D, z * deriv f z = f z * p z) ∧ ∀ z ∈ D, 0 < (p z).re := by
  obtain ⟨q, dq, eq, q0, -⟩ := quotient h.diff
  rw [h.one] at q0
  have eq' (z) : f z = z * q z := by rw [eq z, h.zero, zero_add]
  have qn (z) (hz : z ∈ D) : q z ≠ 0 := by
    intro e
    have : z = 0 := by_contra fun nz => h.ne_zero hz nz (by rw [eq', e, mul_zero])
    rw [this, q0] at e
    exact one_ne_zero e
  let p := fun z => deriv f z / q z
  have dp : DifferentiableOn ℂ p D := (h.diff.deriv open_D).fun_div dq qn
  have p0 : p 0 = 1 := by simp [p, q0, h.one]
  have nn (z) (hz : z ∈ D) : 0 ≤ (p z).re := by
    rcases eq_or_ne z 0 with rfl | nz
    · rw [p0]; simp
    have B := shrink h st hz
    have dn := deriv_ne h hz
    have e : conj z * (f z / deriv f z) = ((normSq z : ℝ) : ℂ) * (p z)⁻¹ := by
      rw [eq' z, ← Complex.mul_conj]
      simp only [p]
      rw [inv_div]
      ring
    rw [e, re_ofReal_mul, inv_re] at B
    have P := normSq_pos.mpr nz
    have Q := normSq_pos.mpr (div_ne_zero dn (qn z hz) : p z ≠ 0)
    by_contra! neg
    have := mul_neg_of_pos_of_neg P (div_neg_of_neg_of_pos neg Q)
    linarith
  refine ⟨p, dp, p0, fun z hz => ?_, fun z hz => (nn z hz).lt_of_ne' fun e => ?_⟩
  · have := qn z hz
    simp only [p]
    rw [eq' z]
    field_simp
  · -- the open mapping theorem excludes the value `0` of the real part
    have nc : ¬ ∃ b, EqOn p (fun _ => b) D := by
      rintro ⟨b, hb⟩
      have : p z = p 0 := (hb hz).trans (hb zero_mem).symm
      rw [this, p0] at e
      simp at e
    have cn : IsConnected D := (convex_ball (0:ℂ) 1).isConnected ⟨0, zero_mem⟩
    obtain ⟨ε, hε, sub⟩ := Metric.isOpen_iff.mp (OpenMapping.openImage open_D cn dp nc).1 (p z)
      (mem_image_of_mem p hz)
    obtain ⟨x, hx, ex⟩ := sub (show p z - ((ε/2 : ℝ) : ℂ) ∈ ball (p z) ε by
      rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      linarith)
    have := nn x hx
    rw [ex, sub_re, e, ofReal_re] at this
    linarith

/-- Step 2. The coefficients of a function with positive real part. -/
lemma positive_coeff (dp : DifferentiableOn ℂ p D) (p0 : p 0 = 1)
    (pos : ∀ z ∈ D, 0 < (p z).re) {n : ℕ} (hn : 1 ≤ n) : ‖coeff p n‖ ≤ 2 := by
  have circle (r : ℝ) (rp : 0 < r) (r1 : r < 1) : ‖coeff p n‖ * r^n ≤ 2 := by
    obtain ⟨H, sm⟩ := Littlewood.circle_series dp rp.le r1
    have cF := Littlewood.circle_continuous dp rp.le r1
    let F := fun t : ℝ => p (r * exp (t * I))
    change Continuous F at cF
    have mem (t : ℝ) : (r:ℂ) * exp (t * I) ∈ D := by
      rw [mem_D, norm_mul, norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_of_nonneg rp.le]
      simpa using r1
    have E := extract (p := fun n : ℕ => (n:ℤ)) Littlewood.cast_inj sm H 0 n
    have E0 := extract (p := fun n : ℕ => (n:ℤ)) Littlewood.cast_inj sm H 0 0
    rw [zero_add] at E E0
    simp only [Defs.coeff_zero, p0, Nat.cast_zero, Int.cast_zero, zero_mul, neg_zero, exp_zero,
      mul_one, pow_zero] at E0
    -- the integral of `F eⁱⁿᵗ` is `0`
    have Z : ∫ t in (0:ℝ)..2*π, F t * exp (((n:ℤ):ℂ) * t * I) = 0 := by
      have C := (CauchyFormula.cauchyFormula (f := fun z => p z * z^n) open_D
        (dp.mul (differentiableOn_id.pow n)) rp (closedBall_subset_ball r1)).2.2
      rw [zero_pow (by omega), mul_zero] at C
      have C := (mul_eq_zero.mp C.symm).resolve_left (by simp [Real.pi_ne_zero])
      have e (t : ℝ) : p (circleMap 0 r t) * circleMap 0 r t ^ n =
          (r:ℂ)^n * (F t * exp (((n:ℤ):ℂ) * t * I)) := by
        simp only [circleMap, zero_add, F]
        rw [mul_pow, ← exp_natCast_mul]
        push_cast
        ring_nf
      simp_rw [e] at C
      rw [intervalIntegral.integral_const_mul] at C
      exact (mul_eq_zero.mp C).resolve_left (pow_ne_zero n (by exact_mod_cast rp.ne'))
    have Zc : ∫ t in (0:ℝ)..2*π, conj (F t) * exp (-(((n:ℤ):ℂ) * t * I)) = 0 := by
      have := congrArg conj Z
      rw [← intervalIntegral.intervalIntegral_conj, map_zero] at this
      rw [← this]
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [map_mul]
      rw [← exp_conj]
      simp
    have cw : Continuous fun t : ℝ => exp (-(((n:ℤ):ℂ) * t * I)) := by fun_prop
    have sum : ∫ t in (0:ℝ)..2*π, ((2 * (F t).re : ℝ):ℂ) * exp (-(((n:ℤ):ℂ) * t * I)) =
        2 * π * (coeff p n * (r:ℂ)^n) := by
      have i1 : IntervalIntegrable (fun t : ℝ => F t * exp (-(((n:ℤ):ℂ) * t * I)))
        volume 0 (2*π) := (cF.mul cw).intervalIntegrable _ _
      have i2 : IntervalIntegrable (fun t : ℝ => conj (F t) * exp (-(((n:ℤ):ℂ) * t * I)))
        volume 0 (2*π) := ((continuous_conj.comp cF).mul cw).intervalIntegrable _ _
      have A := intervalIntegral.integral_add i1 i2
      rw [Zc, add_zero] at A
      rw [← E]
      refine Eq.trans ?_ A
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [← add_mul, ← Complex.add_conj]
    have le := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
      (f := fun t : ℝ => ((2 * (F t).re : ℝ):ℂ) * exp (-(((n:ℤ):ℂ) * t * I)))
      Real.two_pi_pos.le
    rw [sum] at le
    have w (t : ℝ) : ‖((2 * (F t).re : ℝ):ℂ) * exp (-(((n:ℤ):ℂ) * t * I))‖ = 2 * (F t).re := by
      have := wave_norm (-(n:ℤ)) t
      have e : ‖exp (-(((n:ℤ):ℂ) * t * I))‖ = 1 := by
        rw [← this]; congr 2; push_cast; ring
      rw [norm_mul, e, mul_one, Complex.norm_real, Real.norm_of_nonneg]
      exact mul_nonneg zero_le_two (pos _ (mem t)).le
    simp_rw [w] at le
    have re : ∫ t in (0:ℝ)..2*π, (F t).re = 2 * π := by
      have := reCLM.intervalIntegral_comp_comm (cF.intervalIntegrable (μ := volume) 0 (2*π))
      simp only [reCLM_apply] at this
      rw [this, E0]
      simp
    rw [intervalIntegral.integral_const_mul, re] at le
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg rp.le,
      Complex.norm_ofNat, Real.norm_of_nonneg Real.pi_pos.le] at le
    refine le_of_mul_le_mul_left ?_ Real.two_pi_pos
    linarith
  have c1 : Continuous fun r : ℝ => ‖coeff p n‖ * r^n := by fun_prop
  have := le_of_tendsto (c1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds :
    Tendsto _ (𝓝[<] (1:ℝ)) _) (by
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one (α := ℝ))] with r hr using circle r hr.1 hr.2)
  simpa using this

/-- The coefficients of a product. -/
lemma coeff_mul (df : DifferentiableOn ℂ f D) (dg : DifferentiableOn ℂ g D) (n : ℕ) :
    coeff (fun z => f z * g z) n =
      ∑ j ∈ Finset.range (n+1), coeff f j * coeff g (n-j) := by
  refine coeff_unique (b := fun n => ∑ j ∈ Finset.range (n+1), coeff f j * coeff g (n-j))
    one_pos (fun z hz => ?_) n
  have A := hasSum df hz
  have B := hasSum dg hz
  have C := summable_norm_sum_mul_range_of_summable_norm A.summable.norm B.summable.norm
  have E := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm A.summable.norm B.summable.norm
  rw [A.tsum_eq, B.tsum_eq] at E
  rw [E]
  refine C.of_norm.hasSum.congr_fun fun n => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  have : j + (n - j) = n := by have := Finset.mem_range.mp hj; omega
  calc _ = coeff f j * coeff g (n-j) * z^(j + (n-j)) := by rw [this]
    _ = _ := by rw [pow_add]; ring

/-- Step 3. Compare coefficients in `z f' = p f`. -/
lemma coeff_le (h : S f) (st : Star f) (n : ℕ) : ‖coeff f n‖ ≤ n := by
  obtain ⟨p, dp, p0, eq, pos⟩ := positive h st
  have rec' (n : ℕ) : (n:ℂ) * coeff f n = ∑ j ∈ Finset.range (n+1), coeff f j * coeff p (n-j) := by
    rw [← coeff_mul h.diff dp]
    refine (coeff_unique (b := fun n : ℕ => (n:ℂ) * coeff f n) one_pos (fun z hz => ?_) n).symm
    rw [← eq z hz]
    refine ((hasSum_deriv h.diff hz).mul_left z).congr_fun fun n => ?_
    cases n with
    | zero => simp
    | succ n => simp [pow_succ]; ring
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 2 with lt | ge
    · interval_cases n
      · simp [h.coeff_zero]
      · simp [h.coeff_one]
    have R := rec' n
    rw [Finset.sum_range_succ, Nat.sub_self, Defs.coeff_zero p, p0, mul_one] at R
    have R' : ((n:ℂ) - 1) * coeff f n = ∑ j ∈ Finset.range n, coeff f j * coeff p (n-j) := by
      linear_combination R
    have n1 : (0:ℝ) < n - 1 := by
      have : (2:ℝ) ≤ n := by exact_mod_cast ge
      linarith
    have e : ‖(n:ℂ) - 1‖ = n - 1 := by
      rw [show (n:ℂ) - 1 = ((n - 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_of_nonneg n1.le]
    have B : (n - 1) * ‖coeff f n‖ ≤ ∑ j ∈ Finset.range n, (j:ℝ) * 2 := by
      rw [← e, ← norm_mul, R']
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
      have jn := Finset.mem_range.mp hj
      rw [norm_mul]
      exact mul_le_mul (ih j jn) (positive_coeff dp p0 pos (by omega)) (norm_nonneg _)
        (Nat.cast_nonneg j)
    have G : ∑ j ∈ Finset.range n, (j:ℝ) * 2 = (n - 1) * n := by
      rw [← Finset.sum_mul]
      have := Finset.sum_range_id_mul_two n
      have c := congrArg (Nat.cast (R := ℝ)) this
      push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at c
      rw [c]; ring
    rw [G] at B
    exact le_of_mul_le_mul_left B n1

/-- The image of the Koebe function is star-shaped. -/
lemma koebe_star : Star koebe := by
  intro w hw t t0 t1
  rw [koebe_image] at hw ⊢
  rintro ⟨s, hs, e⟩
  have tp : 0 < t := t0.lt_of_ne' fun h => by
    rw [h] at e
    have := congrArg Complex.re e
    simp at this
    linarith
  refine hw ⟨s / t, ?_, ?_⟩
  · rw [div_le_iff₀ tp]; nlinarith
  · push_cast
    rw [eq_div_iff (by exact_mod_cast tp.ne'), mul_comm]
    exact e

/-- ana.univalent.starlike.proof. Parts (a) and (b), and the Koebe function as an example with
`aₙ = n`. -/
theorem starlike :
    (∀ f : ℂ → ℂ, S f →
      (∀ w ∈ f '' D, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (t:ℂ) * w ∈ f '' D) →
      (∀ z ∈ D, 0 < (if z = 0 then 1 else z * deriv f z / f z).re) ∧
      ∀ n : ℕ, 2 ≤ n → ‖coeff f n‖ ≤ n) ∧
    (S koebe ∧ (∀ w ∈ koebe '' D, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (t:ℂ) * w ∈ koebe '' D) ∧
      ∀ n : ℕ, coeff koebe n = n) := by
  refine ⟨fun f h st => ⟨fun z hz => ?_, fun n _ => coeff_le h st n⟩,
    koebe_mem, koebe_star, koebe_coeff⟩
  obtain ⟨p, -, -, eq, pos⟩ := positive h st
  split_ifs with z0
  · simp
  · rw [eq z hz, mul_div_cancel_left₀ _ (h.ne_zero hz z0)]
    exact pos z hz

end Arche.Lessons.Univalent.Starlike

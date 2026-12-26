import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

set_option autoImplicit false

/-!
Certificate for `x.ana.waves.hottest-point.solution`.

A continuous function with period `1` is a function on `ℝ`. The solution of the heat equation is
the series of `ana.fourier.heat`; that this series solves the equation is that atom and is not
used here. The ring is `ℝ/ℤ`.
-/

namespace Arche.Lessons.Next.CxWaves.HottestPoint

open MeasureTheory Set Filter Topology ComplexConjugate

/-- The Fourier coefficient `∫₀¹ f(x) e^{-2πinx} dx`. -/
noncomputable def fhat (f : ℝ → ℝ) (n : ℤ) : ℂ :=
  ∫ x in (0 : ℝ)..1, (f x : ℂ) * Complex.exp (((-(2 * Real.pi * n * x) : ℝ) : ℂ) * Complex.I)

/-- The term `f̂(n) e^{-4π²n²t} e^{2πinx}` of the solution. -/
noncomputable def term (f : ℝ → ℝ) (x t : ℝ) (n : ℤ) : ℂ :=
  fhat f n * (Real.exp (-(4 * Real.pi ^ 2 * n ^ 2 * t)) : ℂ) *
    Complex.exp (((2 * Real.pi * n * x : ℝ) : ℂ) * Complex.I)

/-- The solution `u(x,t)` of `ana.fourier.heat`. The series is real; see `heat_eq`. -/
noncomputable def heat (f : ℝ → ℝ) (x t : ℝ) : ℝ :=
  if t = 0 then f x else (∑' n : ℤ, term f x t n).re

/-- A continuous periodic function is bounded. -/
theorem exists_bound {f : ℝ → ℝ} (hf : Continuous f) (hp : Function.Periodic f 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |f x| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hf.continuousOn
  have h (x : ℝ) : |f x| ≤ M := by
    obtain ⟨y, hy, e⟩ := hp.exists_mem_Ico₀ one_pos x
    rw [e]
    exact hM y (Ico_subset_Icc_self hy)
  exact ⟨M, (abs_nonneg _).trans (h 0), h⟩

/-- `|f̂(n)| ≤ max |f|`. -/
theorem fhat_le {f : ℝ → ℝ} {M : ℝ} (h : ∀ x, |f x| ≤ M) (n : ℤ) : ‖fhat f n‖ ≤ M := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := M)
    (f := fun x => (f x : ℂ) * Complex.exp (((-(2 * Real.pi * n * x) : ℝ) : ℂ) * Complex.I))
    (fun x _ => by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real]
      exact h x)
  simpa [fhat] using this

/-- As `f` is real, `f̂(-n)` is the conjugate of `f̂(n)`. -/
theorem fhat_conj (f : ℝ → ℝ) (n : ℤ) : conj (fhat f n) = fhat f (-n) := by
  rw [fhat, fhat, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I]
  congr 2
  push_cast
  ring

/-- The size of a term. -/
theorem norm_term {f : ℝ → ℝ} {M : ℝ} (h : ∀ x, |f x| ≤ M) (x t : ℝ) (n : ℤ) :
    ‖term f x t n‖ ≤ M * Real.exp (-(4 * Real.pi ^ 2 * n ^ 2 * t)) := by
  rw [term, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_right (fhat_le h n) (Real.exp_pos _).le

/-- `∑ e^{-c|n|}` converges. -/
theorem summable_exp {c : ℝ} (hc : 0 < c) : Summable fun n : ℤ => Real.exp (-(c * |(n : ℝ)|)) := by
  have h : Summable fun n : ℕ => Real.exp (-(c * n)) := by
    have := Real.summable_exp_nat_mul_iff.2 (neg_lt_zero.2 hc)
    refine this.congr fun n => ?_
    congr 1
    ring
  refine Summable.of_nat_of_neg ?_ ?_ <;> simpa using h

/-- `|n| ≤ n²` for integers. -/
theorem abs_le_sq (n : ℤ) : |(n : ℝ)| ≤ (n : ℝ) ^ 2 := by
  have h : |n| ≤ n ^ 2 := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have := Int.one_le_abs hn
      rw [← sq_abs]
      nlinarith
  exact_mod_cast h

/-- The sizes of the terms have a finite sum. -/
theorem summable_bound (M : ℝ) {t : ℝ} (ht : 0 < t) :
    Summable fun n : ℤ => M * Real.exp (-(4 * Real.pi ^ 2 * n ^ 2 * t)) := by
  refine Summable.mul_left M (Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => ?_)
    (summable_exp (c := 4 * Real.pi ^ 2 * t) (by positivity)))
  rw [Real.exp_le_exp, neg_le_neg_iff]
  have := mul_le_mul_of_nonneg_left (abs_le_sq n) (by positivity : 0 ≤ 4 * Real.pi ^ 2 * t)
  linarith

/-- The series converges for `t > 0`. -/
theorem summable_term {f : ℝ → ℝ} {M : ℝ} (h : ∀ x, |f x| ≤ M) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    Summable (term f x t) :=
  Summable.of_norm_bounded (summable_bound M ht) (norm_term h x t)

/-- The series is real: the solution is the sum of the series. -/
theorem heat_eq (f : ℝ → ℝ) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    (heat f x t : ℂ) = ∑' n : ℤ, term f x t n := by
  have e (n : ℤ) : conj (term f x t n) = term f x t (-n) := by
    have h₁ : conj (((2 * Real.pi * n * x : ℝ) : ℂ) * Complex.I) =
        ((2 * Real.pi * (-n : ℤ) * x : ℝ) : ℂ) * Complex.I := by
      rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast
      ring
    have h₂ : ((-n : ℤ) : ℝ) ^ 2 = (n : ℝ) ^ 2 := by
      push_cast
      ring
    rw [term, term, map_mul, map_mul, fhat_conj, Complex.conj_ofReal, ← Complex.exp_conj, h₁, h₂]
  have h : conj (∑' n : ℤ, term f x t n) = ∑' n : ℤ, term f x t n := by
    rw [Complex.conj_tsum]
    simp only [e]
    exact (Equiv.neg ℤ).tsum_eq (term f x t)
  rw [heat, ite_eq_right ht.ne']
  exact Complex.conj_eq_iff_re.1 h

/-- The solution is continuous in `x`. -/
theorem heat_continuous {f : ℝ → ℝ} {M : ℝ} (h : ∀ x, |f x| ≤ M) {t : ℝ} (ht : 0 < t) :
    Continuous fun x => heat f x t := by
  simp only [heat, ite_eq_right ht.ne']
  refine Complex.continuous_re.comp (continuous_tsum (fun n => ?_) (summable_bound M ht)
    fun n x => norm_term h x t n)
  unfold term
  fun_prop

/-- The solution has the period `1` in `x`. -/
theorem heat_periodic (f : ℝ → ℝ) {t : ℝ} (ht : 0 < t) :
    Function.Periodic (fun x => heat f x t) 1 := by
  intro x
  simp only [heat, ite_eq_right ht.ne']
  suffices e : term f (x + 1) t = term f x t by rw [e]
  funext n
  rw [term, term]
  congr 1
  rw [show ((2 * Real.pi * n * (x + 1) : ℝ) : ℂ) * Complex.I =
    ((2 * Real.pi * n * x : ℝ) : ℂ) * Complex.I + n * (2 * Real.pi * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- There is a hottest point at every positive time. -/
theorem exists_hottest {f : ℝ → ℝ} {M : ℝ} (h : ∀ x, |f x| ≤ M) {t : ℝ} (ht : 0 < t) :
    ∃ x, ∀ y, heat f y t ≤ heat f x t := by
  obtain ⟨x, -, hx⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMaxOn
    (nonempty_Icc.2 zero_le_one) (heat_continuous h ht).continuousOn
  refine ⟨x, fun y => ?_⟩
  obtain ⟨z, hz, e⟩ := (heat_periodic f ht).exists_mem_Ico₀ one_pos y
  have e' : heat f y t = heat f z t := e
  rw [e']
  exact hx (Ico_subset_Icc_self hz)

/-- The bound for the magnified term with the number `n`: nothing for `n = -1, 0, 1`. -/
noncomputable def rest (M t : ℝ) (n : ℤ) : ℝ :=
  if n ∈ ({-1, 0, 1} : Finset ℤ) then 0
    else M * Real.exp (-(4 * Real.pi ^ 2 * ((n : ℝ) ^ 2 - 1) * t))

/-- The other integers have `n² - 1 ≥ |n|`. -/
theorem big {n : ℤ} (hn : n ∉ ({-1, 0, 1} : Finset ℤ)) :
    |(n : ℝ)| ≤ (n : ℝ) ^ 2 - 1 ∧ 0 < (n : ℝ) ^ 2 - 1 := by
  have h2 : 2 ≤ |n| := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    rw [le_abs]
    omega
  have h : |n| + 1 ≤ n ^ 2 := by
    rw [← sq_abs]
    nlinarith
  have h' : |(n : ℝ)| + 1 ≤ (n : ℝ) ^ 2 := by exact_mod_cast h
  have h2' : (2 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast h2
  constructor <;> linarith

/-- For `t ≥ 1` the bounds are at most `M e^{-|n|}`. -/
theorem rest_le {M : ℝ} (hM : 0 ≤ M) {t : ℝ} (ht : 1 ≤ t) (n : ℤ) :
    0 ≤ rest M t n ∧ rest M t n ≤ M * Real.exp (-(1 * |(n : ℝ)|)) := by
  unfold rest
  split_ifs with hn
  · exact ⟨le_rfl, by positivity⟩
  refine ⟨by positivity, mul_le_mul_of_nonneg_left ?_ hM⟩
  rw [Real.exp_le_exp, neg_le_neg_iff]
  obtain ⟨h1, h2⟩ := big hn
  have h4 : 1 ≤ 4 * Real.pi ^ 2 * t := by nlinarith [Real.two_le_pi]
  nlinarith

/-- The sum of the bounds is finite for `t ≥ 1`. -/
theorem summable_rest {M : ℝ} (hM : 0 ≤ M) {t : ℝ} (ht : 1 ≤ t) : Summable (rest M t) :=
  Summable.of_nonneg_of_le (fun n => (rest_le hM ht n).1) (fun n => (rest_le hM ht n).2)
    ((summable_exp one_pos).mul_left M)

/-- The sum of the bounds tends to `0`. -/
theorem rest_tendsto {M : ℝ} (hM : 0 ≤ M) :
    Tendsto (fun t => ∑' n, rest M t n) atTop (𝓝 0) := by
  have h := tendsto_tsum_of_dominated_convergence (𝓕 := atTop) (f := fun t n => rest M t n)
    (g := fun _ : ℤ => (0 : ℝ)) ((summable_exp one_pos).mul_left M) (fun n => ?_) ?_
  · simpa using h
  · unfold rest
    split_ifs with hn
    · exact tendsto_const_nhds
    have hc : 0 < 4 * Real.pi ^ 2 * ((n : ℝ) ^ 2 - 1) := mul_pos (by positivity) (big hn).2
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)).const_mul M
    simpa using this
  · filter_upwards [eventually_ge_atTop 1] with t ht n
    rw [Real.norm_of_nonneg (rest_le hM ht n).1]
    exact (rest_le hM ht n).2

/-- The magnified solution `v(x,t) = e^{4π²t} (u(x,t) - f̂(0))`; the number `f̂(0)` is real. -/
noncomputable def v (f : ℝ → ℝ) (x t : ℝ) : ℝ :=
  Real.exp (4 * Real.pi ^ 2 * t) * (heat f x t - (fhat f 0).re)

/-- Step 1 with the bound: `v` differs from `2ρ cos(2πx + φ)` by at most the sum of the bounds. -/
theorem step_one {f : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M) (h : ∀ x, |f x| ≤ M) {ρ φ : ℝ}
    (h1 : fhat f 1 = ρ * Complex.exp (φ * Complex.I)) {t : ℝ} (ht : 1 ≤ t) (x : ℝ) :
    |v f x t - 2 * ρ * Real.cos (2 * Real.pi * x + φ)| ≤ ∑' n, rest M t n := by
  have ht0 : 0 < t := by linarith
  set E : ℂ := (Real.exp (4 * Real.pi ^ 2 * t) : ℂ) with hE
  set s : Finset ℤ := {-1, 0, 1} with hs
  have s₁ : HasSum (fun n => E * term f x t n) (E * heat f x t) := by
    rw [heat_eq f x ht0]
    exact (summable_term h x ht0).hasSum.mul_left E
  have s₂ : HasSum (fun n => if n ∈ s then E * term f x t n else 0)
      (∑ n ∈ s, E * term f x t n) := by
    have : HasSum (fun n => if n ∈ s then E * term f x t n else 0)
        (∑ n ∈ s, if n ∈ s then E * term f x t n else 0) :=
      hasSum_sum_of_ne_finset_zero fun n hn => ite_eq_right hn
    rwa [Finset.sum_congr rfl fun n hn => ite_eq_left hn] at this
  have hm1 : fhat f (-1) = ρ * Complex.exp (-(φ * Complex.I)) := by
    rw [← fhat_conj, h1, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    simp
  have hreal : ((fhat f 0).re : ℂ) = fhat f 0 := by
    rw [← Complex.conj_eq_iff_re, fhat_conj, neg_zero]
  -- the terms with `n = -1, 0, 1`
  have three : ∑ n ∈ s, E * term f x t n =
      E * fhat f 0 + ((2 * ρ * Real.cos (2 * Real.pi * x + φ) : ℝ) : ℂ) := by
    have hEE : E * (Real.exp (-(4 * Real.pi ^ 2 * t)) : ℂ) = 1 := by
      rw [hE, ← Complex.ofReal_mul, ← Real.exp_add]
      simp
    have t0 : term f x t 0 = fhat f 0 := by simp [term]
    have t1 : E * term f x t 1 = ρ * Complex.exp ((2 * Real.pi * x + φ) * Complex.I) := by
      have e : term f x t 1 = ρ * (Real.exp (-(4 * Real.pi ^ 2 * t)) : ℂ) *
          Complex.exp ((2 * Real.pi * x + φ) * Complex.I) := by
        rw [term, h1, add_mul, Complex.exp_add]
        simp only [Int.cast_one, one_pow, mul_one]
        push_cast
        ring
      rw [e]
      linear_combination ρ * Complex.exp ((2 * Real.pi * x + φ) * Complex.I) * hEE
    have t2 : E * term f x t (-1) = ρ * Complex.exp (-(2 * Real.pi * x + φ) * Complex.I) := by
      have e : term f x t (-1) = ρ * (Real.exp (-(4 * Real.pi ^ 2 * t)) : ℂ) *
          Complex.exp (-(2 * Real.pi * x + φ) * Complex.I) := by
        rw [term, hm1, show -(2 * Real.pi * x + φ : ℂ) * Complex.I =
          -(φ * Complex.I) + -(2 * Real.pi * x) * Complex.I by ring, Complex.exp_add]
        simp only [Int.cast_neg, Int.cast_one, neg_sq, one_pow, mul_one]
        push_cast
        ring_nf
      rw [e]
      linear_combination ρ * Complex.exp (-(2 * Real.pi * x + φ) * Complex.I) * hEE
    rw [hs, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      t0, t1, t2]
    push_cast
    rw [Complex.cos]
    ring
  have s₃ := s₁.sub s₂
  have hval : E * heat f x t - ∑ n ∈ s, E * term f x t n =
      ((v f x t - 2 * ρ * Real.cos (2 * Real.pi * x + φ) : ℝ) : ℂ) := by
    rw [three, v]
    push_cast [hreal]
    rw [hE]
    push_cast
    ring
  rw [hval] at s₃
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ← s₃.tsum_eq]
  refine tsum_of_norm_bounded (summable_rest hM ht).hasSum fun n => ?_
  unfold rest
  split_ifs with hn
  · simp
  · rw [sub_zero, norm_mul, hE, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine (mul_le_mul_of_nonneg_left (norm_term h x t n) (Real.exp_pos _).le).trans_eq ?_
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    ring

/-- `1 - cos 2πr` is at least `8d²`, where `d` is the distance from `r` to the nearest integer. -/
theorem cos_gap (r : ℝ) : 8 * |r - round r| ^ 2 ≤ 1 - Real.cos (2 * Real.pi * r) := by
  have hd : |r - round r| ≤ 1 / 2 := abs_sub_round r
  have h0 := abs_nonneg (r - round r)
  have hpi := Real.pi_pos
  have e : Real.cos (2 * Real.pi * r) = Real.cos (2 * (Real.pi * |r - round r|)) := by
    rw [show 2 * (Real.pi * |r - round r|) = |2 * Real.pi * r - round r * (2 * Real.pi)| by
      rw [← abs_of_pos (by positivity : 0 < 2 * Real.pi), ← mul_assoc,
        abs_of_pos (by positivity : 0 < 2 * Real.pi), ← abs_of_pos (by positivity : 0 < 2 * Real.pi),
        ← abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      congr 1
      ring, Real.cos_abs, Real.cos_sub_int_mul_two_pi]
  have hs := Real.mul_le_sin (x := Real.pi * |r - round r|) (by positivity) (by nlinarith)
  have hs' : 2 * |r - round r| ≤ Real.sin (Real.pi * |r - round r|) := by
    refine le_trans (le_of_eq ?_) hs
    field_simp
  rw [e, Real.cos_two_mul, Real.cos_sq']
  nlinarith

/-- `x.ana.waves.hottest-point.solution`. The solution is real, and there is a hottest point at
every time `t > 0`. If `f̂(1) = ρ e^{iφ}` with `ρ > 0`, the magnified solution tends uniformly to
`2ρ cos(2πx + φ)`, and every choice of hottest points tends to the place `-φ/(2π)` of the ring:
the distance of `x_t` from the nearest number `m - φ/(2π)` tends to `0`. -/
theorem solution (f : ℝ → ℝ) (hf : Continuous f) (hp : Function.Periodic f 1)
    (h1 : fhat f 1 ≠ 0) :
    (∀ x t, 0 < t → (heat f x t : ℂ) = ∑' n : ℤ, fhat f n *
      (Real.exp (-(4 * Real.pi ^ 2 * n ^ 2 * t)) : ℂ) *
        Complex.exp (((2 * Real.pi * n * x : ℝ) : ℂ) * Complex.I)) ∧
    (∀ t, 0 < t → ∃ x, ∀ y, heat f y t ≤ heat f x t) ∧
    (∃ ρ φ : ℝ, 0 < ρ ∧ fhat f 1 = ρ * Complex.exp (φ * Complex.I)) ∧
    ∀ ρ φ : ℝ, 0 < ρ → fhat f 1 = ρ * Complex.exp (φ * Complex.I) →
      TendstoUniformly (fun t x => Real.exp (4 * Real.pi ^ 2 * t) * (heat f x t - (fhat f 0).re))
        (fun x => 2 * ρ * Real.cos (2 * Real.pi * x + φ)) atTop ∧
      ∀ x : ℝ → ℝ, (∀ t, 0 < t → ∀ y, heat f y t ≤ heat f (x t) t) →
        Tendsto (fun t => (x t : UnitAddCircle)) atTop
          (𝓝 ((-(φ / (2 * Real.pi)) : ℝ) : UnitAddCircle)) ∧
        Tendsto (fun t => |x t - (round (x t + φ / (2 * Real.pi)) - φ / (2 * Real.pi))|)
          atTop (𝓝 0) := by
  obtain ⟨M, hM, h⟩ := exists_bound hf hp
  refine ⟨fun x t ht => heat_eq f x ht, fun t ht => exists_hottest h ht,
    ⟨‖fhat f 1‖, (fhat f 1).arg, norm_pos_iff.2 h1, (Complex.norm_mul_exp_arg_mul_I _).symm⟩, ?_⟩
  intro ρ φ hρ hφ
  have hB := rest_tendsto hM
  refine ⟨?_, fun x hx => ?_⟩
  · rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [eventually_ge_atTop 1, hB.eventually (gt_mem_nhds hε)] with t ht hlt y
    rw [dist_comm, Real.dist_eq]
    exact (step_one hM h hφ ht y).trans_lt hlt
  have hpi := Real.pi_pos
  have key : Tendsto (fun t => |x t + φ / (2 * Real.pi) - round (x t + φ / (2 * Real.pi))|)
      atTop (𝓝 0) := by
    have hsq : Tendsto (fun t => √((∑' n, rest M t n) / (8 * ρ))) atTop (𝓝 0) := by
      simpa using (hB.div_const (8 * ρ)).sqrt
    refine squeeze_zero' (Eventually.of_forall fun t => abs_nonneg _) ?_ hsq
    filter_upwards [eventually_ge_atTop 1] with t ht
    refine Real.le_sqrt_of_sq_le ?_
    rw [le_div_iff₀ (by positivity)]
    -- compare with the place where the cosine is largest
    have a₁ := (abs_le.1 (step_one hM h hφ ht (x t))).2
    have a₂ := (abs_le.1 (step_one hM h hφ ht (-(φ / (2 * Real.pi))))).1
    have a₃ : v f (-(φ / (2 * Real.pi))) t ≤ v f (x t) t :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right (hx t (by linarith) _) _) (Real.exp_pos _).le
    have e₁ : 2 * Real.pi * -(φ / (2 * Real.pi)) + φ = 0 := by
      field_simp
      ring
    have e₂ : 2 * Real.pi * (x t + φ / (2 * Real.pi)) = 2 * Real.pi * x t + φ := by field_simp
    have gap := cos_gap (x t + φ / (2 * Real.pi))
    rw [e₂] at gap
    rw [e₁, Real.cos_zero] at a₂
    nlinarith [mul_le_mul_of_nonneg_left gap hρ.le]
  refine ⟨?_, key.congr fun t => by congr 1; ring⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine key.congr fun t => ?_
  rw [← AddCircle.coe_sub, UnitAddCircle.norm_eq, sub_neg_eq_add]

end Arche.Lessons.Next.CxWaves.HottestPoint

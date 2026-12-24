import Arche.Lessons.Univalent.Distortion

/-! ana.univalent.littlewood: the mean of the absolute value and a bound for all coefficients. -/

open Set Metric Filter Topology Complex MeasureTheory
open scoped Real ENNReal
noncomputable section
namespace Arche.Lessons.Univalent.Littlewood

open Arche.Lessons.Univalent.Defs Arche.Lessons.Univalent.Operations
open Arche.Lessons.Univalent.SharedA

variable {f g : ℂ → ℂ} {r s : ℝ}

/-- The square root of `f(z²)` is at most `|z|/(1-|z|²)`. -/
lemma root_bound (h : S f) (sq : ∀ z ∈ D, g z ^ 2 = f (z^2)) {z : ℂ} (hz : z ∈ D)
    (zr : ‖z‖ ≤ r) (r1 : r < 1) : ‖g z‖ ≤ r / (1 - r^2) := by
  have r0 := (norm_nonneg z).trans zr
  have z1 := mem_D.mp hz
  have q : 0 < 1 - r^2 := by nlinarith
  have q' : 0 < 1 - ‖z‖^2 := by nlinarith [norm_nonneg z]
  apply le_of_sq_le_sq _ (by positivity)
  rw [← norm_pow, sq z hz]
  refine (Distortion.upper h (sq_mem_D hz)).trans ?_
  rw [norm_pow, div_pow]
  gcongr

/-- Step 1, for a ring. The area of the image of `s < |z| < r` is smaller than the area of a
disc that contains it. -/
lemma ring_sum (h : S f) (hg : S g) (sq : ∀ z ∈ D, g z ^ 2 = f (z^2))
    (hs : 0 < s) (hsr : s < r) (r1 : r < 1) (N : ℕ) :
    ∑ n ∈ Finset.range N, (n+1) * ‖coeff g (n+1)‖^2 * (r^(2*(n+1)) - s^(2*(n+1))) ≤
      r^2 / (1 - r^2)^2 := by
  have rp := hs.trans hsr
  have q : 0 < 1 - r^2 := by nlinarith
  have sub : ring s r ⊆ D := fun z hz => mem_D.mpr (hz.2.trans r1)
  have inside : g '' ring s r ⊆ closedBall 0 (r / (1 - r^2)) := by
    rintro _ ⟨z, hz, rfl⟩
    exact mem_closedBall_zero_iff.mpr (root_bound h sq (sub hz) hz.2.le r1)
  have le := measure_mono (μ := volume) inside
  rw [area_formula (fun z hz => hg.diff.differentiableAt (nhds_D (sub hz)))
    (ring_open s r).measurableSet (hg.inj.mono sub),
    ring_integral (A := fun n : ℕ => (n:ℂ) * coeff g n) hs hsr.le (measurable_deriv g)
      Area.ex_inj Area.ex_ne (fun z hz => (hasSum_deriv hg.diff (sub hz)).congr_fun fun n => by
        cases n with
        | zero => simp
        | succ n => simp [Area.ex]; ring), Complex.volume_closedBall,
    ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi,
    ← ENNReal.ofReal_mul (by positivity)] at le
  have fin := (sum_le_tsum (Finset.range (N+1))).trans le
  rw [Finset.sum_range_succ'] at fin
  simp_rw [Area.area_term] at fin
  have nn (n : ℕ) : 0 ≤ π * ((n+1) * ‖coeff g (n+1)‖^2 * (r^(2*(n+1)) - s^(2*(n+1)))) :=
    mul_nonneg Real.pi_pos.le (mul_nonneg (by positivity)
      (sub_nonneg.mpr (pow_le_pow_left₀ hs.le hsr.le _)))
  have fin := le_self_add.trans fin
  rw [← ENNReal.ofReal_sum_of_nonneg fun n _ => nn n,
    ENNReal.ofReal_le_ofReal_iff (by positivity), ← Finset.mul_sum, mul_comm π] at fin
  have := le_of_mul_le_mul_right fin Real.pi_pos
  rwa [div_pow] at this

/-- Step 1. `∑ n|cₙ|² r²ⁿ ≤ r²/(1-r²)²`, for the partial sums. -/
lemma disc_sum (h : S f) (hg : S g) (sq : ∀ z ∈ D, g z ^ 2 = f (z^2))
    (rp : 0 < r) (r1 : r < 1) (N : ℕ) :
    ∑ n ∈ Finset.range N, (n+1) * ‖coeff g (n+1)‖^2 * r^(2*(n+1)) ≤ r^2 / (1 - r^2)^2 := by
  have c1 : Continuous fun s : ℝ => ∑ n ∈ Finset.range N,
      (n+1) * ‖coeff g (n+1)‖^2 * (r^(2*(n+1)) - s^(2*(n+1))) := by fun_prop
  have := le_of_tendsto (c1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds :
    Tendsto _ (𝓝[>] (0:ℝ)) _) (by
      filter_upwards [Ioo_mem_nhdsGT rp] with s hs using ring_sum h hg sq hs.1 hs.2 r1 N)
  simpa using this

/-- Step 2, integration of the first step. `∑ |cₙ|² r²ⁿ ≤ r²/(1-r²)`. -/
lemma square_sum (h : S f) (hg : S g) (sq : ∀ z ∈ D, g z ^ 2 = f (z^2))
    (rp : 0 < r) (r1 : r < 1) (N : ℕ) :
    ∑ n ∈ Finset.range N, ‖coeff g (n+1)‖^2 * r^(2*(n+1)) ≤ r^2 / (1 - r^2) := by
  let v := fun r : ℝ => r^2 / (1 - r^2) - ∑ n ∈ Finset.range N, ‖coeff g (n+1)‖^2 * r^(2*(n+1))
  have dv (x : ℝ) (x0 : 0 ≤ x) (x1 : x < 1) : HasDerivAt v (2 * x / (1 - x^2)^2 -
      ∑ n ∈ Finset.range N, ‖coeff g (n+1)‖^2 * ((2*(n+1) : ℕ) * x^(2*(n+1)-1))) x := by
    have q : 1 - x^2 ≠ 0 := by nlinarith
    have H : HasDerivAt (fun x : ℝ => x^2 / (1 - x^2)) (2 * x / (1 - x^2)^2) x := by
      have := ((hasDerivAt_id' x).fun_pow 2).fun_div (((hasDerivAt_id' x).fun_pow 2).const_sub 1) q
      convert this using 1
      congr 1
      norm_num
      ring
    exact H.fun_sub (HasDerivAt.fun_sum fun n _ => (hasDerivAt_pow _ x).const_mul _)
  have M : MonotoneOn v (Icc 0 r) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 r)
      (fun x hx => (dv x hx.1 (hx.2.trans_lt r1)).continuousAt.continuousWithinAt) ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx
      exact (dv x hx.1.le (hx.2.trans r1)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(dv x hx.1.le (hx.2.trans r1)).deriv, sub_nonneg]
      have B := disc_sum h hg sq hx.1 (hx.2.trans r1) N
      have e : ∑ n ∈ Finset.range N, ‖coeff g (n+1)‖^2 * ((2*(n+1) : ℕ) * x^(2*(n+1)-1)) =
          2 / x * ∑ n ∈ Finset.range N, (n+1) * ‖coeff g (n+1)‖^2 * x^(2*(n+1)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        have := hx.1.ne'
        rw [show 2*(n+1)-1 = 2*n+1 by omega, show 2*(n+1) = 2*n+1+1 by ring, pow_succ x (2*n+1)]
        push_cast
        field_simp
        ring
      rw [e]
      calc _ ≤ 2 / x * (x^2 / (1 - x^2)^2) :=
            mul_le_mul_of_nonneg_left B (div_nonneg zero_le_two hx.1.le)
        _ = _ := by have := hx.1.ne'; field_simp
  have := M ⟨le_rfl, rp.le⟩ ⟨rp.le, le_rfl⟩ rp.le
  simp only [v] at this
  simp at this
  exact this

/-- The coefficients of `t ↦ f(r eⁱᵗ)`. -/
lemma circle_series (d : DifferentiableOn ℂ f D) (r0 : 0 ≤ r) (r1 : r < 1) :
    (∀ t : ℝ, HasSum (fun n : ℕ => (coeff f n * (r:ℂ)^n) * exp (((n:ℤ):ℂ) * t * I))
      (f (r * exp (t * I)))) ∧ Summable fun n : ℕ => ‖coeff f n * (r:ℂ)^n‖ := by
  have H (t : ℝ) : HasSum (fun n : ℕ => (coeff f n * (r:ℂ)^n) * exp (((n:ℤ):ℂ) * t * I))
      (f (r * exp (t * I))) := by
    have m : (r:ℂ) * exp (t * I) ∈ D := by
      rw [mem_D, norm_mul, norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_of_nonneg r0]
      simpa using r1
    refine (hasSum d m).congr_fun fun n => ?_
    rw [mul_pow, ← exp_natCast_mul]
    push_cast
    ring_nf
  refine ⟨H, ?_⟩
  have := (H 0).summable.norm
  simpa using this

lemma cast_inj : Function.Injective fun n : ℕ => (n:ℤ) := Nat.cast_injective

lemma circle_continuous (d : DifferentiableOn ℂ f D) (r0 : 0 ≤ r) (r1 : r < 1) :
    Continuous fun t : ℝ => f (r * exp (t * I)) :=
  series_continuous (p := fun n : ℕ => (n:ℤ)) (circle_series d r0 r1).2 (circle_series d r0 r1).1

/-- Step 2, part (a). -/
lemma mean (h : S f) (rp : 0 < r) (r1 : r < 1) :
    1 / (2*π) * ∫ t in (0:ℝ)..2*π, ‖f (r * exp (t * I))‖ ≤ r / (1 - r) := by
  obtain ⟨g, hg, sq, -, -, -⟩ := root h
  let ρ := √r
  have ρp : 0 < ρ := Real.sqrt_pos.mpr rp
  have ρr : ρ^2 = r := Real.sq_sqrt rp.le
  have ρ1 : ρ < 1 := by nlinarith
  obtain ⟨H, sm⟩ := circle_series hg.diff ρp.le ρ1
  have P := parseval (p := fun n : ℕ => (n:ℤ)) cast_inj sm H 0
  rw [zero_add] at P
  have bound : ∫ t in (0:ℝ)..2*π, ‖g (ρ * exp (t * I))‖^2 ≤ 2 * π * (r / (1 - r)) := by
    refine P.tsum_eq ▸ P.summable.tsum_le_of_sum_range_le fun N => ?_
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono N.le_succ)
      fun n _ _ => by positivity).trans ?_
    rw [Finset.sum_range_succ', ← ρr]
    have B := square_sum h hg sq ρp ρ1 N
    have e (n : ℕ) : 2 * π * ‖coeff g (n+1) * (ρ:ℂ)^(n+1)‖^2 =
        2 * π * (‖coeff g (n+1)‖^2 * ρ^(2*(n+1))) := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ρp.le]; ring
    simp_rw [e, ← Finset.mul_sum]
    simp only [hg.coeff_zero, zero_mul, norm_zero]
    norm_num
    gcongr
  -- the circle of radius `ρ` runs twice over the circle of radius `r`
  let F := fun t : ℝ => ‖f (r * exp (t * I))‖
  have cF : Continuous F := (circle_continuous h.diff rp.le r1).norm
  have per : Function.Periodic F (2*π) := fun t => by
    simp only [F]
    rw [show ((t + 2*π : ℝ):ℂ) * I = t * I + 2 * π * I by push_cast; ring, exp_add,
      exp_two_pi_mul_I, mul_one]
  have e1 : ∫ t in (0:ℝ)..2*π, ‖g (ρ * exp (t * I))‖^2 = ∫ t in (0:ℝ)..2*π, F (2*t) := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    have m : (ρ:ℂ) * exp (t * I) ∈ D := by
      rw [mem_D, norm_mul, norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_of_nonneg ρp.le]
      simpa using ρ1
    simp only [F]
    rw [← norm_pow, sq _ m, mul_pow, ← exp_natCast_mul, ← ofReal_pow, ρr]
    push_cast
    ring_nf
  have e2 : ∫ t in (0:ℝ)..2*π, F (2*t) = ∫ t in (0:ℝ)..2*π, F t := by
    rw [intervalIntegral.integral_comp_mul_left F two_ne_zero, mul_zero,
      ← intervalIntegral.integral_add_adjacent_intervals (b := 2*π)
        (cF.intervalIntegrable _ _) (cF.intervalIntegrable _ _)]
    have := per.intervalIntegral_add_eq (2*π) 0
    rw [zero_add] at this
    rw [show 2 * (2*π) = 2*π + 2*π by ring, this, smul_eq_mul]
    ring
  rw [e1, e2] at bound
  have pp := Real.two_pi_pos
  rw [one_div, inv_mul_le_iff₀ pp]
  exact bound

/-- Step 3. A coefficient is bounded by the mean on every circle. -/
lemma coeff_mean (h : S f) (rp : 0 < r) (r1 : r < 1) (n : ℕ) :
    ‖coeff f n‖ * r^n ≤ r / (1 - r) := by
  obtain ⟨H, sm⟩ := circle_series h.diff rp.le r1
  have E := extract (p := fun n : ℕ => (n:ℤ)) cast_inj sm H 0 n
  rw [zero_add] at E
  have le := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
    (f := fun t : ℝ => f (r * exp (t * I)) * exp (-(((n:ℤ):ℂ) * t * I))) Real.two_pi_pos.le
  rw [E] at le
  have w (t : ℝ) : ‖exp (-(((n:ℤ):ℂ) * t * I))‖ = 1 := by
    have := wave_norm (-(n:ℤ)) t
    push_cast at this ⊢
    rw [← this]; congr 2; ring
  simp_rw [norm_mul, w, mul_one] at le
  have m := mean h rp r1
  rw [one_div, inv_mul_le_iff₀ Real.two_pi_pos] at m
  have le := le.trans m
  simp only [norm_pow, Complex.norm_real, Real.norm_of_nonneg rp.le, Complex.norm_ofNat,
    Real.norm_of_nonneg Real.pi_pos.le] at le
  exact le_of_mul_le_mul_left le Real.two_pi_pos

/-- Step 3, part (b). The radius `1 - 1/n`. -/
lemma coeff_bound (h : S f) {n : ℕ} (hn : 2 ≤ n) : ‖coeff f n‖ < Real.exp 1 * n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  -- `n = m + 2`, so `n - 1 = m + 1`
  have p1 : (0:ℝ) < m + 1 := by positivity
  have p2 : (0:ℝ) < m + 2 := by positivity
  have er : 1 - 1 / ((m:ℝ) + 2) = (m + 1) / (m + 2) := by field_simp; ring
  have B := coeff_mean h (r := 1 - 1 / ((m:ℝ) + 2)) (by rw [er]; positivity)
    (by linarith [one_div_pos.mpr p2]) (m+2)
  rw [show 1 - (1 - 1 / ((m:ℝ) + 2)) = 1 / (m + 2) by ring, er] at B
  have q : (0:ℝ) < (m + 1) / (m + 2) := by positivity
  have B' : ‖coeff f (m+2)‖ ≤ (m + 2) * (1 + 1 / ((m:ℝ) + 1))^(m+1) := by
    have i : 1 + 1 / ((m:ℝ) + 1) = (((m:ℝ) + 1) / (m + 2))⁻¹ := by field_simp; ring
    rw [i, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    refine le_of_mul_le_mul_right ?_ q
    calc _ = ‖coeff f (m+2)‖ * ((m + 1) / (m + 2))^(m+2) := by ring
      _ ≤ _ := B
      _ = _ := by field_simp
  have E : (1 + 1 / ((m:ℝ) + 1))^(m+1) < Real.exp 1 := by
    have a := Real.add_one_lt_exp (x := 1 / ((m:ℝ) + 1)) (by positivity)
    rw [add_comm] at a
    calc _ < (Real.exp (1 / ((m:ℝ) + 1)))^(m+1) := by gcongr
      _ = Real.exp 1 := by
        rw [← Real.exp_natCast_mul]; congr 1; push_cast; field_simp
  calc _ ≤ _ := B'
    _ < (m + 2) * Real.exp 1 := by gcongr
    _ = _ := by push_cast; ring

/-- ana.univalent.littlewood.proof. The mean of `|f|` over a circle, and `|aₙ| < e n`. -/
theorem littlewood (h : S f) :
    (∀ r : ℝ, 0 < r → r < 1 →
      1 / (2*π) * ∫ t in (0:ℝ)..2*π, ‖f (r * exp (t * I))‖ ≤ r / (1 - r)) ∧
    (∀ n : ℕ, 2 ≤ n → ‖coeff f n‖ < Real.exp 1 * n) :=
  ⟨fun _ => mean h, fun _ => coeff_bound h⟩

end Arche.Lessons.Univalent.Littlewood

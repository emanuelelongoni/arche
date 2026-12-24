import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

open Complex Set Filter MeasureTheory Polynomial
open scoped Topology ComplexConjugate Real
noncomputable section
namespace Arche.Lessons.EntirePaths.RealPart

variable {h : ℂ → ℂ} {c : ℕ → ℂ} {r R M : ℝ}

/-- The point `r e^{it}`. -/
def pt (r t : ℝ) : ℂ := r * exp (t * I)

lemma norm_pt (hr : 0 ≤ r) (t : ℝ) : ‖pt r t‖ = r := by
  simp [pt, norm_exp_ofReal_mul_I, abs_of_nonneg hr]

/-- A frequency other than zero has the mean zero. -/
lemma freq (n : ℤ) : ∫ t in (0:ℝ)..2*π, exp (n * t * I) = if n = 0 then (2*π : ℂ) else 0 := by
  split_ifs with hn
  · subst hn; simp
  have hc : (n * I : ℂ) ≠ 0 := mul_ne_zero (by exact_mod_cast hn) I_ne_zero
  have := integral_exp_mul_complex (a := 0) (b := 2*π) hc
  have e : ∀ t : ℝ, exp (n * t * I) = exp (n * I * t) := fun t => by ring_nf
  simp only [e, this]
  have : exp (n * I * ((2*π : ℝ) : ℂ)) = 1 := by
    rw [← exp_int_mul_two_pi_mul_I n]; congr 1; push_cast; ring
  rw [this]; simp

/-- A series with summable coefficients is integrated over the circle term by term. -/
lemma termwise {a : ℕ → ℂ} (sa : Summable fun l => ‖a l‖) (n : ℕ → ℤ) :
    HasSum (fun l => a l * if n l = 0 then (2*π : ℂ) else 0)
      (∫ t in (0:ℝ)..2*π, ∑' l, a l * exp (n l * t * I)) := by
  have := intervalIntegral.hasSum_intervalIntegral_of_summable_norm (a := 0) (b := 2*π)
    (f := fun l => (⟨fun t : ℝ => a l * exp (n l * t * I), by fun_prop⟩ : C(ℝ, ℂ))) ?_
  · simpa [freq] using this
  refine sa.of_nonneg_of_le (fun _ => norm_nonneg _) fun l => ?_
  refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun t => ?_
  have : ‖exp (n l * (t:ℝ) * I)‖ = 1 := by
    have := norm_exp_ofReal_mul_I (n l * t); push_cast at this; exact this
  simp [this]

variable (hh : ∀ z : ℂ, ‖z‖ < R → HasSum (fun k => c k * z^k) (h z))
include hh

lemma summ (hr : 0 ≤ r) (hR : r < R) : Summable fun l => ‖c l * r^l‖ :=
  (hh r (by simpa [abs_of_nonneg hr] using hR)).summable.norm

lemma expand (hr : 0 ≤ r) (hR : r < R) (t : ℝ) :
    h (pt r t) = ∑' l, c l * r^l * exp (l * t * I) := by
  rw [← (hh _ (by rwa [norm_pt hr])).tsum_eq]
  congr 1; ext l
  rw [pt, mul_pow, ← exp_natCast_mul]; ring_nf

/-- The coefficient with the index `k ≥ 0` of `h`. -/
lemma ownFrequency (hr : 0 ≤ r) (hR : r < R) (k : ℕ) :
    ∫ t in (0:ℝ)..2*π, h (pt r t) * exp (-(k * t * I)) = 2*π * (c k * r^k) := by
  have T := termwise (summ hh hr hR) fun l => (l:ℤ) - k
  have S := hasSum_single (f := fun l => c l * (r:ℂ)^l * if (l:ℤ) - k = 0 then (2*π : ℂ) else 0) k
    (fun l hl => by rw [ite_eq_right (by omega), mul_zero])
  have := T.unique S
  simp only [sub_self, ite_true] at this
  rw [mul_comm (2*π : ℂ), ← this]
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [expand hh hr hR, ← tsum_mul_right]
  congr 1; ext l
  rw [mul_assoc, ← exp_add]; push_cast; ring_nf

/-- The conjugate has only the frequencies `-l`, so `k ≥ 1` does not occur. -/
lemma otherFrequency (hr : 0 ≤ r) (hR : r < R) {k : ℕ} (hk : 1 ≤ k) :
    ∫ t in (0:ℝ)..2*π, conj (h (pt r t)) * exp (-(k * t * I)) = 0 := by
  have T := termwise (a := fun l => conj (c l * r^l))
    (by simpa using summ hh hr hR) fun l => -(l:ℤ) - k
  have S : HasSum (fun l : ℕ => conj (c l * (r:ℂ)^l) *
      if -(l:ℤ) - k = 0 then (2*π : ℂ) else 0) 0 := by
    convert hasSum_zero with l
    rw [ite_eq_right (by omega), mul_zero]
  rw [← T.unique S]
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [expand hh hr hR, conj_tsum, ← tsum_mul_right]
  congr 1; ext l
  rw [map_mul, ← exp_conj, mul_assoc, ← exp_add]
  simp only [map_mul, map_natCast, conj_ofReal, conj_I]; push_cast; ring_nf

lemma cont (hr : 0 ≤ r) (hR : r < R) : Continuous fun t : ℝ => h (pt r t) := by
  simp only [expand hh hr hR]
  refine continuous_tsum (fun l => by fun_prop) (summ hh hr hR) fun l t => ?_
  have := norm_exp_ofReal_mul_I (l * t); push_cast at this
  simp [this]

/-- Step 1: add the two equations. -/
lemma fromRealPart (hr : 0 ≤ r) (hR : r < R) {k : ℕ} (hk : 1 ≤ k) :
    ∫ t in (0:ℝ)..2*π, ((h (pt r t)).re : ℂ) * exp (-(k * t * I)) = π * (c k * r^k) := by
  have C := cont hh hr hR
  have A := ownFrequency hh hr hR k
  have B := otherFrequency hh hr hR hk
  have i1 : IntervalIntegrable (fun t : ℝ => h (pt r t) * exp (-(k * t * I))) volume 0 (2*π) :=
    (C.mul (by fun_prop)).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun t : ℝ => conj (h (pt r t)) * exp (-(k * t * I)))
      volume 0 (2*π) := ((continuous_conj.comp C).mul (by fun_prop)).intervalIntegrable _ _
  have S := intervalIntegral.integral_add i1 i2
  rw [A, B, add_zero] at S
  have : ∀ t : ℝ, h (pt r t) * exp (-(k * t * I)) + conj (h (pt r t)) * exp (-(k * t * I)) =
      2 * (((h (pt r t)).re : ℂ) * exp (-(k * t * I))) := fun t => by
    rw [← add_mul, add_conj]; push_cast; ring
  simp only [this, intervalIntegral.integral_const_mul] at S
  linear_combination S / 2

/-- The mean of the real part is the real part of `c₀`. -/
lemma mean (hr : 0 ≤ r) (hR : r < R) :
    ∫ t in (0:ℝ)..2*π, (h (pt r t)).re = 2*π * (c 0).re := by
  have A := ownFrequency hh hr hR 0
  simp only [Nat.cast_zero, zero_mul, neg_zero, exp_zero, mul_one, pow_zero] at A
  have := reCLM.intervalIntegral_comp_comm ((cont hh hr hR).intervalIntegrable (μ := volume) 0 (2*π))
  simp only [reCLM_apply] at this
  rw [this, A]
  simp

/-- Step 2 on a circle of radius `r < R`. -/
lemma onCircle (hr : 0 ≤ r) (hR : r < R) (re : ∀ z : ℂ, ‖z‖ < R → (h z).re ≤ M)
    {k : ℕ} (hk : 1 ≤ k) : ‖c k‖ * r^k ≤ 2 * (M - (c 0).re) := by
  have C := cont hh hr hR
  have Cr : Continuous fun t : ℝ => (h (pt r t)).re := continuous_re.comp C
  -- the function `u = M - Re h` and its coefficient
  have U : ∫ t in (0:ℝ)..2*π, ((M - (h (pt r t)).re : ℝ) : ℂ) * exp (-(k * t * I)) =
      -(π * (c k * r^k)) := by
    have z : ∫ t in (0:ℝ)..2*π, (M:ℂ) * exp (-(k * t * I)) = 0 := by
      have := freq (-(k:ℤ))
      rw [ite_eq_right (by omega)] at this
      rw [intervalIntegral.integral_const_mul]
      convert mul_zero _
      rw [← this]; congr 1; ext t; push_cast; ring_nf
    have := intervalIntegral.integral_sub (μ := volume) (a := 0) (b := 2*π)
      (f := fun t : ℝ => (M:ℂ) * exp (-(k * t * I)))
      (g := fun t : ℝ => ((h (pt r t)).re : ℂ) * exp (-(k * t * I)))
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (((continuous_ofReal.comp Cr).mul (by fun_prop)).intervalIntegrable _ _)
    rw [z, fromRealPart hh hr hR hk, zero_sub] at this
    rw [← this]; congr 1; ext t; push_cast; ring
  have V : ∫ t in (0:ℝ)..2*π, (M - (h (pt r t)).re) = 2*π * (M - (c 0).re) := by
    rw [intervalIntegral.integral_sub (by simp) (Cr.intervalIntegrable _ _), mean hh hr hR]
    simp; ring
  have N := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (a := 0) (b := 2*π) Real.two_pi_pos.le
    (f := fun t : ℝ => ((M - (h (pt r t)).re : ℝ) : ℂ) * exp (-(k * t * I)))
    (g := fun t => M - (h (pt r t)).re) (.of_forall fun t _ => by
      have e : ‖exp (-(k * (t:ℝ) * I))‖ = 1 := by
        have := norm_exp_ofReal_mul_I (-(k * t)); push_cast at this
        rwa [neg_mul] at this
      rw [norm_mul, e, mul_one, norm_real, Real.norm_of_nonneg]
      exact sub_nonneg.2 (re _ (by rwa [norm_pt hr])))
    ((continuous_const.sub Cr).intervalIntegrable _ _)
  rw [U, V] at N
  simp only [norm_neg, norm_mul, norm_real, norm_pow, Real.norm_of_nonneg Real.pi_pos.le,
    Real.norm_of_nonneg hr] at N
  nlinarith [Real.pi_pos]

/-- `ana.conformal.real-part.proof`, the bound: let `r → R`. -/
theorem coefficientBound (hR : 0 < R) (re : ∀ z : ℂ, ‖z‖ < R → (h z).re ≤ M)
    {k : ℕ} (hk : 1 ≤ k) : ‖c k‖ ≤ 2 * (M - (c 0).re) / R^k := by
  rw [le_div_iff₀ (by positivity)]
  have t : Tendsto (fun r : ℝ => ‖c k‖ * r^k) (𝓝[<] R) (𝓝 (‖c k‖ * R^k)) :=
    ((by fun_prop : Continuous fun r : ℝ => ‖c k‖ * r^k).tendsto R).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto t ?_
  filter_upwards [Ioo_mem_nhdsLT hR] with r hr
  exact onCircle hh hr.1.le hr.2 re hk

omit hh

/-- The bound of step 2 tends to zero for an index above the growth. -/
lemma vanish {A B C ρ : ℝ} (hρ : 0 ≤ ρ) {k : ℕ} (hk : ρ < k) :
    Tendsto (fun R : ℝ => 2 * (A + C * R^ρ - B) / R^k) atTop (𝓝 0) := by
  have p : (0:ℝ) < k := hρ.trans_lt hk
  have a : Tendsto (fun R : ℝ => 2 * (A - B) * R^(-(k:ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop p).const_mul (2 * (A-B))
  have b : Tendsto (fun R : ℝ => 2 * C * R^(-((k:ℝ)-ρ))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (sub_pos.2 hk)).const_mul (2 * C)
  have := a.add b
  rw [add_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with R hR
  rw [neg_sub, Real.rpow_sub hR, Real.rpow_neg hR.le, Real.rpow_natCast]
  field_simp; ring

/-- The Taylor series of an entire function. -/
lemma taylor (d : Differentiable ℂ h) :
    ∀ z : ℂ, HasSum (fun k => ((k.factorial:ℂ)⁻¹ * iteratedDeriv k h 0) * z^k) (h z) := fun z => by
  have := hasSum_taylorSeries_of_entire d 0 z
  simp only [sub_zero, smul_eq_mul] at this
  convert this using 2; ring

/-- `ana.conformal.real-part.proof`: both parts of the atom. -/
theorem realPart :
    (∀ (h : ℂ → ℂ) (c : ℕ → ℂ) (R M : ℝ), 0 < R →
      (∀ z : ℂ, ‖z‖ < R → HasSum (fun k => c k * z^k) (h z)) →
      (∀ z : ℂ, ‖z‖ < R → (h z).re ≤ M) →
      ∀ k, 1 ≤ k → ‖c k‖ ≤ 2 * (M - (c 0).re) / R^k) ∧
    (∀ (h : ℂ → ℂ) (C ρ : ℝ), 0 ≤ C → 0 ≤ ρ → Differentiable ℂ h →
      (∀ z, (h z).re ≤ C * (1 + ‖z‖^ρ)) →
      ∃ p : ℂ[X], (p.natDegree : ℝ) ≤ ρ ∧ ∀ z, h z = p.eval z) := by
  refine ⟨fun h c R M hR hh re k hk => coefficientBound hh hR re hk, ?_⟩
  intro h C ρ hC hρ d gr
  let c : ℕ → ℂ := fun k => (k.factorial:ℂ)⁻¹ * iteratedDeriv k h 0
  have hc := taylor d
  have zero : ∀ k : ℕ, ρ < k → c k = 0 := by
    intro k hk
    have hk1 : 1 ≤ k := by
      have : (0:ℝ) < k := hρ.trans_lt hk
      exact_mod_cast this
    refine norm_le_zero_iff.1 (ge_of_tendsto (vanish (A := C) (B := (c 0).re) (C := C) hρ hk) ?_)
    filter_upwards [eventually_gt_atTop 0] with R hR
    have := coefficientBound (h := h) (c := c) (M := C * (1 + R^ρ)) (fun z _ => hc z) hR (fun z hz => (gr z).trans (by
      gcongr)) hk1
    convert this using 3; ring
  refine ⟨∑ k ∈ Finset.range (⌊ρ⌋₊+1), Polynomial.C (c k) * X^k, ?_, fun z => ?_⟩
  · refine le_trans ?_ (Nat.floor_le hρ)
    exact_mod_cast natDegree_sum_le_of_forall_le _ _ fun k hk =>
      (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
  · rw [eval_finsetSum]
    simp only [eval_mul, eval_C, eval_pow, eval_X]
    refine (hc z).unique (hasSum_sum_of_ne_finset_zero fun k hk => ?_)
    have : c k = 0 := zero k (Nat.lt_of_floor_lt (by simpa using hk))
    change c k * z^k = 0
    rw [this, zero_mul]

end Arche.Lessons.EntirePaths.RealPart

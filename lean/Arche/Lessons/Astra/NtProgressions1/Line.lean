import Arche.Lessons.AnalyticPrimes.LOneAll

/-! No zeros on the line for Dirichlet characters. -/

namespace Arche.Lessons.Astra.NtProgressions1.Line

open Complex Filter DirichletCharacter
open Arche.Lessons.AnalyticPrimes
open scoped Topology

noncomputable section

/-- For a unit phase w the real parts are the cosines at an angle and at
twice that angle. -/
private lemma angles (w : ℂ) (hw : ‖w‖ = 1) :
    0 ≤ 3 + 4 * w.re + (w ^ 2).re := by
  have sq := sq_norm_sub_sq_re w
  rw [hw] at sq
  rw [pow_two, mul_re]
  nlinarith [sq_nonneg (1 + w.re)]

private def term (x : ℂ) : ℝ := (-log (1 - x)).re

private lemma series (a : ℝ) (ha : 0 ≤ a) (hlt : a < 1)
    (z : ℂ) (hz : ‖z‖ = 1) :
    0 ≤ 3 * term a + 4 * term (a * z) + term (a * z^2) := by
  have expansion (w : ℂ) (hw : ‖w‖ = 1) :
      HasSum (fun k : ℕ => a^k / k * (w^k).re) (term (a * w)) := by
    have small : ‖a * w‖ < 1 := by rw [norm_mul, hw, mul_one, Complex.norm_of_nonneg ha]; exact hlt
    unfold term
    convert hasSum_re (hasSum_taylorSeries_neg_log small) using 1
    funext k
    rw [div_natCast_re, mul_pow, ← ofReal_pow, mul_re, ofReal_im, ofReal_re, zero_mul, sub_zero, div_mul_eq_mul_div]
  have first := expansion 1 norm_one
  simp only [one_pow, one_re, mul_one] at first
  have sum := ((first.mul_left 3).add ((expansion z hz).mul_left 4)).add
    (expansion (z^2) (by simp [hz]))
  rw [← sum.tsum_eq]
  refine tsum_nonneg fun k => ?_
  have nonneg := mul_nonneg (show 0 ≤ a^k / (k : ℝ) by positivity)
    (angles (z^k) (by simp [hz]))
  rw [← pow_mul, Nat.mul_comm, pow_mul] at nonneg
  exact nonneg.trans_eq (by ring)

variable {q : ℕ} [NeZero q]

private def localLog (χ : DirichletCharacter ℂ q) (s : ℂ) (p : Nat.Primes) : ℝ :=
  term (χ p * (p : ℂ) ^ (-s))

/-- Contributions at one prime. Non-units contribute zero. -/
private lemma at_prime (χ : DirichletCharacter ℂ q) {σ : ℝ} (hσ : 1 < σ)
    (y : ℂ) (hy : y.re = 0) (p : Nat.Primes) :
    0 ≤ 3 * localLog (1 : DirichletCharacter ℂ q) σ p +
      4 * localLog χ (σ + y) p + localLog (χ^2) (σ + 2*y) p := by
  unfold localLog
  rw [χ.pow_apply' two_ne_zero]
  by_cases hu : IsUnit (p : ZMod q)
  · let a := (p : ℝ) ^ (-σ)
    let z := χ p * (p : ℂ) ^ (-y)
    have h₁ : (1 : ℝ) < p := by exact_mod_cast p.prop.one_lt
    have h₀ : (0 : ℝ) < p := zero_lt_one.trans h₁
    have nz : (p : ℂ) ≠ 0 := by exact_mod_cast p.prop.ne_zero
    have la : a < 1 := Real.rpow_lt_one_of_one_lt_of_neg h₁ (by linarith)
    have unit : ‖z‖ = 1 := by
      have u : ‖χ p‖ = 1 := by
        rw [← hu.unit_spec, DirichletCharacter.unit_norm_eq_one χ hu.unit]
      unfold z
      rw [norm_mul, u, ← ofReal_natCast, norm_cpow_eq_rpow_re_of_pos h₀, neg_re, hy]
      simp
    have ae : (p : ℂ) ^ (-(σ : ℂ)) = (a : ℂ) := by
      unfold a
      rw [ofReal_cpow h₀.le, ofReal_neg, ofReal_natCast]
    have first : χ p * (p : ℂ) ^ (-((σ : ℂ)+y)) = a * z := by
      rw [neg_add, cpow_add _ _ nz, ae]
      unfold z
      ring
    have second : χ p ^ 2 * (p : ℂ) ^ (-((σ : ℂ)+2*y)) = a * z^2 := by
      rw [neg_add, cpow_add _ _ nz, ae, show -(2*y) = (2 : ℕ) * (-y) by ring, cpow_nat_mul]
      unfold z
      ring
    rw [MulChar.one_apply hu, one_mul, ae, first, second]
    exact series a (by unfold a; positivity) la z unit
  · simp [MulChar.map_nonunit _ hu, term]

private lemma factors (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    ∃ r : ℝ, HasSum (localLog χ s) r ∧ ‖LFunction χ s‖ = Real.exp r := by
  have h := χ.summable_neg_log_one_sub_mul_prime_cpow hs
  refine ⟨_, hasSum_re h.hasSum, ?_⟩
  rw [χ.LFunction_eq_LSeries hs, ← χ.LSeries_eulerProduct_exp_log hs, norm_exp]

/-- Step 1. Sum the local inequalities and exponentiate. -/
theorem product (χ : DirichletCharacter ℂ q) {σ : ℝ} (hσ : 1 < σ)
    (y : ℂ) (hy : y.re = 0) :
    1 ≤ ‖LFunction (1 : DirichletCharacter ℂ q) σ ^ 3 *
      LFunction χ (σ + y) ^ 4 * LFunction (χ^2) (σ + 2*y)‖ := by
  obtain ⟨a, ha, ea⟩ := factors (1 : DirichletCharacter ℂ q) (s := σ) (by simpa)
  obtain ⟨b, hb, eb⟩ := factors χ (s := σ + y) (by simpa [hy])
  obtain ⟨c, hc, ec⟩ := factors (χ^2) (s := σ + 2*y) (by simpa [hy])
  have sum := ((ha.mul_left 3).add (hb.mul_left 4)).add hc
  have pos : 0 ≤ 3*a + 4*b + c := by
    rw [← sum.tsum_eq]
    exact tsum_nonneg (at_prime χ hσ y hy)
  rw [norm_mul, norm_mul, norm_pow, norm_pow, ea, eb, ec,
    ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
  exact Real.one_le_exp_iff.mpr (by norm_num; exact pos)

private lemma approach (y : ℂ) :
    Tendsto (fun σ : ℝ => (σ : ℂ) + y) (𝓝[>] 1) (𝓝[≠] (1 + y)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have h : Tendsto (fun σ : ℝ => (σ : ℂ)) (𝓝[>] 1) (𝓝 1) := by
      simpa using (continuous_ofReal.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1))
    exact h.add_const _
  · filter_upwards [self_mem_nhdsWithin] with x hx
    simpa using (show x ≠ 1 from (Set.mem_Ioi.mp hx).ne')

private lemma horizontal :
    Tendsto (fun σ : ℝ => (σ : ℂ)) (𝓝[>] 1) (𝓝 1) := by
  simpa using (approach 0).mono_right nhdsWithin_le_nhds

/-- Step 2. At height zero use the nonzero value of the ordered series.
The limits from the right identify the two continuations at one. -/
private lemma at_one (χ : DirichletCharacter ℂ q) (h : χ ≠ 1) :
    LFunction χ 1 ≠ 0 := by
  have hm := (χ.differentiableAt_LFunction 1 (.inr h)).continuousAt.tendsto.comp horizontal
  have hc := (Shared.value_differentiableOn χ h).differentiableAt
    (Shared.openH.mem_nhds (show (1 : ℂ) ∈ Shared.H by simp [Shared.H]))
  have hv := hc.continuousAt.tendsto.comp horizontal
  have eq : LFunction χ 1 = Shared.value χ 1 := by
    refine tendsto_nhds_unique hm (hv.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    have lt : 1 < (σ : ℂ).re := hσ
    exact (Shared.value_eq χ h lt).symm.trans (χ.LFunction_eq_LSeries lt).symm
  rw [eq]
  exact LOneAll.nonzero h

/-- Step 3. Cancel the simple pole with three of the four factors
vanishing at the assumed zero. The remaining factor forces limit zero. -/
private lemma away (χ : DirichletCharacter ℂ q) (y : ℂ) (hy : y.re = 0) (hn : y ≠ 0) :
    LFunction χ (1 + y) ≠ 0 := by
  intro zero
  have shifted := χ.differentiableAt_LFunction (1 + y) (.inl (by simp [hn]))
  have slopeLim := shifted.hasDerivAt.tendsto_slope.comp (approach y)
  have quotient :
      Tendsto (fun σ : ℝ => LFunction χ (σ + y) / (σ - 1 : ℂ)) (𝓝[>] 1)
        (𝓝 (deriv (LFunction χ) (1 + y))) := by
    simpa only [Function.comp_def, slope_def_field, zero, sub_zero, add_sub_add_right_eq_sub]
      using slopeLim
  have reg := (Shared.G_differentiableOn (q := q)).differentiableAt
    (Shared.openH.mem_nhds (show (1 : ℂ) ∈ Shared.H by simp [Shared.H]))
  have pole := reg.continuousAt.tendsto.comp horizontal
  have twice := ((χ^2).differentiableAt_LFunction (1 + 2*y) (.inl (by simp [hn])))
    |>.continuousAt.tendsto.comp ((approach (2*y)).mono_right nhdsWithin_le_nhds)
  have lim : Tendsto (fun σ : ℝ => LFunction (1 : DirichletCharacter ℂ q) σ ^ 3 *
      LFunction χ (σ + y) ^ 4 * LFunction (χ^2) (σ + 2*y)) (𝓝[>] 1) (𝓝 0) := by
    have tot := (((horizontal.sub_const 1).mul (pole.pow 3)).mul (quotient.pow 4)).mul twice
    simp only [sub_self, zero_mul] at tot
    refine tot.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    have lt : 1 < (σ : ℂ).re := hσ
    have ne : (σ : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by simpa using (Set.mem_Ioi.mp hσ).ne')
    simp only [Function.comp_apply, Shared.G_eq (q := q) lt, LFunction_eq_LSeries 1 lt]
    field_simp
  have absurd : 1 ≤ ‖(0 : ℂ)‖ := by
    apply ge_of_tendsto lim.norm
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    exact product χ (Set.mem_Ioi.mp hσ) y hy
  norm_num at absurd

theorem certificate (χ : DirichletCharacter ℂ q) (t : ℝ) (h : χ = 1 → t ≠ 0) :
    DirichletCharacter.LFunction χ (1 + t * Complex.I) ≠ 0 := by
  by_cases ht : t = 0
  · simpa [ht] using at_one χ (fun e => h e ht)
  · exact away χ _ (by simp) (by simp [ht])

theorem reOne (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : s.re = 1) (h : χ ≠ 1 ∨ s ≠ 1) :
    DirichletCharacter.LFunction χ s ≠ 0 := by
  have eq : (1 : ℂ) + s.im * I = s := by simpa [hs] using s.re_add_im
  rw [← eq]
  apply certificate
  intro e he
  exact h.elim (fun ne => ne e) (fun ne => ne (by simpa [he] using eq.symm))

end
end Arche.Lessons.Astra.NtProgressions1.Line

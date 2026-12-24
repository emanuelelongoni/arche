import Mathlib

open Finset
open scoped ComplexOrder
noncomputable section
namespace Arche.Lessons.Conformal.WeierstrassFactors

/-- The exponent `z + z²/2 + ⋯ + zⁿ/n`. -/
def expo (n : ℕ) (z : ℂ) : ℂ := ∑ k ∈ range n, z ^ (k+1) / ((k : ℂ)+1)

/-- The factor `E_n(z) = (1 - z) exp (z + z²/2 + ⋯ + zⁿ/n)`. -/
def E (n : ℕ) (z : ℂ) : ℂ := (1 - z) * Complex.exp (expo n z)

lemma expoDeriv (n : ℕ) (z : ℂ) : HasDerivAt (expo n) (∑ k ∈ range n, z ^ k) z := by
  unfold expo
  apply HasDerivAt.fun_sum
  intro k _
  have ne : (k : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero k
  convert (hasDerivAt_pow (k+1) z).div_const ((k : ℂ)+1) using 1
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  field_simp

lemma growthDeriv (n : ℕ) (z : ℂ) :
    HasDerivAt (fun z => Complex.exp (expo n z))
      ((∑ k ∈ range n, z ^ k) * Complex.exp (expo n z)) z := by
  simpa [mul_comm] using (expoDeriv n z).cexp

lemma growthDiff (n : ℕ) : Differentiable ℂ (fun z => Complex.exp (expo n z)) :=
  fun z => (growthDeriv n z).differentiableAt

/-- The derivative of `1 - E_n` is `zⁿ exp (z + ⋯ + zⁿ/n)`. -/
lemma complementDeriv (n : ℕ) (z : ℂ) :
    HasDerivAt (fun z => 1 - E n z) (z ^ n * Complex.exp (expo n z)) z := by
  have h := (((hasDerivAt_id' z).const_sub 1).mul (growthDeriv n z)).const_sub 1
  refine h.congr_deriv ?_
  linear_combination (-Complex.exp (expo n z)) * mul_neg_geom_sum z n

lemma diff (n : ℕ) : Differentiable ℂ (E n) := by
  have h : Differentiable ℂ (fun z => 1 - (1 - E n z)) :=
    fun z => (complementDeriv n z).differentiableAt.const_sub 1
  simpa using h

/-- All coefficients of the power series at `0` are real and not negative. -/
def Nonneg (f : ℂ → ℂ) := ∀ k, 0 ≤ iteratedDeriv k f 0

lemma smooth {f : ℂ → ℂ} (hf : Differentiable ℂ f) (k : ℕ) : ContDiffAt ℂ k f 0 :=
  hf.contDiff.contDiffAt

lemma geomNonneg (n : ℕ) : Nonneg (fun z => ∑ k ∈ range n, z ^ k) := by
  intro j
  rw [iteratedDeriv_fun_sum (fun k _ => smooth (differentiable_pow k) j)]
  refine sum_nonneg fun k _ => ?_
  rw [iteratedDeriv_fun_pow_zero]
  split_ifs
  · exact_mod_cast Nat.zero_le _
  · exact le_rfl

/-- The function `exp (z + ⋯ + zⁿ/n)` has coefficients that are not negative. -/
lemma growthNonneg (n : ℕ) : Nonneg (fun z => Complex.exp (expo n z)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero =>
      have : expo n 0 = 0 := by simp [expo]
      simp [this]
    | succ k =>
      have e : deriv (fun z => Complex.exp (expo n z)) =
          (fun z => ∑ k ∈ range n, z ^ k) * fun z => Complex.exp (expo n z) :=
        funext fun z => (growthDeriv n z).deriv
      rw [iteratedDeriv_succ', e, iteratedDeriv_mul (smooth (by fun_prop) k)
        (smooth (growthDiff n) k)]
      refine sum_nonneg fun i _ => mul_nonneg (mul_nonneg ?_ (geomNonneg n i))
        (ih _ (by omega))
      exact_mod_cast Nat.zero_le _

/-- The coefficients of `zⁿ exp (z + ⋯ + zⁿ/n)`: not negative, and the first `n` are `0`. -/
lemma derivCoeff (n k : ℕ) :
    0 ≤ iteratedDeriv k (fun z => z ^ n * Complex.exp (expo n z)) 0 ∧
    (k < n → iteratedDeriv k (fun z => z ^ n * Complex.exp (expo n z)) 0 = 0) := by
  have e := iteratedDeriv_mul (smooth (differentiable_pow n) k) (smooth (growthDiff n) k)
  change iteratedDeriv k (fun z => z ^ n * Complex.exp (expo n z)) 0 = _ at e
  rw [e]
  simp only [iteratedDeriv_fun_pow_zero]
  constructor
  · refine sum_nonneg fun i _ => mul_nonneg (mul_nonneg (by exact_mod_cast Nat.zero_le _) ?_)
      (growthNonneg n _)
    split_ifs
    · exact_mod_cast Nat.zero_le _
    · exact le_rfl
  · intro h
    refine sum_eq_zero fun i hi => ?_
    have : i ≠ n := by have := mem_range.mp hi; omega
    simp [this]

/-- ana.conformal.weierstrass.proof, Step 1, the power series:
`1 - E_n(z) = zⁿ⁺¹ ∑ c_k z^k` with `c_k ≥ 0` and `∑ c_k = 1`. -/
theorem series (n : ℕ) : ∃ c : ℕ → ℝ, (∀ k, 0 ≤ c k) ∧ HasSum c 1 ∧
    ∀ z : ℂ, HasSum (fun k => z ^ (n+1) * ((c k : ℂ) * z ^ k)) (1 - E n z) := by
  let f := fun z => 1 - E n z
  have df : Differentiable ℂ f := fun z => (complementDeriv n z).differentiableAt
  have ed : deriv f = fun z => z ^ n * Complex.exp (expo n z) :=
    funext fun z => (complementDeriv n z).deriv
  let d := fun k => (k.factorial : ℂ)⁻¹ * iteratedDeriv k f 0
  have d0 : ∀ k < n+1, d k = 0 := by
    intro k hk
    cases k with
    | zero => simp [d, f, E, expo]
    | succ k => simp only [d]; rw [iteratedDeriv_succ', ed, (derivCoeff n k).2 (by omega), mul_zero]
  have dn (k : ℕ) : 0 ≤ d k := by
    cases k with
    | zero => rw [d0 0 (by omega)]
    | succ k =>
      simp only [d]
      rw [iteratedDeriv_succ', ed]
      refine mul_nonneg ?_ (derivCoeff n k).1
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
      exact Complex.zero_le_real.mpr (by positivity)
  have dr (k : ℕ) : d k = ((d k).re : ℂ) := Complex.eq_re_of_ofReal_le (r := 0) (by simpa using dn k)
  have sum (z : ℂ) : HasSum (fun k => z ^ (n+1) * (((d (k+(n+1))).re : ℂ) * z ^ k)) (f z) := by
    have h := Complex.hasSum_taylorSeries_of_entire df 0 z
    have h' : HasSum (fun k => d k * z ^ k) (f z) := by
      convert h using 1
      ext k
      simp only [d, sub_zero, smul_eq_mul]
      ring
    rw [← hasSum_nat_add_iff' (n+1), sum_eq_zero fun k hk => by
      rw [d0 k (mem_range.mp hk), zero_mul], sub_zero] at h'
    convert h' using 1
    ext k
    rw [← dr, pow_add]
    ring
  refine ⟨fun k => (d (k+(n+1))).re, fun k => (Complex.le_def.mp (dn _)).1, ?_, sum⟩
  have one := sum 1
  simp only [one_pow, one_mul, mul_one, f, E, sub_self, zero_mul, sub_zero] at one
  exact Complex.hasSum_ofReal.mp (by simpa using one)

/-- ana.conformal.weierstrass.proof, Step 1: `|1 - E_n(z)| ≤ |z|ⁿ⁺¹` for `|z| ≤ 1`. -/
theorem bound (n : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖1 - E n z‖ ≤ ‖z‖ ^ (n+1) := by
  obtain ⟨c, hc, one, sum⟩ := series n
  rw [← (sum z).tsum_eq]
  have major := one.mul_left (‖z‖ ^ (n+1))
  rw [mul_one] at major
  refine tsum_of_norm_bounded major fun k => ?_
  rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg (hc k)]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (hc k)
    (pow_le_one₀ (norm_nonneg _) hz)) (by positivity)

lemma zero_iff (n : ℕ) (z : ℂ) : E n z = 0 ↔ z = 1 := by
  rw [E, mul_eq_zero, or_iff_left (Complex.exp_ne_zero _), sub_eq_zero, eq_comm]

/-- The factor `E_n(z/a)` has only the zero `a`, and it has the order `1`. -/
lemma order (n : ℕ) {a : ℂ} (ha : a ≠ 0) (z : ℂ) :
    analyticOrderAt (fun w => E n (w/a)) z = if a = z then 1 else 0 := by
  have an : AnalyticAt ℂ (fun w => E n (w/a)) z :=
    ((diff n).comp (differentiable_id.div_const a)).analyticAt z
  split_ifs with h
  · subst h
    have ne : Complex.exp (expo n (a/a)) ≠ 0 := Complex.exp_ne_zero _
    refine (AnalyticAt.analyticOrderAt_eq_natCast (n := 1) an).mpr
      ⟨fun w => -a⁻¹ * Complex.exp (expo n (w/a)), ?_, ?_, ?_⟩
    · exact (((growthDiff n).comp (differentiable_id.div_const a)).const_mul (-a⁻¹)).analyticAt a
    · exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero ha)) ne
    · refine Filter.Eventually.of_forall fun w => ?_
      simp only [E, smul_eq_mul, pow_one]
      field_simp
      ring
  · refine analyticOrderAt_eq_zero.mpr (.inr ?_)
    rw [Ne, zero_iff, div_eq_one_iff_eq ha]
    exact fun e => h e.symm

end Arche.Lessons.Conformal.WeierstrassFactors

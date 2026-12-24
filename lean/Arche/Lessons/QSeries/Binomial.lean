import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Tactic

namespace Arche.Lessons.QSeries.Binomial
open Finset Filter
noncomputable section

/-- `(a)_n = ∏_{i < n} (1 - a q^i)`. -/
def fin (q a : ℂ) (n : ℕ) : ℂ := ∏ i ∈ range n, (1 - a*q^i)
/-- `(a)_∞ = ∏_{i ≥ 0} (1 - a q^i)`. -/
def inf (q a : ℂ) : ℂ := ∏' i : ℕ, (1 - a*q^i)

variable {q : ℂ} (hq : ‖q‖ < 1)
include hq

lemma summable (a : ℂ) : Summable fun i : ℕ => ‖-(a*q^i)‖ := by
  simpa [norm_mul, norm_pow] using
    (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left ‖a‖

lemma converges (a : ℂ) : Multipliable fun i : ℕ => 1 - a*q^i := by
  simpa [sub_eq_add_neg] using multipliable_one_add_of_summable (summable hq a)

/-- `(z)_∞ = (1 - z) (qz)_∞`. -/
lemma first_factor (z : ℂ) : inf q z = (1-z) * inf q (q*z) := by
  have s (i : ℕ) : 1 - z*q^(i+1) = 1 - q*z*q^i := by ring
  unfold inf
  rw [tprod_eq_zero_mul' (by simpa only [s] using converges hq (q*z))]
  simp only [s, pow_zero, mul_one]

/-- The product converges uniformly on each disc, so it is holomorphic in the whole plane. -/
lemma holomorphic : Differentiable ℂ (inf q) := by
  intro z
  have h : HasProdLocallyUniformlyOn (fun (i : ℕ) z => 1 + -(z*q^i))
      (fun z => ∏' i : ℕ, (1 + -(z*q^i))) (Metric.ball (0:ℂ) (‖z‖+1)) := by
    apply Summable.hasProdLocallyUniformlyOn_nat_one_add Metric.isOpen_ball
      ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left (‖z‖+1))
    · refine Eventually.of_forall fun i x hx => ?_
      rw [norm_neg, norm_mul, norm_pow]
      have : ‖x‖ < ‖z‖+1 := by simpa using hx
      gcongr
    · intro i; fun_prop
  have d := h.differentiableOn (Eventually.of_forall fun s => by
    simpa [Finset.prod_fn] using DifferentiableOn.finsetProd (fun _ _ => by fun_prop))
    Metric.isOpen_ball
  have e : inf q = fun z => ∏' i : ℕ, (1 + -(z*q^i)) := by
    funext x; simp [inf, sub_eq_add_neg]
  rw [e]
  exact d.differentiableAt (Metric.isOpen_ball.mem_nhds (by simp))

/-- The denominator has no zero in the unit disc. -/
lemma nonzero {z : ℂ} (hz : ‖z‖ < 1) : inf q z ≠ 0 := by
  have := tprod_one_add_ne_zero_of_summable (f := fun i : ℕ => -(z*q^i)) (fun i h => by
    have e : z*q^i = 1 := by linear_combination -h
    have n := congrArg norm e
    rw [norm_mul, norm_pow, norm_one] at n
    have : ‖q‖^i ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
    nlinarith [norm_nonneg z]) (summable hq z)
  simpa [inf, sub_eq_add_neg] using this

/-- Step 1. -/
theorem equation (a : ℂ) :
    DifferentiableOn ℂ (fun z => inf q (a*z) / inf q z) (Metric.ball 0 1) ∧
    inf q (a*0) / inf q 0 = 1 ∧
    ∀ z, ‖z‖ < 1 → (1-z) * (inf q (a*z) / inf q z) =
      (1-a*z) * (inf q (a*(q*z)) / inf q (q*z)) := by
  refine ⟨?_, by simp [inf], fun z hz => ?_⟩
  · apply DifferentiableOn.div
    · exact ((holomorphic hq).comp (differentiable_id.const_mul a)).differentiableOn
    · exact (holomorphic hq).differentiableOn
    · intro z hz
      exact nonzero hq (by simpa using hz)
  · have n := nonzero hq hz
    have f := first_factor hq z
    rw [f] at n ⊢
    rw [first_factor hq (a*z), show q*(a*z) = a*(q*z) by ring]
    have := left_ne_zero_of_mul n
    have := right_ne_zero_of_mul n
    field_simp

omit hq in
/-- Two power series with one sum in the unit disc have the same coefficients. -/
lemma compare {b c : ℕ → ℂ} {f : ℂ → ℂ} (hb : ∀ z, ‖z‖ < 1 → HasSum (fun n => b n * z^n) (f z))
    (hc : ∀ z, ‖z‖ < 1 → HasSum (fun n => c n * z^n) (f z)) : b = c := by
  have p (b : ℕ → ℂ) (hb : ∀ z, ‖z‖ < 1 → HasSum (fun n => b n * z^n) (f z)) :
      HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ b) 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) one_pos] with z hz
    simpa [FormalMultilinearSeries.coeff_ofScalars, mul_comm] using hb z (by simpa using hz)
  exact FormalMultilinearSeries.ofScalars_series_injective (𝕜 := ℂ) ℂ
    ((p b hb).eq_formalMultilinearSeries (p c hc))

/-- Comparison of coefficients in `(1 - αz) f(z) = (1 - βz) f(qz)`. -/
lemma recursion {c : ℕ → ℂ} {f : ℂ → ℂ} (α β : ℂ)
    (hc : ∀ z, ‖z‖ < 1 → HasSum (fun n => c n * z^n) (f z))
    (h : ∀ z, ‖z‖ < 1 → (1-α*z) * f z = (1-β*z) * f (q*z)) (n : ℕ) :
    c (n+1) - α * c n = q^(n+1) * c (n+1) - β * q^n * c n := by
  have shift {c : ℕ → ℂ} {s z : ℂ} (h : HasSum (fun n => c n * z^n) s) (γ : ℂ) :
      HasSum (fun n => (c n - γ * n.casesOn 0 c) * z^n) ((1-γ*z)*s) := by
    have t : HasSum (fun n => (n.casesOn 0 c : ℂ) * z^n) (z*s) := by
      rw [← hasSum_nat_add_iff' 1]
      convert h.mul_left z using 1
      · funext n; simp only [pow_succ]; ring
      · simp
    convert h.sub (t.mul_left γ) using 1
    · funext n; ring
    · ring
  have e := compare (fun z hz => shift (hc z hz) α) (fun z hz => by
    have small : ‖q*z‖ < 1 := by
      rw [norm_mul]; nlinarith [norm_nonneg q, norm_nonneg z]
    have s := hc (q*z) small
    simp only [mul_pow, ← mul_assoc] at s
    rw [h z hz]
    exact shift (c := fun n => c n * q^n) s β)
  have := congrFun e (n+1)
  simp only at this
  linear_combination this

/-- No denominator vanishes. -/
lemma power_ne (n : ℕ) : 1 - q^(n+1) ≠ 0 := by
  intro h
  have e : q^(n+1) = 1 := by linear_combination -h
  have := pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero n)
  rw [← norm_pow, e, norm_one] at this
  exact lt_irrefl _ this

lemma fin_ne (n : ℕ) : fin q q n ≠ 0 := by
  rw [fin, prod_ne_zero_iff]
  intro i _
  simpa [pow_succ'] using power_ne hq i

/-- Step 2. The formula. -/
theorem formula (a : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n => fin q a n / fin q q n * z^n) (inf q (a*z) / inf q z) := by
  obtain ⟨d, one, eq⟩ := equation hq a
  let c (n : ℕ) : ℂ := (n.factorial : ℂ)⁻¹ * iteratedDeriv n (fun z => inf q (a*z) / inf q z) 0
  have taylor (z : ℂ) (hz : ‖z‖ < 1) :
      HasSum (fun n => c n * z^n) (inf q (a*z) / inf q z) := by
    have h := Complex.hasSum_taylorSeries_on_ball d (z := z) (by simpa using hz)
    convert h using 1
    funext n
    simp only [c, sub_zero, smul_eq_mul]
    ring
  have r := recursion hq 1 a taylor (fun z hz => by simpa using eq z hz)
  have v : c = fun n => fin q a n / fin q q n := by
    funext n
    induction n with
    | zero => simpa [c, fin] using one
    | succ n ih =>
      have p := power_ne hq n
      have f := fin_ne hq n
      have h := r n
      rw [ih] at h
      have g : fin q q (n+1) = fin q q n * (1 - q^(n+1)) := by
        rw [fin, prod_range_succ, ← fin, pow_succ']
      have k : fin q a (n+1) = fin q a n * (1 - a*q^n) := by rw [fin, prod_range_succ, ← fin]
      rw [g, k, eq_div_iff (mul_ne_zero f p)]
      field_simp at h
      linear_combination h
  simpa only [v] using taylor z hz

/-- Step 3. Euler's first formula is the case `a = 0`. -/
theorem euler_one {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n => z^n / fin q q n) (1 / inf q z) := by
  have h := formula hq 0 hz
  simpa [fin, inf, div_eq_mul_inv, mul_comm] using h

/-- Step 3. Euler's second formula, for all `z`. -/
theorem euler_two (z : ℂ) :
    HasSum (fun n : ℕ => (-1)^n * q^(n*(n-1)/2) / fin q q n * z^n) (inf q z) := by
  let c (n : ℕ) : ℂ := (n.factorial : ℂ)⁻¹ * iteratedDeriv n (inf q) 0
  have taylor (z : ℂ) : HasSum (fun n => c n * z^n) (inf q z) := by
    have h := Complex.hasSum_taylorSeries_of_entire (holomorphic hq) 0 z
    convert h using 1
    funext n
    simp only [c, sub_zero, smul_eq_mul]
    ring
  have r := recursion hq 0 1 (fun z _ => taylor z) (fun z _ => by
    simpa using first_factor hq z)
  have v : c = fun n => (-1)^n * q^(n*(n-1)/2) / fin q q n := by
    funext n
    induction n with
    | zero => simp [c, fin, inf]
    | succ n ih =>
      have p := power_ne hq n
      have f := fin_ne hq n
      have h := r n
      rw [ih] at h
      have g : fin q q (n+1) = fin q q n * (1 - q^(n+1)) := by
        rw [fin, prod_range_succ, ← fin, pow_succ']
      have t : (n+1)*(n+1-1)/2 = n + n*(n-1)/2 := by
        have e : (n+1)*(n+1-1) = 2*n + n*(n-1) := by
          cases n with
          | zero => rfl
          | succ n => simp only [Nat.add_sub_cancel]; ring
        omega
      rw [g, t, eq_div_iff (mul_ne_zero f p), pow_add, pow_succ (-1 : ℂ)]
      field_simp at h
      linear_combination h
  simpa only [v] using taylor z

/-- nt.q-series.binomial.proof. The binomial theorem for q-series and Euler's two formulas, for
complex numbers. All infinite products converge, and no denominator vanishes. -/
theorem binomial :
    (∀ a, Multipliable fun i : ℕ => 1 - a*q^i) ∧
    (∀ n, fin q q n = ∏ i ∈ range n, (1 - q^(i+1)) ∧ fin q q n ≠ 0) ∧
    (∀ a z : ℂ, ‖z‖ < 1 → inf q z ≠ 0 ∧
      HasSum (fun n => fin q a n / fin q q n * z^n) (inf q (a*z) / inf q z)) ∧
    (∀ z : ℂ, ‖z‖ < 1 → HasSum (fun n => z^n / fin q q n) (1 / inf q z)) ∧
    (∀ z : ℂ, HasSum (fun n : ℕ => (-1)^n * q^(n*(n-1)/2) / fin q q n * z^n) (inf q z)) :=
  ⟨converges hq, fun n => ⟨prod_congr rfl fun i _ => by rw [pow_succ'], fin_ne hq n⟩,
    fun a _ hz => ⟨nonzero hq hz, formula hq a hz⟩, fun _ hz => euler_one hq hz, euler_two hq⟩

end
end Arche.Lessons.QSeries.Binomial

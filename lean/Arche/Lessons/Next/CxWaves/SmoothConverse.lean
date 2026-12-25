import Arche.Lessons.Next.CxWaves.Localisation
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries

set_option autoImplicit false

/-!
Certificate for `ana.waves.smooth-converse.proof`, by the steps of the prose. "Has `k` continuous
derivatives" is Mathlib's `ContDiff ℝ k f`, and "has derivatives of all orders" is `ContDiff ℝ ∞ f`.
The sums over `ℤ` converge uniformly along all finite sets of integers, which contains the symmetric
partial sums.
-/

namespace Arche.Lessons.Next.CxWaves.SmoothConverse

open Filter Topology
open scoped ContDiff
open Arche.Lessons.FourierSeries.Smooth (T F e a D w)
open Arche.Lessons.Next.CxWaves.Shift (wave)
open Arche.Lessons.Next.CxWaves.Localisation

noncomputable section

/-- The term `(2πin)^j f̂(n) e^{2πinx}` of the series for the `j`-th derivative. -/
def term (f : ℝ → ℂ) (j : ℕ) (n : ℤ) (x : ℝ) : ℂ :=
  (2 * Real.pi * Complex.I * n) ^ j * coeff f n * wave n x

/-- A wave has absolute value `1`. -/
theorem norm_wave (n : ℤ) (x : ℝ) : ‖wave n x‖ = 1 := by
  rw [wave, show 2 * (Real.pi : ℂ) * Complex.I * n * x = ((2 * Real.pi * n * x : ℝ) : ℂ) * Complex.I
    by push_cast; ring, Complex.norm_exp_ofReal_mul_I]

/-- The absolute value of a term does not depend on `x`. -/
theorem norm_term (f : ℝ → ℂ) (j : ℕ) (n : ℤ) (x : ℝ) :
    ‖term f j n x‖ = (2 * Real.pi) ^ j * (|(n : ℝ)| ^ j * ‖coeff f n‖) := by
  rw [term, norm_mul, norm_wave, mul_one, norm_mul, norm_pow, norm_mul, norm_mul, norm_mul,
    Complex.norm_I, Complex.norm_real, Complex.norm_intCast, Real.norm_of_nonneg Real.pi_pos.le,
    Complex.norm_two, mul_one, mul_pow, mul_assoc]

/-- The next term is the slope of the term. -/
theorem hasDerivAt_term (f : ℝ → ℂ) (j : ℕ) (n : ℤ) (x : ℝ) :
    HasDerivAt (term f j n) (term f (j + 1) n x) x := by
  have h1 : HasDerivAt (fun x : ℝ => 2 * Real.pi * Complex.I * n * (x : ℂ))
      (2 * Real.pi * Complex.I * n * 1) x :=
    (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul _
  refine (h1.cexp.const_mul ((2 * Real.pi * Complex.I * n) ^ j * coeff f n)).congr_deriv ?_
  simp only [term, wave, pow_succ]
  ring

/-- Comparison: with the power `k` all smaller powers can be summed. -/
theorem summable_le {b : ℤ → ℝ} (hb : ∀ n, 0 ≤ b n) {j k : ℕ} (hjk : j ≤ k)
    (h : Summable fun n : ℤ => |(n : ℝ)| ^ k * b n) :
    Summable fun n : ℤ => |(n : ℝ)| ^ j * b n := by
  refine Summable.of_norm_bounded_eventually h ?_
  filter_upwards [eventually_cofinite_ne (0 : ℤ)] with n hn
  have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hb n))]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1 hjk) (hb n)

/-- Step 1: part (a). -/
theorem part_a {f : ℝ → ℂ} (hf : Continuous f) (hp : ∀ x, f (x + 1) = f x) (k : ℕ)
    (h : Summable fun n : ℤ => |(n : ℝ)| ^ k * ‖coeff f n‖) :
    ContDiff ℝ k f ∧ ∀ j ≤ k, TendstoUniformly
      (fun (s : Finset ℤ) (x : ℝ) => ∑ n ∈ s, term f j n x) (iteratedDeriv j f) atTop := by
  have hs (j : ℕ) (hj : j ≤ k) :
      Summable fun n : ℤ => (2 * Real.pi) ^ j * (|(n : ℝ)| ^ j * ‖coeff f n‖) :=
    (summable_le (fun n => norm_nonneg _) hj h).mul_left _
  have hsum (j : ℕ) (hj : j ≤ k) (x : ℝ) : Summable fun n => term f j n x :=
    Summable.of_norm (by simpa only [norm_term] using hs j hj)
  -- for `j = 0` the sum is `f`
  have h0 : (fun x => ∑' n, term f 0 n x) = f := by
    funext x
    have h1 : Summable fun n => ‖a (circle f hf hp) n‖ := by
      simpa only [a_circle, pow_zero, one_mul] using hs 0 (Nat.zero_le _)
    have h2 := (Arche.Lessons.FourierSeries.Smooth.uniform _ h1).map
      (ContinuousMap.evalCLM ℂ (x : T)) (ContinuousMap.evalCLM ℂ (x : T)).continuous
    refine (h2.congr_fun ?_).tsum_eq
    intro n
    change term f 0 n x = a (circle f hf hp) n * e n (x : T)
    rw [a_circle, e_coe, term, pow_zero, one_mul]
  -- the sum of the slopes is the slope of the sum
  have hd (j : ℕ) (hj : j < k) (x : ℝ) :
      HasDerivAt (fun x => ∑' n, term f j n x) (∑' n, term f (j + 1) n x) x :=
    hasDerivAt_tsum (hs (j + 1) hj) (hasDerivAt_term f j) (fun n y => (norm_term f _ n y).le)
      (hsum j hj.le 0) x
  have hit (j : ℕ) (hj : j ≤ k) : iteratedDeriv j f = fun x => ∑' n, term f j n x := by
    induction j with
    | zero => rw [iteratedDeriv_zero, h0]
    | succ j ih =>
      rw [iteratedDeriv_succ, ih (Nat.le_of_succ_le hj)]
      exact funext fun x => (hd j hj x).deriv
  constructor
  · refine contDiff_iff_iteratedDeriv.2 ⟨fun j hj => ?_, fun j hj => ?_⟩
    · have hj' : j ≤ k := by exact_mod_cast hj
      rw [hit j hj']
      exact continuous_tsum
        (fun n => continuous_iff_continuousAt.2 fun x => (hasDerivAt_term f j n x).continuousAt)
        (hs j hj') fun n x => (norm_term f j n x).le
    · have hj' : j < k := by exact_mod_cast hj
      rw [hit j hj'.le]
      exact fun x => (hd j hj' x).differentiableAt
  · intro j hj
    rw [hit j hj]
    exact tendstoUniformly_tsum (hs j hj) fun n x => (norm_term f j n x).le

/-- The derivatives of a function with period `1` have the period `1`. -/
theorem iteratedDeriv_periodic {f : ℝ → ℂ} (hp : ∀ x, f (x + 1) = f x) (j : ℕ) (x : ℝ) :
    iteratedDeriv j f (x + 1) = iteratedDeriv j f x := by
  induction j generalizing x with
  | zero => simpa using hp x
  | succ j ih =>
    rw [iteratedDeriv_succ, ← deriv_comp_add_const]
    exact congrArg (fun g => deriv g x) (funext ih)

/-- Step 2: part (b). -/
theorem part_b {f : ℝ → ℂ} (hf : Continuous f) (hp : ∀ x, f (x + 1) = f x) :
    ContDiff ℝ ∞ f ↔
      ∀ k : ℕ, Tendsto (fun n : ℤ => (n : ℂ) ^ k * coeff f n) cofinite (𝓝 0) := by
  constructor
  · intro h k
    have hc (j : ℕ) : Continuous (iteratedDeriv j f) :=
      h.continuous_iteratedDeriv j (by exact_mod_cast le_top)
    have hder (j : ℕ) (x : ℝ) : HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j + 1) f x) x := by
      rw [iteratedDeriv_succ]
      exact ((h.differentiable_iteratedDeriv j (by exact_mod_cast ENat.natCast_lt_top j)) x).hasDerivAt
    let g (j : ℕ) : F := circle (iteratedDeriv j f) (hc j) (iteratedDeriv_periodic hp j)
    have key := (Arche.Lessons.FourierSeries.Smooth.repeated g k fun j _ x => hder j x).2
    simpa only [g, a_circle, iteratedDeriv_zero] using key
  · intro h
    refine contDiff_infty.2 fun k => (part_a hf hp k ?_).1
    -- pay two powers
    refine Summable.of_norm_bounded_eventually
      ((Real.summable_one_div_int_pow (p := 2)).2 one_lt_two) ?_
    have h1 := (tendsto_zero_iff_norm_tendsto_zero.1 (h (k + 2))).eventually_le_const one_pos
    filter_upwards [h1, eventually_cofinite_ne (0 : ℤ)] with n hn hn0
    have hpos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    rw [norm_mul, norm_pow, Complex.norm_intCast, pow_add, sq_abs] at hn
    rw [Real.norm_of_nonneg (by positivity), le_div_iff₀ hpos]
    linarith

/-- `ana.waves.smooth-converse.proof`: both parts. -/
theorem smoothConverse {f : ℝ → ℂ} (hf : Continuous f) (hp : ∀ x, f (x + 1) = f x) :
    -- (a)
    (∀ k : ℕ, (Summable fun n : ℤ => |(n : ℝ)| ^ k * ‖coeff f n‖) →
      ContDiff ℝ k f ∧ ∀ j ≤ k, TendstoUniformly
        (fun (s : Finset ℤ) (x : ℝ) =>
          ∑ n ∈ s, (2 * Real.pi * Complex.I * n) ^ j * coeff f n * wave n x)
        (iteratedDeriv j f) atTop) ∧
    -- (b)
    (ContDiff ℝ ∞ f ↔
      ∀ k : ℕ, Tendsto (fun n : ℤ => (n : ℂ) ^ k * coeff f n) cofinite (𝓝 0)) :=
  ⟨fun k => part_a hf hp k, part_b hf hp⟩

end

end Arche.Lessons.Next.CxWaves.SmoothConverse

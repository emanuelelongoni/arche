import Mathlib
import Arche.Lessons.FourierSeries.Wirtinger
open MeasureTheory Filter Topology ComplexConjugate
open scoped Real
noncomputable section
namespace Arche.Lessons.FourierSeries.Zeta
open Arche.Lessons.FourierSeries.Wirtinger
open Arche.Lessons.FourierSeries.Smooth Arche.Lessons.FourierSeries.Wirtinger

def P (x : ℝ) : ℂ := x * (1 - (x : ℂ))
def Q (x : ℝ) : ℂ := 1 - 2 * (x : ℂ)
def f : F := ⟨AddCircle.liftIco 1 0 P,
  AddCircle.liftIco_zero_continuous (by simp [P]) (by unfold P; fun_prop)⟩

lemma value {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : f x = P x := by
  rcases hx.2.eq_or_lt with he|hl
  · subst x
    rw [AddCircle.coe_period, ← AddCircle.coe_zero (p := (1 : ℝ))]
    change AddCircle.liftIco 1 0 P ↑(0 : ℝ) = _
    rw [AddCircle.liftIco_zero_coe_apply (by simp)]
    simp [P]
  exact AddCircle.liftIco_zero_coe_apply (f := P) ⟨hx.1,hl⟩

abbrev coeff : (ℝ → ℂ) → ℤ → ℂ := AddCircle.fourierCoeffOn (show (0 : ℝ) < 1 by norm_num)

lemma bridge (n : ℤ) : a f n = coeff P n := by
  have h := AddCircle.fourierCoeff_liftIco_eq (T := 1) (a := 0) P n
  change AddCircle.fourierCoeff (AddCircle.liftIco 1 0 P) n = AddCircle.fourierCoeffOn (by norm_num : (0 : ℝ) < 1) P n
  have aux (b : ℝ) (hb : 0 < b) (he : b = 1) :
      AddCircle.fourierCoeffOn hb P n = coeff P n := by subst b; rfl
  exact h.trans (aux _ _ (zero_add _))

lemma mean : a f 0 = 1/6 := by
  rw [bridge, coeff, AddCircle.fourierCoeffOn_eq_integral]
  simp only [sub_zero, one_div, inv_one, one_smul, neg_zero, AddCircle.fourier_zero]
  rw [show P = fun x : ℝ => ((x - x^2 : ℝ) : ℂ) by ext1 x; simp [P]; ring,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
    integral_id, integral_pow]
  norm_num

/-- x.ana.fourier.zeta.solution step 1. Two integrations by parts. -/
theorem coefficients (n : ℤ) (hn : n ≠ 0) : a f n = -1 / (2 * (π : ℂ)^2 * n^2) := by
  have hp (x : ℝ) : HasDerivAt P (Q x) x := by
    convert (Complex.ofRealCLM.hasDerivAt.mul
      (Complex.ofRealCLM.hasDerivAt.const_sub (1 : ℂ))) using 1
    · rfl
    · simp [Q]; ring
  have hq (x : ℝ) : HasDerivAt Q (-2) x := by
    convert ((Complex.ofRealCLM.hasDerivAt.const_mul (2 : ℂ)).const_sub 1) using 1
    · rfl
    · simp
  have hc : coeff (fun _ => -2) n = 0 := by
    have hh := congrFun (AddCircle.fourierCoeff_const (T := 1) (-2 : ℂ)) n
    rw [AddCircle.fourierCoeff_eq_intervalIntegral _ _ 0] at hh
    simpa [coeff, AddCircle.fourierCoeffOn_eq_integral, Pi.single_apply, hn] using hh
  have h1 := AddCircle.fourierCoeffOn_of_hasDerivAt (by norm_num : (0 : ℝ) < 1) hn
    (fun x _ => hp x) (Continuous.intervalIntegrable (by unfold Q; fun_prop) _ _)
  have h2 := AddCircle.fourierCoeffOn_of_hasDerivAt (by norm_num : (0 : ℝ) < 1) hn
    (f' := fun _ => -2) (fun x _ => hq x) (continuous_const.intervalIntegrable _ _)
  unfold coeff at hc
  rw [bridge, coeff, h1, h2, hc]
  simp [P,Q]
  field_simp
  ring_nf
  simp [Complex.I_sq]

lemma square : energy f = 1/30 := by
  rw [energy, μ, AddCircle.integral_haarAddCircle, inv_one, one_smul,
    ← AddCircle.intervalIntegral_preimage 1 0, zero_add]
  trans ∫ x : ℝ in 0..1, x^2 - 2*x^3 + x^4
  · apply intervalIntegral.integral_congr
    intro x hx
    dsimp only
    rw [value (x := x) (by simpa using hx)]
    simp [P, ← Complex.ofReal_one, ← Complex.ofReal_sub, mul_pow]
    ring
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, integral_pow, integral_pow, integral_pow]
  norm_num

def term (p n : ℕ) := 1 / ((n : ℝ)+1)^p
lemma series (p : ℕ) (hp : 1 < p) : Summable (term p) := by
  unfold term
  simpa [Function.comp_def] using (Real.summable_one_div_nat_pow.mpr hp).comp_injective
    (show Function.Injective (fun n : ℕ => n+1) by intro x y h; exact Nat.add_right_cancel h)

lemma paired (b : ℤ → ℝ) (p : ℕ) (hp : 1 < p) (c : ℝ)
    (h : ∀ n : ℕ, b (n+1) = c * term p n ∧ b (-(n+1)) = c * term p n) :
    HasSum b (c * ∑' n, term p n + b 0 + c * ∑' n, term p n) := by
  apply HasSum.of_add_one_of_neg_add_one
  · simp_rw [fun n => (h n).1]
    exact (series p hp).hasSum.mul_left c
  · simp_rw [fun n => (h n).2]
    exact (series p hp).hasSum.mul_left c

/-- x.ana.fourier.zeta.solution step 2. Evaluate the absolutely convergent series at zero. -/
theorem second : HasSum (term 2) (π^2 / 6) := by
  have s : Summable (fun n => ‖a f n‖) := by
    apply (paired _ 2 (by decide) (1/(2*π^2)) ?_).summable
    intro n
    have hn : (n : ℤ)+1 ≠ 0 := by omega
    rw [coefficients _ hn, coefficients _ (neg_ne_zero.mpr hn), Int.cast_neg, neg_sq]
    simp only [norm_div, norm_neg, norm_one, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_intCast, Complex.norm_ofNat, and_self]
    simp only [Int.cast_add, Int.cast_one, Int.cast_natCast,
      abs_of_pos Real.pi_pos, abs_of_pos (show (0 : ℝ) < n+1 by positivity), term]
    field_simp
  have h := ContinuousMap.hasSum_apply (uniform f s) 0
  have z : f 0 = 0 := by simpa [P] using value (x := 0) (by simp)
  have h' : HasSum (fun n => (a f n).re) 0 := by
    simpa [e,z] using Complex.hasSum_re h
  have hs := paired (fun n => (a f n).re) 2 (by decide) (-1/(2*π^2)) (by
    intro n
    have hn : (n : ℤ)+1 ≠ 0 := by omega
    have hr : a f (n+1) = ((-1 / (2*π^2*((n : ℝ)+1)^2) : ℝ) : ℂ) := by
      rw [coefficients _ hn]; push_cast; rfl
    have he : a f (-(n+1)) = a f (n+1) := by rw [coefficients _ (neg_ne_zero.mpr hn), coefficients _ hn, Int.cast_neg, neg_sq]
    rw [he,hr,Complex.ofReal_re]
    simp [term]; field_simp)
  have eq := hs.unique h'
  rw [mean] at eq
  norm_num [Complex.div_re] at eq
  field_simp at eq
  convert (series 2 (by decide)).hasSum using 1
  linarith

/-- x.ana.fourier.zeta.solution step 3. Apply Parseval to the quadratic. -/
theorem fourth : HasSum (term 4) (π^4 / 90) := by
  have hs := paired (fun n => ‖a f n‖^2) 4 (by decide) (1/(4*π^4)) (by
    intro n
    have hn : (n : ℤ)+1 ≠ 0 := by omega
    rw [coefficients _ hn, coefficients _ (neg_ne_zero.mpr hn), Int.cast_neg, neg_sq]
    simp only [norm_div, norm_neg, norm_one, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_intCast, Complex.norm_ofNat, and_self]
    simp only [Int.cast_add, Int.cast_one, Int.cast_natCast,
      abs_of_pos Real.pi_pos, abs_of_pos (show (0 : ℝ) < n+1 by positivity), term]
    field_simp
    ring)
  have eq := hs.unique (parseval f)
  rw [mean,square] at eq
  norm_num at eq
  field_simp at eq
  convert (series 4 (by decide)).hasSum using 1
  linarith

/-- x.ana.fourier.zeta.solution. Coefficients and both positive-index sums. -/
theorem zeta :
    (∀ x ∈ Set.Icc (0 : ℝ) 1, f x = P x) ∧ a f 0 = 1/6 ∧
    (∀ n : ℤ, n ≠ 0 → a f n = -1 / (2 * (π : ℂ)^2 * n^2)) ∧
    HasSum (term 2) (π^2 / 6) ∧ HasSum (term 4) (π^4 / 90) :=
  ⟨fun _ hx => value hx, mean, coefficients, second, fourth⟩

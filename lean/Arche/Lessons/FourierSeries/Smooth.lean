import Mathlib
open MeasureTheory Filter Topology ComplexConjugate
open scoped Real
noncomputable section
namespace Arche.Lessons.FourierSeries.Smooth

abbrev T := AddCircle (1 : ℝ)
abbrev F := C(T, ℂ)
abbrev μ : Measure T := AddCircle.haarAddCircle
abbrev L : F →L[ℂ] Lp ℂ 2 μ := ContinuousMap.toLp 2 μ ℂ
abbrev e (n : ℤ) : F := AddCircle.fourier n
abbrev a (f : F) := AddCircle.fourierCoeff f
abbrev D (f g : F) := ∀ x : ℝ, HasDerivAt (fun y : ℝ => f (y : T)) (g (x : T)) x
def w : ℂ := 2 * Real.pi * Complex.I

lemma unique {f g : F} (h : a f = a g) : f = g := by
  apply ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) μ
  apply AddCircle.fourierBasis.repr.injective
  ext i : 2
  rw [AddCircle.fourierBasis_repr, AddCircle.fourierBasis_repr, AddCircle.fourierCoeff_toLp, AddCircle.fourierCoeff_toLp]
  exact congrFun h i

lemma bessel (f : F) : Summable (fun n => ‖a f n‖ ^ 2) := by
  have h := (AddCircle.hasSum_sq_fourierCoeff (L f)).summable
  simp only [L, μ, AddCircle.fourierCoeff_toLp] at h
  exact h

lemma decay (f : F) : Tendsto (a f) cofinite (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa [Real.sqrt_sq (norm_nonneg _)] using (bessel f).tendsto_cofinite_zero.sqrt

/-- ana.fourier.smooth.proof (a). Absolute convergence in the uniform norm and uniqueness. -/
theorem uniform (f : F) (h : Summable (fun i => ‖a f i‖)) :
    HasSum (fun i => a f i • e i) f := by
  have s : Summable (fun i => a f i • e i) := by
    apply Summable.of_norm
    simpa [norm_smul, e, AddCircle.fourier_norm] using h
  obtain ⟨g, hg⟩ := s
  have eq : a g = a f := by
    apply AddCircle.fourierCoeff_eq_of_hasSum
    intro x
    simpa [smul_eq_mul, mul_comm, e] using ContinuousMap.hasSum_apply hg x
  exact unique eq ▸ hg

lemma symmetric (f : F) (h : Summable (fun i => ‖a f i‖)) :
    Tendsto (fun N : ℕ => ∑ i ∈ Finset.Icc (-(N : ℤ)) N, a f i • e i) atTop (𝓝 f) :=
  (uniform f h).comp Finset.tendsto_Icc_neg

lemma parts {f g : F} (h : D f g) (n : ℤ) : a g n = w * n * a f n := by
  have eq := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := 0) (b := 1) (fun x _ => AddCircle.hasDerivAt_fourier_neg 1 n x) (fun x _ => h x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  simp only [Complex.ofReal_one, div_one, AddCircle.coe_period, AddCircle.coe_zero, sub_self,
    mul_assoc, intervalIntegral.integral_const_mul] at eq
  simp only [a, AddCircle.fourierCoeff_eq_intervalIntegral _ _ 0, one_div, inv_one, one_smul,
    zero_add, smul_eq_mul, w]
  rw [eq]
  ring

lemma wn : w ≠ 0 := by simp [w, Real.pi_ne_zero]

/-- ana.fourier.smooth.proof (b). A chain of k continuous periodic derivatives. -/
theorem repeated (f : ℕ → F) (k : ℕ) (h : ∀ j < k, D (f j) (f (j+1))) :
    (∀ n : ℤ, a (f k) n = (w * n)^k * a (f 0) n) ∧
    Tendsto (fun n : ℤ => (n : ℂ)^k * a (f 0) n) cofinite (𝓝 0) := by
  have step (n : ℤ) : a (f k) n = (w * n)^k * a (f 0) n := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [parts (h k (by omega)), ih (fun j hj => h j (by omega)), pow_succ]
      ring
  refine ⟨step, ?_⟩
  have t := (decay (f k)).const_mul (w ^ k)⁻¹
  simpa only [step, mul_pow, mul_zero, mul_assoc, inv_mul_cancel_left₀ (pow_ne_zero k wn)] using t

set_option maxHeartbeats 600000 in
/-- ana.fourier.smooth.proof (c). Cauchy–Schwarz against the reciprocal frequencies. -/
theorem absolute {f g : F} (h : D f g) :
    Summable (fun n => ‖a f n‖) ∧ HasSum (fun n => a f n • e n) f := by
  have p : Memℓp (fun n : ℤ => (n : ℝ)⁻¹) 2 := by
    apply memℓp_gen
    simpa [Real.rpow_two, sq_abs, inv_pow, one_div] using
      (Real.summable_one_div_int_pow (p := 2)).mpr (by decide)
  have q : Memℓp (fun n => ‖a g n‖) 2 := by
    apply memℓp_gen
    simpa [Real.rpow_two] using bessel g
  have cs := lp.summable_mul (p := 2) (q := 2) (E := fun _ : ℤ => ℝ)
    (by norm_num; exact Real.HolderConjugate.two_two) ⟨_,p⟩ ⟨_,q⟩
  have s : Summable (fun n => ‖a f n‖) := by
    apply Summable.of_norm_bounded_eventually (cs.div_const ‖w‖)
    filter_upwards [show ∀ᶠ n : ℤ in cofinite, n ≠ 0 by simp [Filter.Eventually]; constructor <;> [use -1; use 1] <;> omega] with n hn
    change ‖‖a f n‖‖ ≤ ‖(n : ℝ)⁻¹‖ * ‖‖a g n‖‖ / ‖w‖
    simp only [abs_norm, abs_abs, parts h, norm_mul, norm_inv, Complex.norm_intCast, Real.norm_eq_abs]
    have hn' : |(n : ℝ)| ≠ 0 := abs_ne_zero.mpr (by exact_mod_cast hn)
    have hw := norm_ne_zero_iff.mpr wn
    exact le_of_eq (by field_simp)
  exact ⟨s, uniform f s⟩

/-- ana.fourier.smooth.proof. Uniform symmetric sums, derivative multipliers and decay,
and absolute and uniform convergence for a continuously differentiable function. -/
theorem smooth :
    (∀ f : F, Summable (fun n => ‖a f n‖) →
      Tendsto (fun N : ℕ => ∑ i ∈ Finset.Icc (-(N : ℤ)) N, a f i • e i) atTop (𝓝 f)) ∧
    (∀ (f : ℕ → F) (k : ℕ), (∀ j < k, D (f j) (f (j+1))) →
      (∀ n : ℤ, a (f k) n = (w * n)^k * a (f 0) n) ∧
      Tendsto (fun n : ℤ => (n : ℂ)^k * a (f 0) n) cofinite (𝓝 0)) ∧
    (∀ f g : F, D f g → Summable (fun n => ‖a f n‖) ∧
      Tendsto (fun N : ℕ => ∑ i ∈ Finset.Icc (-(N : ℤ)) N, a f i • e i) atTop (𝓝 f)) :=
  ⟨symmetric, repeated, fun f _ h => ⟨(absolute h).1, symmetric f (absolute h).1⟩⟩

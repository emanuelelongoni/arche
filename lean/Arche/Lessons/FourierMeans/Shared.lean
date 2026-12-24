import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Tactic

/-!
# Schwartz functions: auxiliary lemmas for the certificates of this folder

A family of bounded differentiable functions that is closed under partial derivatives and under
multiplication by the coordinates consists of Schwartz functions. This is the form in which the prose
checks that a function is in `𝓢`. The last section holds the partial sums of Fourier series.
-/

open MeasureTheory Complex
open scoped SchwartzMap FourierTransform RealInnerProductSpace Real

namespace Arche.Lessons.FourierMeans
noncomputable section

section Closed
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `K` consists of bounded differentiable functions, and is closed under partial derivatives and
multiplication by coordinates. -/
structure ClosedFamily (b : OrthonormalBasis ι ℝ E) (K : Set (E → ℂ)) : Prop where
  bdd : ∀ h ∈ K, ∃ C, ∀ x, ‖h x‖ ≤ C
  diff : ∀ h ∈ K, Differentiable ℝ h
  deriv : ∀ h ∈ K, ∀ i, (fun x => fderiv ℝ h x (b i)) ∈ K
  mul : ∀ h ∈ K, ∀ i, (fun x => ((⟪b i, x⟫ : ℝ) : ℂ) * h x) ∈ K

variable {b : OrthonormalBasis ι ℝ E} {K : Set (E → ℂ)}

/-- `c ↦ (v ↦ v_i c)`. -/
def coordSmul (b : OrthonormalBasis ι ℝ E) (i : ι) : ℂ →L[ℝ] E →L[ℝ] ℂ :=
  ContinuousLinearMap.smulRightL ℝ ℝ ℝ E ℂ (innerSL ℝ (b i))

lemma fderiv_expand (b : OrthonormalBasis ι ℝ E) (h : E → ℂ) :
    fderiv ℝ h = fun x => ∑ i, coordSmul b i (fderiv ℝ h x (b i)) := by
  ext x v
  conv_lhs => rw [← b.sum_repr v, map_sum]
  simp only [sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, b.repr_apply_apply]
  simp [coordSmul]

namespace ClosedFamily
variable (hK : ClosedFamily b K)
include hK

lemma contDiff (n : ℕ) : ∀ h ∈ K, ContDiff ℝ n h := by
  induction n with
  | zero => exact fun h hh => contDiff_zero.mpr (hK.diff h hh).continuous
  | succ n ih =>
    intro h hh
    push_cast
    refine contDiff_succ_iff_fderiv.mpr ⟨hK.diff h hh, by simp, ?_⟩
    rw [fderiv_expand b h]
    exact ContDiff.sum fun i _ => (coordSmul b i).contDiff.comp (ih _ (hK.deriv h hh i))

lemma decay_zero (k : ℕ) : ∀ h ∈ K, ∃ C, ∀ x, ‖x‖ ^ k * ‖h x‖ ≤ C := by
  induction k with
  | zero => simpa using hK.bdd
  | succ k ih =>
    intro h hh
    choose C hC using fun i => ih _ (hK.mul h hh i)
    refine ⟨∑ i, C i, fun x => ?_⟩
    have nx : ‖x‖ ≤ ∑ i, |⟪b i, x⟫| := by
      conv_lhs => rw [← b.sum_repr x]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_smul, b.norm_eq_one, mul_one, b.repr_apply_apply, Real.norm_eq_abs]
    calc ‖x‖ ^ (k+1) * ‖h x‖ = (‖x‖ ^ k * ‖h x‖) * ‖x‖ := by ring
      _ ≤ (‖x‖ ^ k * ‖h x‖) * ∑ i, |⟪b i, x⟫| := by gcongr
      _ = ∑ i, ‖x‖ ^ k * ‖((⟪b i, x⟫ : ℝ) : ℂ) * h x‖ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [norm_mul, norm_real, Real.norm_eq_abs]; ring
      _ ≤ _ := Finset.sum_le_sum fun i _ => hC i x

lemma decay (k n : ℕ) : ∀ h ∈ K, ∃ C, ∀ x, ‖x‖ ^ k * ‖iteratedFDeriv ℝ n h x‖ ≤ C := by
  induction n with
  | zero => simpa using hK.decay_zero k
  | succ n ih =>
    intro h hh
    choose C hC using fun i => ih _ (hK.deriv h hh i)
    refine ⟨∑ i, ‖coordSmul b i‖ * C i, fun x => ?_⟩
    have cd (i : ι) : ContDiff ℝ n fun x => fderiv ℝ h x (b i) := hK.contDiff n _ (hK.deriv h hh i)
    have e := iteratedFDeriv_sum (𝕜 := ℝ) (u := Finset.univ) (i := n)
      (f := fun i x => coordSmul b i (fderiv ℝ h x (b i)))
      fun i _ => (coordSmul b i).contDiff.comp (cd i)
    rw [← norm_iteratedFDeriv_fderiv, fderiv_expand b h, e, Finset.sum_apply]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have := (coordSmul b i).norm_iteratedFDeriv_comp_left (cd i).contDiffAt (x := x) le_rfl
    calc _ ≤ ‖x‖ ^ k * (‖coordSmul b i‖ * ‖iteratedFDeriv ℝ n (fun x => fderiv ℝ h x (b i)) x‖) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = ‖coordSmul b i‖ * (‖x‖ ^ k * ‖iteratedFDeriv ℝ n (fun x => fderiv ℝ h x (b i)) x‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hC i x) (by positivity)

/-- Every member of a closed family is a Schwartz function. -/
theorem schwartz {h : E → ℂ} (hh : h ∈ K) : ∃ g : 𝓢(E, ℂ), ⇑g = h :=
  ⟨⟨h, contDiff_infty.mpr fun n => hK.contDiff n h hh, fun k n => hK.decay k n h hh⟩, rfl⟩

end ClosedFamily
end Closed

/-! ### Bell curves -/

lemma pow_exp_bdd {c : ℝ} (hc : 0 < c) (k : ℕ) : ∃ C, ∀ x : ℝ, |x| ^ k * Real.exp (-c * x ^ 2) ≤ C := by
  refine ⟨1 + k.factorial / c ^ k, fun x => ?_⟩
  have e : 0 < Real.exp (c * x ^ 2) := Real.exp_pos _
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ e]
  have h1 : 1 ≤ Real.exp (c * x ^ 2) := Real.one_le_exp (by positivity)
  have h2 := Real.pow_div_factorial_le_exp (c * x ^ 2) (by positivity) k
  have h3 : |x| ^ k ≤ 1 + (x ^ 2) ^ k := by
    rcases le_total |x| 1 with h | h
    · exact (pow_le_one₀ (abs_nonneg _) h).trans (by linarith [pow_nonneg (sq_nonneg x) k])
    · rw [← sq_abs, ← pow_mul]
      linarith [pow_le_pow_right₀ h (show k ≤ 2 * k by omega)]
  have h4 : (x ^ 2) ^ k ≤ k.factorial / c ^ k * Real.exp (c * x ^ 2) := by
    rw [mul_pow, div_le_iff₀ (by positivity)] at h2
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  linarith

/-- `P(x) e^(-b x²) e^(iθx)` for a polynomial `P`. -/
def polyBell (b : ℂ) (θ : ℝ) (P : Polynomial ℂ) (x : ℝ) : ℂ :=
  P.eval (x : ℂ) * (cexp (-b * (x : ℂ) ^ 2) * cexp ((θ * x : ℝ) * I))

lemma polyBell_deriv (b : ℂ) (θ : ℝ) (P : Polynomial ℂ) (x : ℝ) : HasDerivAt (polyBell b θ P)
    (polyBell b θ (P.derivative - Polynomial.C (2 * b) * Polynomial.X * P
      + Polynomial.C (θ * I) * P) x) x := by
  have hx : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := ofRealCLM.hasDerivAt
  have h1 := (P.hasDerivAt (x : ℂ)).comp x hx
  have h2 := ((hx.pow 2).const_mul (-b)).cexp
  have h3 := ((hx.const_mul (θ : ℂ)).mul_const I).cexp
  convert h1.mul (h2.mul h3) using 1
  · funext t; simp [polyBell]
  · simp [polyBell]; ring

lemma polyBell_family {b : ℂ} (hb : 0 < b.re) (θ : ℝ) :
    ClosedFamily (OrthonormalBasis.singleton Unit ℝ) (Set.range (polyBell b θ)) where
  bdd := by
    rintro _ ⟨P, rfl⟩
    choose C hC using pow_exp_bdd hb
    refine ⟨∑ n ∈ P.support, ‖P.coeff n‖ * C n, fun x => ?_⟩
    rw [polyBell, norm_mul, norm_mul, norm_exp_ofReal_mul_I, mul_one, Polynomial.eval_eq_sum,
      norm_cexp_neg_mul_sq]
    refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (Real.exp_pos _).le).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun n _ => ?_
    rw [norm_mul, norm_pow, norm_real, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC n x) (norm_nonneg _)
  diff := by rintro _ ⟨P, rfl⟩ x; exact (polyBell_deriv b θ P x).differentiableAt
  deriv := by
    rintro _ ⟨P, rfl⟩ i
    refine ⟨P.derivative - Polynomial.C (2 * b) * Polynomial.X * P + Polynomial.C (θ * I) * P,
      funext fun x => ?_⟩
    rw [OrthonormalBasis.singleton_apply, fderiv_apply_one_eq_deriv, (polyBell_deriv b θ P x).deriv]
  mul := by
    rintro _ ⟨P, rfl⟩ i
    refine ⟨Polynomial.X * P, funext fun x => ?_⟩
    rw [OrthonormalBasis.singleton_apply]
    simp [polyBell, mul_assoc]

/-- `c e^(iθx) e^(-π z x²)`, a bell curve with a complex width, as a Schwartz function. -/
theorem exists_bell {z : ℂ} (hz : 0 < z.re) (θ : ℝ) (c : ℂ) :
    ∃ g : 𝓢(ℝ, ℂ), ∀ x : ℝ, g x = c * (cexp ((θ * x : ℝ) * I) * cexp (-π * z * (x : ℂ) ^ 2)) := by
  have h : 0 < ((π : ℂ) * z).re := by rw [re_ofReal_mul]; exact mul_pos Real.pi_pos hz
  obtain ⟨g, hg⟩ := (polyBell_family h θ).schwartz ⟨Polynomial.C c, rfl⟩
  exact ⟨g, fun x => by rw [hg]; simp [polyBell]; ring_nf; simp⟩

/-- The bell curve `e^(-π x²)`. -/
def bell (x : ℝ) : ℂ := cexp (-π * (x : ℂ) ^ 2)

lemma bell_eq (x : ℝ) : bell x = (Real.exp (-π * x ^ 2) : ℝ) := by simp [bell]

lemma norm_bell (x : ℝ) : ‖bell x‖ = Real.exp (-π * x ^ 2) := by
  rw [bell_eq, norm_real, Real.norm_eq_abs, Real.abs_exp]

lemma fourier_bell : 𝓕 bell = bell := by
  have e : bell = fun x : ℝ => cexp (-π * 1 * (x : ℂ) ^ 2) := by funext x; simp [bell]
  rw [e, fourier_gaussian_pi (by simp)]
  simp

/-- The transform of `a u(a x)` is `û(ξ / a)`. -/
lemma fourier_stretch (u : ℝ → ℂ) {a : ℝ} (ha : 0 < a) (ξ : ℝ) :
    𝓕 (fun x => (a : ℂ) * u (a * x)) ξ = 𝓕 u (ξ / a) := by
  rw [Real.fourier_real_eq, Real.fourier_real_eq]
  have h := Measure.integral_comp_mul_left (fun y => Real.fourierChar (-(y * (ξ / a))) • u y) a
  rw [abs_of_pos (inv_pos.mpr ha)] at h
  rw [← inv_smul_eq_iff₀ (inv_ne_zero ha.ne'), inv_inv, ← integral_smul] at h
  rw [← h]
  congr 1
  funext x
  rw [show a * x * (ξ / a) = x * ξ by field_simp, Complex.real_smul, Circle.smul_def, Circle.smul_def,
    smul_eq_mul, smul_eq_mul]
  ring

/-- The transform of `e^(2πi b x) u(x)` is `û(ξ - b)`. -/
lemma fourier_shift (u : ℝ → ℂ) (b ξ : ℝ) :
    𝓕 (fun x => cexp ((2 * π * b * x : ℝ) * I) * u x) ξ = 𝓕 u (ξ - b) := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
  congr 1
  funext x
  rw [smul_eq_mul, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- `∫ |a u(a x)|^p = a^(p-1) ∫ |u|^p`. -/
lemma integral_stretch (u : ℝ → ℂ) {a : ℝ} (ha : 0 < a) (p : ℝ) :
    ∫ x, ‖(a : ℂ) * u (a * x)‖ ^ p = a ^ (p - 1) * ∫ x, ‖u x‖ ^ p := by
  have h := Measure.integral_comp_mul_left (fun y => ‖u y‖ ^ p) a
  simp_rw [norm_mul, norm_real, Real.norm_of_nonneg ha.le, Real.mul_rpow ha.le (norm_nonneg _)]
  rw [integral_const_mul, h, abs_of_pos (inv_pos.mpr ha), smul_eq_mul, Real.rpow_sub_one ha.ne']
  ring

/-! ### Products of two functions of one variable -/

/-- The plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- `u(x₁) v(x₂)`. -/
def tensor (u v : ℝ → ℂ) (x : Plane) : ℂ := u (x 0) * v (x 1)

lemma tensor_deriv (u v : 𝓢(ℝ, ℂ)) (x : Plane) : HasFDerivAt (tensor u v)
    (u (x 0) • (ContinuousLinearMap.toSpanSingleton ℝ (deriv v (x 1))).comp (EuclideanSpace.proj 1) +
      v (x 1) • (ContinuousLinearMap.toSpanSingleton ℝ (deriv u (x 0))).comp (EuclideanSpace.proj 0)) x := by
  have hu := (u.hasDerivAt (x 0)).hasFDerivAt.comp x (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have hv := (v.hasDerivAt (x 1)).hasFDerivAt.comp x (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  exact hu.mul hv

lemma tensor_family : ClosedFamily (EuclideanSpace.basisFun (Fin 2) ℝ)
    {h | ∃ u v : 𝓢(ℝ, ℂ), h = tensor u v} where
  bdd := by
    rintro _ ⟨u, v, rfl⟩
    refine ⟨SchwartzMap.seminorm ℝ 0 0 u * SchwartzMap.seminorm ℝ 0 0 v, fun x => ?_⟩
    rw [tensor, norm_mul]
    exact mul_le_mul (u.norm_le_seminorm ℝ _) (v.norm_le_seminorm ℝ _) (norm_nonneg _) (by positivity)
  diff := by rintro _ ⟨u, v, rfl⟩ x; exact (tensor_deriv u v x).differentiableAt
  deriv := by
    rintro _ ⟨u, v, rfl⟩ i
    simp only [(tensor_deriv u v _).fderiv]
    fin_cases i
    · refine ⟨SchwartzMap.derivCLM ℝ ℂ u, v, funext fun x => ?_⟩
      simp [tensor, mul_comm]
    · refine ⟨u, SchwartzMap.derivCLM ℝ ℂ v, funext fun x => ?_⟩
      simp [tensor]
  mul := by
    have ht : (fun x : ℝ => (x : ℂ)).HasTemperateGrowth := by fun_prop
    rintro _ ⟨u, v, rfl⟩ i
    fin_cases i
    · refine ⟨SchwartzMap.smulLeftCLM ℂ (fun x : ℝ => (x : ℂ)) u, v, funext fun x => ?_⟩
      simp [tensor, SchwartzMap.smulLeftCLM_apply_apply ht, mul_assoc, EuclideanSpace.inner_single_left]
    · refine ⟨u, SchwartzMap.smulLeftCLM ℂ (fun x : ℝ => (x : ℂ)) v, funext fun x => ?_⟩
      simp [tensor, SchwartzMap.smulLeftCLM_apply_apply ht, EuclideanSpace.inner_single_left]
      ring

theorem exists_tensor (u v : 𝓢(ℝ, ℂ)) : ∃ g : 𝓢(Plane, ℂ), ⇑g = tensor u v :=
  tensor_family.schwartz ⟨u, v, rfl⟩

lemma integral_tensor {𝕜 : Type*} [RCLike 𝕜] (u v : ℝ → 𝕜) :
    ∫ x : Plane, u (x 0) * v (x 1) = (∫ s, u s) * ∫ t, v t := by
  rw [← (PiLp.volume_preserving_toLp (Fin 2)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurableEmbedding]
  have := integral_fintype_prod_volume_eq_prod (ι := Fin 2) (𝕜 := 𝕜) (E := fun _ => ℝ) ![u, v]
  simpa [Fin.prod_univ_two] using this

lemma integral_norm_tensor (u v : ℝ → ℂ) (p : ℝ) :
    ∫ x, ‖tensor u v x‖ ^ p = (∫ s, ‖u s‖ ^ p) * ∫ t, ‖v t‖ ^ p := by
  rw [← integral_tensor]
  simp_rw [tensor, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]

/-- The transform of a product is the product of the transforms. -/
theorem fourier_tensor (u v : ℝ → ℂ) (ξ : Plane) :
    𝓕 (tensor u v) ξ = 𝓕 u (ξ 0) * 𝓕 v (ξ 1) := by
  rw [Real.fourier_eq, Real.fourier_real_eq, Real.fourier_real_eq, ← integral_tensor]
  congr 1
  funext x
  have : -⟪x, ξ⟫ = -(x 0 * ξ 0) + -(x 1 * ξ 1) := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp; ring
  rw [this, AddChar.map_add_eq_mul]
  simp only [Circle.smul_def, Circle.coe_mul, smul_eq_mul, tensor]
  ring

/-! ### Partial sums of Fourier series

Functions with the period `1` are functions on `AddCircle 1`, with the length as the measure `μ₁`. -/

section Partial
open Submodule Set
open scoped ENNReal

abbrev T := AddCircle (1 : ℝ)

/-- The length on a period. -/
abbrev μ₁ : Measure T := AddCircle.haarAddCircle

/-- The partial sum `S_N f`. -/
def S (N : ℕ) (f : T → ℂ) (x : T) : ℂ :=
  ∑ n ∈ Finset.Icc (-N : ℤ) N, AddCircle.fourierCoeff f n * AddCircle.fourier n x

/-- The trigonometric polynomials: the finite sums of the functions `c e^(2πinx)`. -/
def Trig : Submodule ℂ C(T, ℂ) := span ℂ (range AddCircle.fourier)

lemma S_cont (N : ℕ) (f : T → ℂ) : Continuous (S N f) := by unfold S; fun_prop

lemma cont_int (u : C(T, ℂ)) : Integrable u μ₁ :=
  u.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma S_add {f g : T → ℂ} (hf : Integrable f μ₁) (hg : Integrable g μ₁) (N : ℕ) :
    S N (f + g) = S N f + S N g := by
  funext x
  simp only [S, AddCircle.fourierCoeff_add hf hg, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma S_smul (c : ℂ) (f : T → ℂ) (N : ℕ) : S N (c • f) = c • S N f := by
  funext x
  simp only [S, AddCircle.fourierCoeff_const_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

lemma S_sub {f g : T → ℂ} (hf : Integrable f μ₁) (hg : Integrable g μ₁) (N : ℕ) :
    S N (f - g) = S N f - S N g := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ g, S_add hf (hg.smul _), S_smul, neg_one_smul, sub_eq_add_neg]

lemma S_fourier (N : ℕ) (m : ℤ) (x : T) : S N (AddCircle.fourier m) x =
    if m ∈ Finset.Icc (-N : ℤ) N then AddCircle.fourier m x else 0 := by
  simp only [S, AddCircle.fourierCoeff_fourier, Pi.single_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq']

/-- `S_N u = u` for a trigonometric polynomial and all large `N`. -/
lemma S_trig {u : C(T, ℂ)} (hu : u ∈ Trig) : ∀ᶠ N in Filter.atTop, S N u = u := by
  induction hu using span_induction with
  | mem _ h =>
    obtain ⟨m, rfl⟩ := h
    filter_upwards [Filter.eventually_ge_atTop m.natAbs] with N hN
    funext x
    rw [S_fourier, ite_eq_left (by rw [Finset.mem_Icc]; omega)]
  | zero => exact .of_forall fun N => by funext x; simp [S, AddCircle.fourierCoeff]
  | add u v _ _ hu hv =>
    filter_upwards [hu, hv] with N h1 h2
    rw [FunLike.coe_add, S_add (cont_int u) (cont_int v), h1, h2]
  | smul c u _ hu =>
    filter_upwards [hu] with N h
    rw [FunLike.coe_smul, S_smul, h]

/-- For fixed `N` the map `S_N` is continuous: `|S_N f| ≤ (2N+1) ‖f‖₁`. -/
lemma S_le (N : ℕ) (f : T → ℂ) (x : T) : ‖S N f x‖ₑ ≤ (2 * N + 1 : ℕ) * eLpNorm f 1 μ₁ := by
  have one (n : ℤ) : ‖AddCircle.fourierCoeff f n * AddCircle.fourier n x‖ₑ ≤ eLpNorm f 1 μ₁ := by
    have h (y : T) (k : ℤ) : ‖AddCircle.fourier k y‖ₑ = 1 := by
      rw [← ofReal_norm, AddCircle.fourier_apply, Circle.norm_coe, ENNReal.ofReal_one]
    rw [eNorm_mul, h, mul_one]
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    simp only [eNorm_smul, h, one_mul]
    exact lintegral_eNorm_le_eLpNorm_one
  refine (eNorm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun n _ => one n).trans_eq ?_)
  rw [nsmul_eq_mul, Int.card_Icc]; congr 2; omega

/-- The trigonometric polynomials are dense in `L^p`. -/
lemma trig_dense {p : ℝ≥0∞} (h1 : 1 ≤ p) (hp : p ≠ ∞) {f : T → ℂ} (hf : MemLp f p μ₁) {ε : ℝ≥0∞}
    (hε : ε ≠ 0) : ∃ u ∈ Trig, eLpNorm (f - ⇑u) p μ₁ < ε := by
  have : Fact (1 ≤ p) := ⟨h1⟩
  have h : hf.toLp ∈ closure (span ℂ (range (AddCircle.fourierLp (T := 1) p)) : Set _) := by
    rw [← topologicalClosure_coe, AddCircle.span_fourierLp_closure_eq_top hp]; trivial
  obtain ⟨y, hy, d⟩ := EMetric.mem_closure_iff.mp h ε hε.bot_lt
  have : y ∈ Trig.map (ContinuousMap.toLp (E := ℂ) p μ₁ ℂ).toLinearMap := by
    rw [Trig, map_span, ← range_comp]; exact hy
  obtain ⟨u, hu, rfl⟩ := this
  refine ⟨u, hu, ?_⟩
  rw [Lp.edist_def] at d
  refine lt_of_eq_of_lt (eLpNorm_congr_ae ?_) d
  exact hf.coeFn_toLp.symm.sub (ContinuousMap.coeFn_toLp μ₁ u).symm

end Partial

end
end Arche.Lessons.FourierMeans

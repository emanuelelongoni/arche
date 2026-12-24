import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.InfiniteAdeleRing
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.RingTheory.Complex
import Mathlib.Tactic

/-!
# The infinite places

The product of the completions at the infinite places is Mathlib's `mixedSpace K`, the product of
one `ℝ` for each real place and one `ℂ` for each complex place. The measure is the usual one at a
real place and twice the usual area at a complex one. The Fourier transform for the character
`e^{-2πi T(x)}` is the classical one after a linear change of variables.
-/

open Set Filter Topology MeasureTheory NumberField NumberField.InfinitePlace Module
open NumberField.mixedEmbedding SchwartzMap
open scoped Classical FourierTransform ComplexConjugate RealInnerProductSpace
noncomputable section
set_option linter.unusedSectionVars false
namespace Arche.Lessons.TateThesis.Infinite

variable {K : Type*} [Field K] [NumberField K]

/-- The number of complex places. -/
abbrev r₂ (K : Type*) [Field K] [NumberField K] : ℕ := nrComplexPlaces K

/-- The number of real places. -/
abbrev r₁ (K : Type*) [Field K] [NumberField K] : ℕ := nrRealPlaces K

/-- The measure on `K∞`: twice the usual area at each complex place. -/
def mu (K : Type*) [Field K] [NumberField K] : Measure (mixedSpace K) := (2 ^ r₂ K : ENNReal) • volume

/-- The sum of `x_v` over the real places and of `2 Re x_v` over the complex ones. -/
def T (x : mixedSpace K) : ℝ := ∑ v, x.1 v + ∑ v, 2 * (x.2 v).re

/-- The character `e^{-2πi T(x)}`. -/
def chi (x : mixedSpace K) : ℂ := Complex.exp (-2 * Real.pi * Complex.I * T x)

lemma T_add (x y : mixedSpace K) : T (x + y) = T x + T y := by
  simp only [T, Prod.fst_add, Prod.snd_add, Pi.add_apply, Complex.add_re, mul_add,
    Finset.sum_add_distrib]
  ring

lemma T_smul (c : ℝ) (x : mixedSpace K) : T (c • x) = c * T x := by
  simp only [T, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Complex.smul_re,
    mul_add, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun v _ => by ring

lemma continuous_T : Continuous (T : mixedSpace K → ℝ) := by unfold T; fun_prop

lemma continuous_chi : Continuous (chi : mixedSpace K → ℂ) := by
  unfold chi; have := continuous_T (K := K); fun_prop

lemma chi_add (x y : mixedSpace K) : chi (x + y) = chi x * chi y := by
  rw [chi, chi, chi, ← Complex.exp_add, T_add]; congr 1; push_cast; ring

lemma norm_chi (x : mixedSpace K) : ‖chi x‖ = 1 := by
  rw [chi, show -2 * Real.pi * Complex.I * (T x : ℂ) = ((-2 * Real.pi * T x : ℝ) : ℂ) * Complex.I
    by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- `T(x)` is the trace for `x ∈ K`: the sum of the values of `x` under all homomorphisms from
`K` to `ℂ`. -/
lemma T_mixedEmbedding (x : K) : T (mixedEmbedding K x) = (Algebra.trace ℚ K x : ℝ) := by
  have h : ((Algebra.trace ℚ K x : ℚ) : ℂ) = ∑ σ : K →+* ℂ, σ x := by
    have := trace_eq_sum_embeddings (K := ℚ) (L := K) ℂ (x := x)
    rw [eq_ratCast] at this
    rw [this]
    exact (Fintype.sum_equiv (RingHom.equivRatAlgHom K ℂ) _ _ fun _ => rfl).symm
  have h2 : ∑ σ : K →+* ℂ, σ x = ∑ i : index K, (indexEquiv K i) x := (Equiv.sum_comp _ _).symm
  have h3 : ((T (mixedEmbedding K x) : ℝ) : ℂ) = ((Algebra.trace ℚ K x : ℚ) : ℂ) := by
    rw [h, h2, Fintype.sum_sum_type, Fintype.sum_prod_type, T]
    push_cast
    congr 1
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [indexEquiv_apply_isReal, mixedEmbedding_apply_isReal, embedding_of_isReal_apply]
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [Fin.sum_univ_two, indexEquiv_apply_isComplex_fst, indexEquiv_apply_isComplex_snd,
        mixedEmbedding_apply_isComplex, ComplexEmbedding.conjugate_coe_eq, Complex.add_conj]
      push_cast; ring
  exact_mod_cast h3

instance : (mu K).IsAddHaarMeasure :=
  Measure.IsAddHaarMeasure.smul _ (by simp) (by simp)

lemma norm_eq_prods (x : mixedSpace K) :
    mixedEmbedding.norm x = (∏ v, |x.1 v|) * ∏ v, ‖x.2 v‖ ^ 2 := by
  rw [mixedEmbedding.norm_apply, InfinitePlace.prod_eq_prod_mul_prod]
  congr 1
  · refine Finset.prod_congr rfl fun v _ => ?_
    rw [normAtPlace_apply_of_isReal v.2, mult_isReal, pow_one, Real.norm_eq_abs]
  · refine Finset.prod_congr rfl fun v _ => ?_
    rw [normAtPlace_apply_of_isComplex v.2, mult_isComplex]

/-! ### Multiplication by an element with components different from zero -/

/-- Multiplication by `a` in `K∞`. -/
def mulE (a : (mixedSpace K)ˣ) : mixedSpace K ≃L[ℝ] mixedSpace K where
  toFun x := a.1 * x
  invFun x := a⁻¹.1 * x
  left_inv x := by simp [← mul_assoc]
  right_inv x := by simp [← mul_assoc]
  map_add' x y := mul_add _ _ _
  map_smul' c x := mul_smul_comm _ _ _
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp] lemma mulE_apply (a : (mixedSpace K)ˣ) (x : mixedSpace K) : mulE a x = a.1 * x := rfl

lemma mulE_symm (a : (mixedSpace K)ˣ) : (mulE a).symm = mulE a⁻¹ := by
  ext <;> rfl

lemma norm_unit_pos (a : (mixedSpace K)ˣ) : 0 < mixedEmbedding.norm a.1 := by
  refine lt_of_le_of_ne (mixedEmbedding.norm_nonneg _) fun h => ?_
  have : mixedEmbedding.norm a.1 * mixedEmbedding.norm a⁻¹.1 = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  rw [← h, zero_mul] at this
  exact zero_ne_one this

lemma det_mulE (a : (mixedSpace K)ˣ) :
    |LinearMap.det ((mulE a : mixedSpace K →L[ℝ] mixedSpace K) : mixedSpace K →ₗ[ℝ] mixedSpace K)| =
      mixedEmbedding.norm a.1 := by
  have h : ((mulE a : mixedSpace K →L[ℝ] mixedSpace K) : mixedSpace K →ₗ[ℝ] mixedSpace K) =
      (LinearMap.pi fun v => (LinearMap.mul ℝ ℝ (a.1.1 v)).comp (LinearMap.proj v)).prodMap
        (LinearMap.pi fun v => (LinearMap.mul ℝ ℂ (a.1.2 v)).comp (LinearMap.proj v)) := by
    ext x <;> rfl
  have h1 (z : ℂ) : LinearMap.det (LinearMap.mul ℝ ℂ z) = ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    exact (DFunLike.congr_fun Algebra.norm_complex_eq z)
  rw [h, LinearMap.det_prodMap, LinearMap.det_pi, LinearMap.det_pi, abs_mul, Finset.abs_prod,
    Finset.abs_prod, norm_eq_prods]
  congr 1
  · exact Finset.prod_congr rfl fun v _ => by simp
  · exact Finset.prod_congr rfl fun v _ => by rw [h1, abs_of_nonneg (sq_nonneg _)]

/-- Multiplication by `a` multiplies the measure by `|a| = ∏ |a_v|_v`. -/
lemma map_mulE (a : (mixedSpace K)ˣ) :
    (mu K).map (mulE a) = ENNReal.ofReal (mixedEmbedding.norm a.1)⁻¹ • mu K := by
  have := Measure.map_linearMap_addHaar_eq_smul_addHaar (mu K)
    (f := ((mulE a : mixedSpace K →L[ℝ] mixedSpace K) : mixedSpace K →ₗ[ℝ] mixedSpace K))
    (by rw [← abs_pos, det_mulE]; exact norm_unit_pos a)
  rwa [abs_inv, det_mulE] at this

lemma integral_mulE (a : (mixedSpace K)ˣ) (g : mixedSpace K → ℂ) :
    ∫ x, g (a.1 * x) ∂mu K = ((mixedEmbedding.norm a.1)⁻¹ : ℝ) * ∫ x, g x ∂mu K := by
  have h : ∫ x, g x ∂(mu K).map (mulE a) = ∫ x, g (a.1 * x) ∂mu K :=
    (mulE a).toHomeomorph.measurableEmbedding.integral_map g
  rw [← h, map_mulE, integral_smul_measure, ENNReal.toReal_ofReal
    (inv_nonneg.2 (norm_unit_pos a).le), Complex.real_smul]

/-- Complex conjugation at the complex places. -/
def conjE : mixedSpace K ≃L[ℝ] mixedSpace K :=
  (ContinuousLinearEquiv.refl ℝ _).prodCongr
    (ContinuousLinearEquiv.piCongrRight fun _ => Complex.conjCLE)

lemma conjE_apply (x : mixedSpace K) : conjE x = (x.1, fun v => conj (x.2 v)) := rfl

lemma preserving_conjE : MeasurePreserving (conjE (K := K)) (mu K) (mu K) := by
  have h : MeasurePreserving (conjE (K := K)) volume volume :=
    (MeasurePreserving.id _).prod (volume_preserving_pi fun _ =>
      Complex.conjLIE.measurePreserving)
  exact h.smul_measure _

/-- The element with the component `1` at the real places and `2` at the complex ones. -/
def two : (mixedSpace K)ˣ where
  val := (1, fun _ => 2)
  inv := (1, fun _ => 2⁻¹)
  val_inv := by ext <;> simp
  inv_val := by ext <;> simp

lemma norm_two : mixedEmbedding.norm (two (K := K)).1 = 4 ^ r₂ K := by
  rw [norm_eq_prods]
  simp [two, r₂, nrComplexPlaces]
  norm_num

/-! ### The Fourier transform -/

/-- The Fourier transform of a Schwartz function on `K∞`. -/
def F (g : 𝓢(mixedSpace K, ℂ)) : 𝓢(mixedSpace K, ℂ) :=
  (2 ^ r₂ K : ℂ) • compCLMOfContinuousLinearEquiv ℂ
    ((conjE.trans (mulE two)).trans (euclidean.toMixed K).symm)
    (𝓕 (compCLMOfContinuousLinearEquiv ℂ (euclidean.toMixed K) g))

lemma inner_eq (x y : euclidean.mixedSpace K) :
    ⟪x, (euclidean.toMixed K).symm (two.1 * conjE (euclidean.toMixed K y))⟫ =
      T (euclidean.toMixed K x * euclidean.toMixed K y) := by
  have h (z w : ℂ) : ⟪z, 2 * conj w⟫ = 2 * (z * w).re := by
    rw [Complex.inner]; simp; ring
  rw [WithLp.prod_inner_apply, PiLp.inner_apply, PiLp.inner_apply, T]
  congr 1
  · refine Finset.sum_congr rfl fun v _ => ?_
    change ⟪x.fst v, 1 * y.fst v⟫ = x.fst v * y.fst v
    simp [mul_comm]
  · exact Finset.sum_congr rfl fun v _ => h (x.snd v) (y.snd v)

/-- The factor `2 ^ r₂` in front of an integral over the Euclidean model. -/
lemma integral_mu (f : mixedSpace K → ℂ) :
    ∫ x, f x ∂mu K = 2 ^ r₂ K * ∫ v, f (euclidean.toMixed K v) := by
  have h := (euclidean.volumePreserving_toMixed K).integral_comp
    (euclidean.toMixed K).toHomeomorph.measurableEmbedding f
  rw [mu, integral_smul_measure, h, ← Complex.coe_smul]
  simp

/-- The Fourier transform on the Euclidean model. -/
lemma fourier_eq_integral (f : euclidean.mixedSpace K → ℂ) (y : mixedSpace K) :
    𝓕 f ((euclidean.toMixed K).symm (two.1 * conjE y)) =
      ∫ v, f v * chi (euclidean.toMixed K v * y) := by
  rw [Real.fourier_eq]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  have h := inner_eq v ((euclidean.toMixed K).symm y)
  rw [ContinuousLinearEquiv.apply_symm_apply] at h
  beta_reduce
  rw [h, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, mul_comm, chi]
  congr 2
  push_cast; ring

/-- The transform is `ĝ(y) = ∫ g(x) e^{-2πi T(xy)} dx`. -/
theorem F_apply (g : 𝓢(mixedSpace K, ℂ)) (y : mixedSpace K) :
    F g y = ∫ x, g x * chi (x * y) ∂mu K := by
  rw [integral_mu, ← fourier_eq_integral (fun v => g (euclidean.toMixed K v)) y]
  rfl

lemma T_conjE (x : mixedSpace K) : T (conjE x) = T x := by
  simp [T, conjE_apply]

lemma conjE_mul (x y : mixedSpace K) : conjE (x * y) = conjE x * conjE y := by
  ext v
  · rfl
  · simp [conjE_apply]

lemma conjE_conjE (x : mixedSpace K) : conjE (conjE x) = x := by
  ext v
  · rfl
  · simp [conjE_apply]

/-- The transform applied twice reverses the sign of the argument. The factor `2 ^ r₂` of the
measure occurs twice, and the change of variables `x ↦ 2 x̄` at the complex places cancels it. -/
theorem F_F (g : 𝓢(mixedSpace K, ℂ)) (x : mixedSpace K) : F (F g) x = g (-x) := by
  let ψ : 𝓢(euclidean.mixedSpace K, ℂ) :=
    compCLMOfContinuousLinearEquiv ℂ (euclidean.toMixed K) g
  let z : mixedSpace K := (two⁻¹).1 * conjE x
  let H : mixedSpace K → ℂ := fun w => (2 ^ r₂ K * 𝓕 ψ ((euclidean.toMixed K).symm w)) * chi (w * z)
  have hz : two.1 * conjE z = x := by
    have : conjE (K := K) (two⁻¹).1 = (two⁻¹).1 := by
      ext v
      · rfl
      · change conj (2⁻¹ : ℂ) = 2⁻¹
        rw [map_inv₀, Complex.conj_ofNat]
    rw [conjE_mul, conjE_conjE, this, ← mul_assoc, Units.mul_inv, one_mul]
  have h1 (u : mixedSpace K) : F g u * chi (u * x) = H (two.1 * conjE u) := by
    have : T (u * x) = T (two.1 * conjE u * z) := by
      rw [← T_conjE, conjE_mul, show two.1 * conjE u * z =
        (two.1 * (two⁻¹).1) * (conjE u * conjE x) by simp only [z]; ring, Units.mul_inv, one_mul]
    simp only [H]
    rw [chi, chi, this]
    rfl
  rw [F_apply, integral_congr_ae (Eventually.of_forall h1),
    (preserving_conjE (K := K)).integral_comp conjE.toHomeomorph.measurableEmbedding
      (fun u => H (two.1 * u)), integral_mulE, norm_two, integral_mu]
  have h2 : ∫ v, H (euclidean.toMixed K v) = 2 ^ r₂ K * 𝓕 (𝓕 (ψ : _ → ℂ)) ((euclidean.toMixed K).symm x) := by
    rw [← hz, fourier_eq_integral, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only [H, ContinuousLinearEquiv.symm_apply_apply, SchwartzMap.fourier_coe]
    ring
  have h3 : 𝓕 (𝓕 (ψ : _ → ℂ)) ((euclidean.toMixed K).symm x) = g (-x) := by
    have h := congrFun (ψ.continuous.fourierInv_fourier_eq ψ.integrable (𝓕 ψ).integrable)
      (-(euclidean.toMixed K).symm x)
    rw [Real.fourierInv_eq_fourier_neg, neg_neg] at h
    rw [h]
    change g (euclidean.toMixed K _) = _
    rw [map_neg, ContinuousLinearEquiv.apply_symm_apply]
  rw [h2, h3]
  have h4 : ((((4 : ℝ) ^ r₂ K)⁻¹ : ℝ) : ℂ) * (2 ^ r₂ K * 2 ^ r₂ K) = 1 := by
    rw [← mul_pow]; push_cast; norm_num
  linear_combination g (-x) * h4

end Arche.Lessons.TateThesis.Infinite

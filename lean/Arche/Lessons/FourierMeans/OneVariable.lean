import Arche.Lessons.FourierMeans.Shared
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# The Fourier transform in some of the variables

Auxiliary file for `Transform.lean`. Let `A : T → E` be a linear isometry. The transform of `f : E → ℂ`
in the variables of `A` is
`K c A f (ξ) = ∫_T e^(2πi c ⟨At, ξ⟩) f(ξ - A Aᵀ ξ + A t) dt`.
With `c = -1` and `T = ℝ`, `A t = t e_j` this is the transform `F_j` in the variable `x_j` with the other
variables fixed; with `c = 1` it is the inverse `G_j`; and with `A` the identity it is the transform in all
variables. The two rules (derivatives and multiplication by coordinates) and the argument that the result is
a Schwartz function are the same in all these cases, and so they are proved once.
-/

open MeasureTheory Complex
open scoped SchwartzMap FourierTransform RealInnerProductSpace Real

namespace Arche.Lessons.FourierMeans.OneVariable
noncomputable section
set_option linter.unusedSectionVars false

variable {E T U : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]

/-- The coordinates of a point in the variables of `A`. -/
def R (A : T →ₗᵢ[ℝ] E) : E →L[ℝ] T := A.toContinuousLinearMap.adjoint

/-- The point with these coordinates replaced by zero. -/
def Pr (A : T →ₗᵢ[ℝ] E) : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - A.toContinuousLinearMap ∘L R A

lemma inner_R (A : T →ₗᵢ[ℝ] E) (t : T) (ξ : E) : ⟪t, R A ξ⟫ = ⟪A t, ξ⟫ :=
  ContinuousLinearMap.adjoint_inner_right _ _ _

lemma Pr_apply (A : T →ₗᵢ[ℝ] E) (ξ : E) : Pr A ξ = ξ - A (R A ξ) := rfl

@[simp] lemma R_A (A : T →ₗᵢ[ℝ] E) (t : T) : R A (A t) = t :=
  ext_inner_left ℝ fun s => by rw [inner_R, A.inner_map_map]

@[simp] lemma R_Pr (A : T →ₗᵢ[ℝ] E) (ξ : E) : R A (Pr A ξ) = 0 := by
  rw [Pr_apply, map_sub, R_A, sub_self]

lemma R_pt (A : T →ₗᵢ[ℝ] E) (ξ : E) (t : T) : R A (Pr A ξ + A t) = t := by
  rw [map_add, R_Pr, R_A, zero_add]

lemma Pr_pt (A : T →ₗᵢ[ℝ] E) (ξ : E) (t : T) : Pr A (Pr A ξ + A t) = Pr A ξ := by
  rw [Pr_apply, R_pt, add_sub_cancel_right]

lemma norm_R_le (A : T →ₗᵢ[ℝ] E) (ξ : E) : ‖R A ξ‖ ≤ ‖ξ‖ := by
  have h : ‖R A ξ‖ * ‖R A ξ‖ ≤ ‖R A ξ‖ * ‖ξ‖ := by
    rw [← real_inner_self_eq_norm_mul_norm, inner_R, ← A.norm_map (R A ξ)]
    exact real_inner_le_norm _ _
  rcases (norm_nonneg (R A ξ)).eq_or_lt with h0 | h0
  · rw [← h0]; exact norm_nonneg _
  · exact le_of_mul_le_mul_left h h0

lemma norm_le_pt (A : T →ₗᵢ[ℝ] E) (ξ : E) (t : T) : ‖t‖ ≤ ‖Pr A ξ + A t‖ := by
  conv_lhs => rw [← R_pt A ξ t]
  exact norm_R_le _ _

/-- A coordinate direction is one of the variables of `A`, or is orthogonal to all of them. -/
def Adapted {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (A : T →ₗᵢ[ℝ] E) : Prop :=
  ∀ i, (∃ s, A s = b i) ∨ R A (b i) = 0

/-- The factor `e^(2πi c ⟨At, ξ⟩)`. -/
def ker (c : ℝ) (A : T →ₗᵢ[ℝ] E) (ξ : E) (t : T) : ℂ := cexp ((2 * π * c * ⟪t, R A ξ⟫ : ℝ) * I)

lemma norm_ker (c : ℝ) (A : T →ₗᵢ[ℝ] E) (ξ : E) (t : T) : ‖ker c A ξ t‖ = 1 := norm_exp_ofReal_mul_I _

lemma ker_cont (c : ℝ) (A : T →ₗᵢ[ℝ] E) (ξ : E) : Continuous (ker c A ξ) := by unfold ker; fun_prop

lemma pt_cont (A : T →ₗᵢ[ℝ] E) (ξ : E) : Continuous fun t => Pr A ξ + A t :=
  continuous_const.add A.continuous

/-- `(1 + ‖t‖)^(-k)`. -/
def w (k : ℕ) (t : T) : ℝ := ((1 + ‖t‖) ^ k)⁻¹

section Decay
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A Schwartz function is at most a constant times `(1 + ‖t‖)^(-k)` on the slice, uniformly in the other
variables. -/
lemma decay (A : T →ₗᵢ[ℝ] E) (f : 𝓢(E, G)) (k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ ξ t, ‖f (Pr A ξ + A t)‖ ≤ C * w k t := by
  refine ⟨2 ^ k * (Finset.Iic (k, 0)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) f, by positivity,
    fun ξ t => ?_⟩
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k, 0)) le_rfl le_rfl f (Pr A ξ + A t)
  rw [norm_iteratedFDeriv_zero] at h
  rw [w, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  refine le_trans ?_ h
  gcongr
  exact norm_le_pt A ξ t

variable [MeasurableSpace T] [BorelSpace T]

lemma w_integrable {k : ℕ} (hk : Module.finrank ℝ T < k) : Integrable (w k : T → ℝ) := by
  refine (integrable_one_add_norm (μ := (volume : Measure T)) (r := k) (by exact_mod_cast hk)).congr
    (ae_of_all _ fun t => ?_)
  simp only [w]
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast]

/-- The slices of a Schwartz function are integrable. -/
lemma slice_integrable (A : T →ₗᵢ[ℝ] E) (f : 𝓢(E, G)) (ξ : E) :
    Integrable fun t => f (Pr A ξ + A t) := by
  obtain ⟨C, -, hC⟩ := decay A f (Module.finrank ℝ T + 1)
  exact ((w_integrable (Nat.lt_succ_self _)).const_mul C).mono'
    (f.continuous.comp (pt_cont A ξ)).aestronglyMeasurable (ae_of_all _ fun t => hC ξ t)

end Decay

variable [MeasurableSpace T] [BorelSpace T] [MeasurableSpace U] [BorelSpace U]

/-- The transform in the variables of `A`. -/
def K (c : ℝ) (A : T →ₗᵢ[ℝ] E) (f : E → ℂ) (ξ : E) : ℂ := ∫ t, ker c A ξ t * f (Pr A ξ + A t)

lemma integrand_integrable (c : ℝ) (A : T →ₗᵢ[ℝ] E) (f : 𝓢(E, ℂ)) (ξ η : E) :
    Integrable fun t => ker c A ξ t * f (Pr A η + A t) :=
  (slice_integrable A f η).bdd_mul (c := 1) (ker_cont c A ξ).aestronglyMeasurable
    (ae_of_all _ fun t => (norm_ker c A ξ t).le)

lemma K_const_mul (c : ℝ) (A : T →ₗᵢ[ℝ] E) (a : ℂ) (f : E → ℂ) (ξ : E) :
    K c A (fun x => a * f x) ξ = a * K c A f ξ := by
  rw [K, K, ← integral_const_mul]
  congr 1; funext t; ring

lemma K_add (c : ℝ) (A : T →ₗᵢ[ℝ] E) (f g : 𝓢(E, ℂ)) (ξ : E) :
    K c A (f + g : 𝓢(E, ℂ)) ξ = K c A f ξ + K c A g ξ := by
  rw [K, K, K, ← integral_add (integrand_integrable c A f ξ ξ) (integrand_integrable c A g ξ ξ)]
  congr 1; funext t; rw [add_apply]; ring

lemma K_bdd (c : ℝ) (A : T →ₗᵢ[ℝ] E) (f : 𝓢(E, ℂ)) : ∃ C, ∀ ξ, ‖K c A f ξ‖ ≤ C := by
  obtain ⟨C, -, hC⟩ := decay A f (Module.finrank ℝ T + 1)
  refine ⟨_, fun ξ => norm_integral_le_of_norm_le
    ((w_integrable (Nat.lt_succ_self _)).const_mul C) (ae_of_all _ fun t => ?_)⟩
  rw [norm_mul, norm_ker, one_mul]
  exact hC ξ t

/-! ### Differentiation under the integral -/

/-- The derivative of the integrand with respect to `ξ`. -/
def dint (c : ℝ) (A : T →ₗᵢ[ℝ] E) (f : 𝓢(E, ℂ)) (ξ : E) (t : T) : E →L[ℝ] ℂ :=
  ker c A ξ t • ((fderiv ℝ f (Pr A ξ + A t)).comp (Pr A) +
    ((2 * π * c * I : ℂ) * f (Pr A ξ + A t)) • (ofRealCLM.comp ((innerSL ℝ t).comp (R A))))

lemma dint_apply (c : ℝ) (A : T →ₗᵢ[ℝ] E) (f : 𝓢(E, ℂ)) (ξ : E) (t : T) (v : E) :
    dint c A f ξ t v = ker c A ξ t * (fderiv ℝ f (Pr A ξ + A t) (Pr A v) +
      2 * π * c * I * f (Pr A ξ + A t) * (⟪t, R A v⟫ : ℝ)) := by
  simp [dint, innerSL_apply_apply ℝ]; ring

lemma dint_hasFDerivAt (c : ℝ) (A : T →ₗᵢ[ℝ] E) (f : 𝓢(E, ℂ)) (ξ : E) (t : T) :
    HasFDerivAt (fun η => ker c A η t * f (Pr A η + A t)) (dint c A f ξ t) ξ := by
  have h1 : HasFDerivAt (fun η : E => ((2 * π * c * ⟪t, R A η⟫ : ℝ) : ℂ) * I)
      ((2 * π * c * I : ℂ) • ofRealCLM.comp ((innerSL ℝ t).comp (R A))) ξ := by
    have := (((2 * π * c * I : ℂ) • ofRealCLM.comp ((innerSL ℝ t).comp (R A)) : E →L[ℝ] ℂ)).hasFDerivAt
      (x := ξ)
    refine this.congr_of_eventuallyEq (.of_forall fun η => ?_)
    simp [innerSL_apply_apply ℝ]; ring
  have h2 : HasFDerivAt (fun η => f (Pr A η + A t)) ((fderiv ℝ f (Pr A ξ + A t)).comp (Pr A)) ξ :=
    (f.hasFDerivAt _).comp ξ ((Pr A).hasFDerivAt.add_const _)
  refine (h1.cexp.mul h2).congr_fderiv ?_
  ext v
  simp [dint_apply, ker, innerSL_apply_apply ℝ]; ring

lemma dint_cont (c : ℝ) (A : T →ₗᵢ[ℝ] E) (f : 𝓢(E, ℂ)) (ξ : E) : Continuous (dint c A f ξ) := by
  have h1 : Continuous fun t => fderiv ℝ f (Pr A ξ + A t) :=
    (SchwartzMap.fderivCLM ℝ E ℂ f).continuous.comp (pt_cont A ξ)
  have h2 : Continuous fun t => f (Pr A ξ + A t) := f.continuous.comp (pt_cont A ξ)
  have h3 := ker_cont c A ξ
  unfold dint
  fun_prop

lemma dint_bound (c : ℝ) (A : T →ₗᵢ[ℝ] E) (f : 𝓢(E, ℂ)) :
    ∃ C, ∀ ξ t, ‖dint c A f ξ t‖ ≤ C * w (Module.finrank ℝ T + 1) t := by
  set k := Module.finrank ℝ T + 1
  obtain ⟨C₁, h1, hC₁⟩ := decay A (SchwartzMap.fderivCLM ℝ E ℂ f) k
  obtain ⟨C₂, h2, hC₂⟩ := decay A f (k + 1)
  refine ⟨C₁ * ‖Pr A‖ + 2 * π * |c| * C₂ * ‖R A‖, fun ξ t => ?_⟩
  have w0 : 0 ≤ w k t := by unfold w; positivity
  have tw : ‖t‖ * w (k + 1) t ≤ w k t := by
    unfold w
    rw [pow_succ, mul_inv, mul_left_comm]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    linarith
  rw [dint, norm_smul, norm_ker, one_mul]
  refine (norm_add_le _ _).trans ?_
  have n1 : ‖(fderiv ℝ f (Pr A ξ + A t)).comp (Pr A)‖ ≤ C₁ * w k t * ‖Pr A‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (hC₁ ξ t) (norm_nonneg _))
  have n3 : ‖ofRealCLM.comp ((innerSL ℝ t).comp (R A))‖ ≤ ‖t‖ * ‖R A‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply ℝ, ofRealCLM_apply, norm_real]
    calc _ ≤ ‖t‖ * ‖R A v‖ := norm_inner_le_norm _ _
      _ ≤ ‖t‖ * (‖R A‖ * ‖v‖) := by gcongr; exact (R A).le_opNorm v
      _ = _ := by ring
  have n2 : ‖(2 * π * c * I : ℂ) * f (Pr A ξ + A t)‖ ≤ 2 * π * |c| * (C₂ * w (k + 1) t) := by
    rw [norm_mul]
    have : ‖(2 * π * c * I : ℂ)‖ = 2 * π * |c| := by simp [abs_of_pos Real.pi_pos]
    rw [this]
    gcongr
    exact hC₂ ξ t
  calc _ ≤ C₁ * w k t * ‖Pr A‖ + 2 * π * |c| * (C₂ * w (k + 1) t) * (‖t‖ * ‖R A‖) := by
        refine add_le_add n1 ?_
        rw [norm_smul]
        exact mul_le_mul n2 n3 (norm_nonneg _) ((norm_nonneg _).trans n2)
    _ = C₁ * ‖Pr A‖ * w k t + 2 * π * |c| * C₂ * ‖R A‖ * (‖t‖ * w (k + 1) t) := by ring
    _ ≤ C₁ * ‖Pr A‖ * w k t + 2 * π * |c| * C₂ * ‖R A‖ * w k t := by gcongr
    _ = _ := by ring

lemma dint_integrable (c : ℝ) (A : T →ₗᵢ[ℝ] E) (f : 𝓢(E, ℂ)) (ξ : E) : Integrable (dint c A f ξ) := by
  obtain ⟨C, hC⟩ := dint_bound c A f
  exact ((w_integrable (Nat.lt_succ_self _)).const_mul C).mono' (dint_cont c A f ξ).aestronglyMeasurable
    (ae_of_all _ (hC ξ))

lemma K_hasFDerivAt (c : ℝ) (A : T →ₗᵢ[ℝ] E) (f : 𝓢(E, ℂ)) (ξ : E) :
    HasFDerivAt (K c A f) (∫ t, dint c A f ξ t) ξ := by
  obtain ⟨C, hC⟩ := dint_bound c A f
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le Filter.univ_mem
    (.of_forall fun η => (integrand_integrable c A f η η).aestronglyMeasurable)
    (integrand_integrable c A f ξ ξ) (dint_cont c A f ξ).aestronglyMeasurable
    (ae_of_all _ fun t η _ => hC η t) ((w_integrable (Nat.lt_succ_self _)).const_mul C)
    (ae_of_all _ fun t η _ => dint_hasFDerivAt c A f η t)

lemma K_fderiv (c : ℝ) (A : T →ₗᵢ[ℝ] E) (f : 𝓢(E, ℂ)) (ξ v : E) :
    fderiv ℝ (K c A f) ξ v = ∫ t, dint c A f ξ t v := by
  rw [(K_hasFDerivAt c A f ξ).fderiv, ContinuousLinearMap.integral_apply (dint_integrable c A f ξ)]

/-! ### The rules -/

/-- `∂_v f` as a Schwartz function. -/
def pd (v : E) (f : 𝓢(E, ℂ)) : 𝓢(E, ℂ) := LineDeriv.lineDerivOp v f

lemma pd_apply (v : E) (f : 𝓢(E, ℂ)) (x : E) : pd v f x = fderiv ℝ f x v :=
  SchwartzMap.lineDerivOp_apply_eq_fderiv v f x

/-- `a ⟨v, x⟩ f(x)` as a Schwartz function. -/
def mc (a : ℂ) (v : E) (f : 𝓢(E, ℂ)) : 𝓢(E, ℂ) :=
  a • SchwartzMap.smulLeftCLM ℂ (fun x : E => ((⟪v, x⟫ : ℝ) : ℂ)) f

lemma mc_apply (a : ℂ) (v : E) (f : 𝓢(E, ℂ)) (x : E) : mc a v f x = a * (((⟪v, x⟫ : ℝ) : ℂ) * f x) := by
  have : (fun x : E => ((⟪v, x⟫ : ℝ) : ℂ)).HasTemperateGrowth :=
    (ofRealCLM.comp (innerSL ℝ v)).hasTemperateGrowth
  rw [mc, smul_apply, SchwartzMap.smulLeftCLM_apply_apply this, smul_eq_mul, smul_eq_mul]

variable {c : ℝ} {A : T →ₗᵢ[ℝ] E}

/-- In a direction orthogonal to `A` the transform commutes with the derivative. -/
lemma deriv_out {v : E} (hv : R A v = 0) (f : 𝓢(E, ℂ)) (ξ : E) :
    fderiv ℝ (K c A f) ξ v = K c A (pd v f) ξ := by
  rw [K_fderiv, K]
  congr 1; funext t
  have e : Pr A v = v := by rw [Pr_apply, hv, map_zero, sub_zero]
  rw [dint_apply, hv, e, inner_zero_right, ofReal_zero, mul_zero, add_zero, pd_apply]

/-- In a direction of `A` the derivative of the transform is the transform of `2πi c x_v f`. -/
lemma deriv_in (s : T) (f : 𝓢(E, ℂ)) (ξ : E) :
    fderiv ℝ (K c A f) ξ (A s) = K c A (mc (2 * π * c * I) (A s) f) ξ := by
  rw [K_fderiv, K]
  congr 1; funext t
  have : ⟪A s, Pr A ξ + A t⟫ = ⟪t, s⟫ := by rw [← inner_R, R_pt, real_inner_comm]
  have e : Pr A (A s) = 0 := by rw [Pr_apply, R_A, sub_self]
  rw [dint_apply, R_A, e, map_zero, zero_add, mc_apply, this]
  ring

lemma mul_out {v : E} (hv : R A v = 0) (f : 𝓢(E, ℂ)) (ξ : E) :
    ((⟪v, ξ⟫ : ℝ) : ℂ) * K c A f ξ = K c A (mc 1 v f) ξ := by
  have o (t : T) : ⟪v, A t⟫ = 0 := by rw [real_inner_comm, ← inner_R, hv, inner_zero_right]
  rw [K, K, ← integral_const_mul]
  congr 1; funext t
  rw [mc_apply, inner_add_right, o, Pr_apply, inner_sub_right, o]
  simp only [sub_zero, add_zero]; ring

/-- Integration by parts in a direction of `A`. -/
lemma mul_in (s : T) (f : 𝓢(E, ℂ)) (ξ : E) :
    K c A (pd (A s) f) ξ = -(2 * π * c * I * (⟪A s, ξ⟫ : ℝ)) * K c A f ξ := by
  have hv (t : T) : HasFDerivAt (fun t => f (Pr A ξ + A t))
      ((fderiv ℝ f (Pr A ξ + A t)).comp A.toContinuousLinearMap) t :=
    (f.hasFDerivAt _).comp t (A.toContinuousLinearMap.hasFDerivAt.const_add _)
  have hu (t : T) : HasFDerivAt (ker c A ξ)
      (ker c A ξ t • ((2 * π * c * I : ℂ) • ofRealCLM.comp (innerSL ℝ (R A ξ)))) t := by
    refine HasFDerivAt.cexp ?_
    refine (((2 * π * c * I : ℂ) • ofRealCLM.comp (innerSL ℝ (R A ξ)) : T →L[ℝ] ℂ)).hasFDerivAt
      (x := t) |>.congr_of_eventuallyEq (.of_forall fun η => ?_)
    simp [innerSL_apply_apply ℝ, real_inner_comm]; ring
  have eu (t : T) : fderiv ℝ (ker c A ξ) t s = 2 * π * c * I * (⟪A s, ξ⟫ : ℝ) * ker c A ξ t := by
    rw [(hu t).fderiv, ← inner_R, real_inner_comm]
    simp [innerSL_apply_apply ℝ]; ring
  have ev (t : T) : fderiv ℝ (fun t => f (Pr A ξ + A t)) t s = pd (A s) f (Pr A ξ + A t) := by
    rw [(hv t).fderiv, pd_apply]; rfl
  have i0 := integrand_integrable c A f ξ ξ
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure T)) (v := s)
    (f := ker c A ξ) (g := fun t => f (Pr A ξ + A t))
    (by simp_rw [eu, mul_assoc]; simpa only [mul_assoc] using i0.const_mul (2 * π * c * I * (⟪A s, ξ⟫ : ℝ)))
    (by simp_rw [ev]; exact integrand_integrable c A _ ξ ξ) i0
    (fun t _ => (hu t).differentiableAt) (fun t _ => (hv t).differentiableAt)
  simp_rw [ev, eu] at h
  rw [K, h, K, ← integral_const_mul, ← integral_neg]
  congr 1; funext t; ring

/-- The transforms of Schwartz functions form a closed family: every derivative and every product with a
coordinate is again the transform of a Schwartz function, and each of them is bounded. -/
lemma family {ι : Type*} [Fintype ι] {b : OrthonormalBasis ι ℝ E} (hc : c ≠ 0) (hA : Adapted b A) :
    ClosedFamily b {h | ∃ f : 𝓢(E, ℂ), h = K c A f} where
  bdd := by rintro _ ⟨f, rfl⟩; exact K_bdd c A f
  diff := by rintro _ ⟨f, rfl⟩ ξ; exact (K_hasFDerivAt c A f ξ).differentiableAt
  deriv := by
    rintro _ ⟨f, rfl⟩ i
    rcases hA i with ⟨s, hs⟩ | h
    · exact ⟨_, funext fun ξ => by rw [← hs]; exact deriv_in s f ξ⟩
    · exact ⟨_, funext fun ξ => deriv_out h f ξ⟩
  mul := by
    rintro _ ⟨f, rfl⟩ i
    rcases hA i with ⟨s, hs⟩ | h
    · have c0 : (2 * π * c * I : ℂ) ≠ 0 := by simp [hc, Real.pi_ne_zero]
      refine ⟨(-(2 * π * c * I : ℂ)⁻¹) • pd (A s) f, funext fun ξ => ?_⟩
      have e : ⇑((-(2 * π * c * I : ℂ)⁻¹) • pd (A s) f) =
          fun x => -(2 * π * c * I : ℂ)⁻¹ * pd (A s) f x := by funext x; simp
      rw [e, K_const_mul, mul_in, ← hs]
      field_simp
    · exact ⟨_, funext fun ξ => mul_out h f ξ⟩

theorem K_schwartz {ι : Type*} [Fintype ι] {b : OrthonormalBasis ι ℝ E} (hc : c ≠ 0) (hA : Adapted b A)
    (f : 𝓢(E, ℂ)) : ∃ g : 𝓢(E, ℂ), ⇑g = K c A f :=
  (family hc hA).schwartz ⟨f, rfl⟩

end
end Arche.Lessons.FourierMeans.OneVariable

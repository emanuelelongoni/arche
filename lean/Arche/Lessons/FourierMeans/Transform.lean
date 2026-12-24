import Arche.Lessons.FourierMeans.Variables
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space

/-!
# The Fourier transform in several variables

The transform is `𝓕 f (ξ) = ∫ e^(-2πi ⟨x, ξ⟩) f(x) dx`, see `fourier_def`. Only its definition is taken from
Mathlib, not the theorems about it in dimension `n`. The theorems of inversion and of Plancherel are used on
the line only, in `Variables.lean`.
-/

open MeasureTheory Complex ComplexConjugate Filter Topology
open scoped SchwartzMap FourierTransform RealInnerProductSpace Real ENNReal

namespace Arche.Lessons.FourierMeans.Transform
noncomputable section

open OneVariable Variables

variable {n : ℕ}

lemma fourier_def (f : Sp n → ℂ) (ξ : Sp n) :
    𝓕 f ξ = ∫ x, cexp ((2 * π * (-1) * ⟪x, ξ⟫ : ℝ) * I) * f x := by
  rw [Real.fourier_eq']
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have e : -2 * π * ⟪x, ξ⟫ = 2 * π * (-1) * ⟪x, ξ⟫ := by ring
  simp only [smul_eq_mul, e]

/-! ### Step 1: parts (a) and (e) -/

theorem fourier_le (f : Sp n → ℂ) (ξ : Sp n) : ‖𝓕 f ξ‖ ≤ ∫ x, ‖f x‖ := by
  rw [fourier_def]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp_rw [norm_mul, norm_exp_ofReal_mul_I, one_mul]

theorem fourier_cont {f : Sp n → ℂ} (hf : Integrable f) : Continuous (𝓕 f) := by
  rw [show 𝓕 f = fun ξ => _ from funext (fourier_def f)]
  refine continuous_of_dominated (bound := fun x => ‖f x‖) (fun ξ => ?_) (fun ξ => ?_) hf.norm ?_
  · exact (Continuous.aestronglyMeasurable (by fun_prop)).mul hf.aestronglyMeasurable
  · exact ae_of_all _ fun x => by rw [norm_mul, norm_exp_ofReal_mul_I, one_mul]
  · exact ae_of_all _ fun x => by fun_prop

/-- All variables at once. -/
abbrev Id : Sp n →ₗᵢ[ℝ] Sp n := LinearIsometry.id

lemma R_id (ξ : Sp n) : R Id ξ = ξ := ext_inner_left ℝ fun t => by rw [inner_R]; rfl

lemma K_id (f : Sp n → ℂ) (ξ : Sp n) : K (-1) Id f ξ = 𝓕 f ξ := by
  rw [fourier_def]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have p : Pr Id ξ + Id x = x := by rw [Pr_apply, R_id]; simp
  simp only [OneVariable.ker, R_id, p]

lemma id_adapted : Adapted (EuclideanSpace.basisFun (Fin n) ℝ) (Id : Sp n →ₗᵢ[ℝ] Sp n) :=
  fun _ => Or.inl ⟨_, rfl⟩

/-- `f̂` as a Schwartz function. -/
def hat (f : 𝓢(Sp n, ℂ)) : 𝓢(Sp n, ℂ) := (K_schwartz (c := -1) (by norm_num) id_adapted f).choose

lemma hat_coe (f : 𝓢(Sp n, ℂ)) : ⇑(hat f) = 𝓕 (f : Sp n → ℂ) :=
  (K_schwartz (c := -1) (by norm_num) id_adapted f).choose_spec.trans (funext (K_id f))

/-- The transform of `∂_j f` is `2πi ξ_j f̂(ξ)`. -/
theorem fourier_deriv (f : 𝓢(Sp n, ℂ)) (j : Fin n) (ξ : Sp n) :
    𝓕 (fun x => fderiv ℝ f x (e j)) ξ = 2 * π * I * ξ j * 𝓕 (f : Sp n → ℂ) ξ := by
  have h := mul_in (c := -1) (A := Id) (e j) f ξ
  rw [show ⇑(pd (Id (e j)) f) = fun x => fderiv ℝ f x (e j) from funext (pd_apply _ f), K_id, K_id] at h
  rw [h, show ⟪Id (e j), ξ⟫ = ξ j from inner_e j ξ]
  push_cast; ring

/-- The transform of `-2πi x_j f(x)` is `∂_j f̂`. -/
theorem deriv_fourier (f : 𝓢(Sp n, ℂ)) (j : Fin n) (ξ : Sp n) :
    𝓕 (fun x => -2 * π * I * x j * f x) ξ = fderiv ℝ (𝓕 (f : Sp n → ℂ)) ξ (e j) := by
  have h := deriv_in (c := -1) (A := Id) (e j) f ξ
  rw [show K (-1) Id f = 𝓕 (f : Sp n → ℂ) from funext (K_id f), K_id] at h
  rw [show fderiv ℝ (𝓕 (f : Sp n → ℂ)) ξ (e j) = _ from h]
  have eq : (fun x => -2 * π * I * x j * f x) = ⇑(mc (2 * π * (-1 : ℝ) * I) (Id (e j)) f) := by
    funext x
    rw [mc_apply, show ⟪Id (e j), x⟫ = x j from inner_e j x]
    push_cast; ring
  rw [eq]

theorem fourier_translate (f : Sp n → ℂ) (a ξ : Sp n) :
    𝓕 (fun x => f (x - a)) ξ = cexp (-2 * π * I * ⟪a, ξ⟫) * 𝓕 f ξ := by
  rw [fourier_def, fourier_def, ← integral_const_mul, ← integral_add_right_eq_self _ a]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [add_sub_cancel_right]
  rw [← mul_assoc, ← Complex.exp_add, inner_add_left]
  congr 2; push_cast; ring

theorem fourier_modulate (f : Sp n → ℂ) (a ξ : Sp n) :
    𝓕 (fun x => cexp (2 * π * I * ⟪a, x⟫) * f x) ξ = 𝓕 f (ξ - a) := by
  rw [fourier_def, fourier_def]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  rw [← mul_assoc, ← Complex.exp_add, inner_sub_right, real_inner_comm x a]
  congr 2; push_cast; ring

theorem fourier_dilate (f : Sp n → ℂ) {t : ℝ} (ht : 0 < t) (ξ : Sp n) :
    𝓕 (fun x => f (t⁻¹ • x)) ξ = t ^ n * 𝓕 f (t • ξ) := by
  have h := Measure.integral_comp_inv_smul volume
    (fun x : Sp n => cexp ((2 * π * (-1) * ⟪x, t • ξ⟫ : ℝ) * I) * f x) t
  rw [finrank_euclideanSpace, Fintype.card_fin, abs_of_pos (by positivity)] at h
  rw [fourier_def, fourier_def, ← ofReal_pow, ← Complex.real_smul, ← h]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have : ⟪t⁻¹ • x, t • ξ⟫ = ⟪x, ξ⟫ := by
    rw [real_inner_smul_left, real_inner_smul_right, inv_mul_cancel_left₀ ht.ne']
  simp only [this]

/-! ### Step 2 -/

lemma neg_ne : (-1 : ℝ) ≠ 0 := by norm_num

/-- `f̂ = F₁ F₂ ⋯ F_n f`. -/
theorem hat_eq (f : 𝓢(Sp n, ℂ)) : hat f = iter neg_ne (List.finRange n) f := by
  ext ξ
  rw [hat_coe, fourier_def, all_variables neg_ne (List.nodup_finRange n) (List.mem_finRange)]

/-! ### Step 3: parts (b) and (c) -/

/-- `G_n ⋯ G_1`. -/
def inv (f : 𝓢(Sp n, ℂ)) : 𝓢(Sp n, ℂ) := iter one_ne_zero (List.finRange n).reverse f

lemma inv_apply (f : 𝓢(Sp n, ℂ)) (x : Sp n) : inv f x = ∫ ξ, f ξ * cexp (2 * π * I * ⟪x, ξ⟫) := by
  rw [inv, all_variables one_ne_zero (List.nodup_reverse.mpr (List.nodup_finRange n)) (by simp)]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  simp only [real_inner_comm x ξ]
  rw [mul_comm]
  congr 2; push_cast; ring

lemma cancel_one (l : List (Fin n)) (f : 𝓢(Sp n, ℂ)) :
    iter one_ne_zero l.reverse (iter neg_ne l f) = f := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    have h : Kj one_ne_zero j (Kj neg_ne j (iter neg_ne l f)) = iter neg_ne l f := by
      ext ξ; rw [Kj_coe]; exact inv_one (axis j) (Kj_coe neg_ne j _) ξ
    rw [List.reverse_cons, iter, List.foldr_append]
    change iter one_ne_zero l.reverse (Kj one_ne_zero j (Kj neg_ne j (iter neg_ne l f))) = f
    rw [h, ih]

lemma cancel_two (l : List (Fin n)) (f : 𝓢(Sp n, ℂ)) :
    iter neg_ne l.reverse (iter one_ne_zero l f) = f := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    have h : Kj neg_ne j (Kj one_ne_zero j (iter one_ne_zero l f)) = iter one_ne_zero l f := by
      ext ξ; rw [Kj_coe]; exact inv_two (axis j) (Kj_coe one_ne_zero j _) ξ
    rw [List.reverse_cons, iter, List.foldr_append]
    change iter neg_ne l.reverse (Kj neg_ne j (Kj one_ne_zero j (iter one_ne_zero l f))) = f
    rw [h, ih]

lemma inv_hat (f : 𝓢(Sp n, ℂ)) : inv (hat f) = f := by rw [hat_eq, inv, cancel_one]

lemma hat_inv (f : 𝓢(Sp n, ℂ)) : hat (inv f) = f := by
  have := cancel_two (List.finRange n).reverse f
  rwa [List.reverse_reverse, ← hat_eq] at this

/-- Part (b), the inversion formula. -/
theorem inversion (f : 𝓢(Sp n, ℂ)) (x : Sp n) :
    f x = ∫ ξ, 𝓕 (f : Sp n → ℂ) ξ * cexp (2 * π * I * ⟪x, ξ⟫) := by
  conv_lhs => rw [← inv_hat f]
  rw [inv_apply, hat_coe]

/-- `∫ f̂ conj ĝ = ∫ f conj g` for Schwartz functions, one variable after the other. -/
theorem parseval (f g : 𝓢(Sp n, ℂ)) : ∫ x, hat f x * conj (hat g x) = ∫ x, f x * conj (g x) := by
  rw [hat_eq, hat_eq]
  induction List.finRange n with
  | nil => rfl
  | cons j l ih => exact (parseval_one (axis j) (Kj_coe neg_ne j _) (Kj_coe neg_ne j _)).trans ih

/-- The space `L²`. -/
abbrev L2 (n : ℕ) := Lp ℂ 2 (volume : Measure (Sp n))

/-- The Schwartz functions in `L²`. -/
def J : 𝓢(Sp n, ℂ) →ₗ[ℂ] L2 n := (SchwartzMap.toLpCLM ℂ ℂ 2 volume).toLinearMap

lemma J_coe (f : 𝓢(Sp n, ℂ)) : J f =ᵐ[volume] f := f.coeFn_toLp (by norm_num) volume

lemma J_dense : DenseRange (J : 𝓢(Sp n, ℂ) →ₗ[ℂ] L2 n) :=
  SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top

/-- The transform as a bijective linear map of the Schwartz space. -/
def hatE : 𝓢(Sp n, ℂ) ≃ₗ[ℂ] 𝓢(Sp n, ℂ) where
  toFun := hat
  invFun := inv
  left_inv := inv_hat
  right_inv := hat_inv
  map_add' f g := by
    ext ξ
    rw [add_apply, hat_coe, hat_coe, hat_coe, ← K_id, ← K_id, ← K_id, K_add]
  map_smul' a f := by
    ext ξ
    rw [RingHom.id_apply, smul_apply, hat_coe, hat_coe, ← K_id, ← K_id, smul_eq_mul, ← K_const_mul]
    rfl

lemma inner_eq (u v : L2 n) : inner ℂ v u = ∫ x, u x * conj (v x) := by
  rw [L2.inner_def]; rfl

lemma norm_hat (f : 𝓢(Sp n, ℂ)) : ‖J (hatE f)‖ = ‖J f‖ := by
  have key (g : 𝓢(Sp n, ℂ)) : inner ℂ (J g) (J g) = ∫ x, g x * conj (g x) := by
    rw [inner_eq]
    refine integral_congr_ae ?_
    filter_upwards [J_coe g] with x hx
    rw [hx]
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ), key, key]
  exact congrArg _ (congrArg _ (parseval f f))

/-- The extension of `f ↦ f̂` from the Schwartz functions to `L²`: an isometry that is onto, since its image
is closed and contains the Schwartz functions. -/
def F (n : ℕ) : L2 n ≃ₗᵢ[ℂ] L2 n := hatE.extendOfIsometry J J J_dense J_dense norm_hat

lemma F_J (f : 𝓢(Sp n, ℂ)) : F n (J f) = J (hat f) :=
  hatE.extendOfIsometry_eq J J J_dense J_dense norm_hat f

/-- Cutting off and smoothing: a function in `L¹ ∩ L²` is close to one Schwartz function in both norms. -/
lemma approx {f : Sp n → ℂ} (h1 : MemLp f 1) (h2 : MemLp f 2) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ g : 𝓢(Sp n, ℂ), eLpNorm (f - ⇑g) 1 ≤ ε ∧ eLpNorm (f - ⇑g) 2 ≤ ε := by
  have h20 : ε / 2 ≠ 0 := (ENNReal.half_pos hε).ne'
  -- outside of a large ball `f` is small in both norms
  obtain ⟨g₁, c₁, b₁, -, -⟩ := h1.exists_hasCompactSupport_eLpNorm_sub_le ENNReal.one_ne_top h20
  obtain ⟨g₂, c₂, b₂, -, -⟩ := h2.exists_hasCompactSupport_eLpNorm_sub_le ENNReal.ofNat_ne_top h20
  obtain ⟨r, hr⟩ := (c₁.isCompact.union c₂.isCompact).isBounded.subset_closedBall (0 : Sp n)
  let ρ := max r 1
  have ρ0 : 0 < ρ := lt_max_of_lt_right one_pos
  let χ : ContDiffBump (0 : Sp n) := ⟨ρ, 2 * ρ, ρ0, by linarith⟩
  have χ01 (x : Sp n) : 0 ≤ χ x ∧ χ x ≤ 1 := ⟨χ.nonneg, χ.le_one⟩
  -- the part that is cut off
  have cut {p : ℝ≥0∞} {g : Sp n → ℂ} (hg : ∀ x, r < ‖x‖ → g x = 0) (hf : MemLp f p)
      (b : eLpNorm (f - g) p ≤ ε / 2) : eLpNorm (fun x => (1 - χ x : ℝ) * f x) p ≤ ε / 2 := by
    refine le_trans (eLpNorm_mono_ae ?_ (ae_of_all _ fun x => ?_)) b
    · exact (Continuous.aestronglyMeasurable (by fun_prop)).mul hf.aestronglyMeasurable
    · rw [norm_mul, norm_real, Real.norm_of_nonneg (by linarith [(χ01 x).2])]
      by_cases hx : ‖x‖ ≤ ρ
      · rw [χ.one_of_mem_closedBall (by simpa using hx)]; simp
      · rw [Pi.sub_apply, hg x ((le_max_left _ _).trans_lt (not_le.mp hx)), sub_zero]
        exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [(χ01 x).1])
  have out {g : Sp n → ℂ} (hg : tsupport g ⊆ Metric.closedBall 0 r) (x : Sp n) (hx : r < ‖x‖) : g x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hx.not_ge (by simpa using hg h)
  have e1 := cut (out (Set.subset_union_left.trans hr)) h1 b₁
  have e2 := cut (out (Set.subset_union_right.trans hr)) h2 b₂
  -- a Schwartz function near `f` in `L²`; on a bounded set it is near in `L¹` too
  let B := Metric.closedBall (0 : Sp n) (2 * ρ)
  let V : ℝ≥0∞ := max 1 (volume B ^ (1 / 2 : ℝ))
  have V1 : 1 ≤ V := le_max_left _ _
  have Vt : V ≠ ∞ := max_ne_top ENNReal.one_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) measure_closedBall_lt_top.ne)
  have δ0 : ε / 2 / V ≠ 0 := ENNReal.div_ne_zero.mpr ⟨h20, Vt⟩
  obtain ⟨_, ⟨u, rfl⟩, hu⟩ := EMetric.mem_closure_iff.mp (J_dense h2.toLp) _ δ0.bot_lt
  have hu2 : eLpNorm (f - ⇑u) 2 ≤ ε / 2 / V := by
    rw [Lp.edist_def] at hu
    exact (eLpNorm_congr_ae (h2.coeFn_toLp.symm.sub (J_coe u).symm)).trans_le hu.le
  have χt : (fun x => ((χ x : ℝ) : ℂ)).HasTemperateGrowth := by
    have := (χ.hasCompactSupport.comp_left (g := Complex.ofReal) (by simp)).toSchwartzMap
      (ofRealCLM.contDiff.comp χ.contDiff) |>.hasTemperateGrowth
    exact this
  let g : 𝓢(Sp n, ℂ) := SchwartzMap.smulLeftCLM ℂ (fun x => ((χ x : ℝ) : ℂ)) u
  have g_apply (x : Sp n) : g x = (χ x : ℂ) * u x := by
    rw [SchwartzMap.smulLeftCLM_apply_apply χt, smul_eq_mul]
  let d (x : Sp n) : ℂ := (χ x : ℂ) * (f x - u x)
  have dm : AEStronglyMeasurable d volume :=
    (Continuous.aestronglyMeasurable (by fun_prop)).mul
      (h1.aestronglyMeasurable.sub u.continuous.aestronglyMeasurable)
  have d2 : eLpNorm d 2 ≤ ε / 2 / V := by
    refine le_trans (eLpNorm_mono_ae dm (ae_of_all _ fun x => ?_)) hu2
    rw [norm_mul, norm_real, Real.norm_of_nonneg (χ01 x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (χ01 x).2
  have d2' : eLpNorm d 2 ≤ ε / 2 := d2.trans (ENNReal.div_le_of_le_mul (le_mul_of_one_le_right' V1))
  have d1 : eLpNorm d 1 ≤ ε / 2 := by
    have r1 : eLpNorm d 1 = eLpNorm d 1 (volume.restrict B) := by
      refine (eLpNorm_restrict_eq_of_support_subset dm fun x hx => ?_).symm
      by_contra h
      refine hx ?_
      have : χ x = 0 := χ.zero_of_le_dist (by simpa [B] using (not_le.mp (by simpa [B] using h)).le)
      simp [d, this]
    rw [r1]
    refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) (by norm_num) dm.restrict).trans ?_
    have ex : (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) = (1 / 2 : ℝ) := by norm_num
    rw [ex, Measure.restrict_apply_univ]
    calc _ ≤ ε / 2 / V * V := mul_le_mul' ((eLpNorm_restrict_le _ _ _ _).trans d2) (le_max_right _ _)
      _ = ε / 2 := ENNReal.div_mul_cancel (one_pos.trans_le V1).ne' Vt
  have split : f - ⇑g = (fun x => (1 - χ x : ℝ) * f x) + d := by
    funext x; simp only [Pi.sub_apply, Pi.add_apply, g_apply, d]; push_cast; ring
  refine ⟨g, ?_, ?_⟩ <;> rw [split, ← ENNReal.add_halves ε]
  · exact (eLpNorm_add_le le_rfl).trans (add_le_add e1 d1)
  · exact (eLpNorm_add_le (by norm_num)).trans (add_le_add e2 d2')

/-- `F f = f̂` for `f ∈ L¹ ∩ L²`. -/
theorem F_eq {f : Sp n → ℂ} (h1 : Integrable f) (h2 : MemLp f 2) : F n h2.toLp =ᵐ[volume] 𝓕 f := by
  choose g g1 g2 using fun j : ℕ => approx (memLp_one_iff_integrable.mpr h1) h2
    (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top j))
  have small {a : ℕ → ℝ≥0∞} (h : ∀ j : ℕ, a j ≤ (j : ℝ≥0∞)⁻¹) : Tendsto a atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ENNReal.tendsto_inv_nat_nhds_zero
      (fun _ => zero_le) h
  -- the transforms converge at each point
  have pt (ξ : Sp n) : Tendsto (fun j => hat (g j) ξ) atTop (𝓝 (𝓕 f ξ)) := by
    rw [tendsto_iff_edist_tendsto_0]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (small g1) (fun _ => zero_le)
      fun j => ?_
    have s : 𝓕 f ξ - hat (g j) ξ = 𝓕 (f - ⇑(g j)) ξ := by
      have i {h : Sp n → ℂ} (hh : Integrable h) :
          Integrable fun x => cexp ((2 * π * (-1) * ⟪x, ξ⟫ : ℝ) * I) * h x :=
        hh.bdd_mul (c := 1) (Continuous.aestronglyMeasurable (by fun_prop))
          (ae_of_all _ fun x => (norm_exp_ofReal_mul_I _).le)
      rw [hat_coe, fourier_def, fourier_def, fourier_def, ← integral_sub (i h1) (i (g j).integrable)]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [Pi.sub_apply]; ring
    rw [edist_comm, eDist_eq_eNorm_sub, s, fourier_def]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (le_trans (le_of_eq ?_)
      lintegral_eNorm_le_eLpNorm_one)
    refine lintegral_congr fun x => ?_
    rw [eNorm_mul, ← ofReal_norm (cexp _), norm_exp_ofReal_mul_I, ENNReal.ofReal_one, one_mul]
  -- and in `L²`
  have sq : Tendsto (fun j => F n (J (g j))) atTop (𝓝 (F n h2.toLp)) := by
    refine ((F n).continuous.tendsto _).comp ?_
    rw [tendsto_iff_edist_tendsto_0]
    refine small fun j => ?_
    rw [edist_comm, Lp.edist_def]
    exact (eLpNorm_congr_ae (h2.coeFn_toLp.sub (J_coe _))).trans_le (g2 j)
  simp_rw [F_J] at sq
  obtain ⟨k, hk, lim⟩ := (tendstoInMeasure_of_tendsto_Lp sq).exists_seq_tendsto_ae
  filter_upwards [lim, ae_all_iff.mpr fun j => J_coe (hat (g (k j)))] with ξ h3 h4
  exact tendsto_nhds_unique h3 (((pt ξ).comp hk.tendsto_atTop).congr fun j => (h4 j).symm)

/-! ### Step 4: part (d) -/

/-- `(K * f)(x) = ∫ K(x - y) f(y) dy`. -/
def conv (K f : Sp n → ℂ) (x : Sp n) : ℂ := ∫ y, K (x - y) * f y

lemma eLpNorm_sq {g : Sp n → ℂ} (hg : AEStronglyMeasurable g volume) :
    eLpNorm g 2 ^ 2 = ∫⁻ x, ‖g x‖ₑ ^ 2 := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hg, ← ENNReal.rpow_natCast,
    ← ENNReal.rpow_mul]
  norm_num

section Convolution
variable {K f : Sp n → ℂ}

lemma integrand_meas (hK : AEStronglyMeasurable K volume) (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (fun p : Sp n × Sp n => K (p.1 - p.2) * f p.2) (volume.prod volume) :=
  hf.convolution_integrand (ContinuousLinearMap.mul ℂ ℂ).flip hK

/-- The Cauchy–Schwarz inequality with the weight `|K(x - y)|`. -/
lemma cauchy_schwarz (hK : AEStronglyMeasurable K volume) (hf : AEStronglyMeasurable f volume) (x : Sp n) :
    (∫⁻ y, ‖K (x - y) * f y‖ₑ) ^ 2 ≤ eLpNorm K 1 * ∫⁻ y, ‖K (x - y)‖ₑ * ‖f y‖ₑ ^ 2 := by
  have mk : AEMeasurable (fun y => ‖K (x - y)‖ₑ) volume :=
    (hK.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_sub_left_of_right_invariant volume x)).eNorm
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
    (f := fun y => ‖K (x - y)‖ₑ ^ (1 / 2 : ℝ)) (g := fun y => ‖K (x - y)‖ₑ ^ (1 / 2 : ℝ) * ‖f y‖ₑ)
    (mk.pow_const _) ((mk.pow_const _).mul hf.eNorm)
  have hh (a : ℝ≥0∞) : a ^ (1 / 2 : ℝ) * a ^ (1 / 2 : ℝ) = a := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]; norm_num
  have h2 (a : ℝ≥0∞) : (a ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = a := by rw [← ENNReal.rpow_mul]; norm_num
  have e1 : ∫⁻ y, ((fun y => ‖K (x - y)‖ₑ ^ (1 / 2 : ℝ)) *
      fun y => ‖K (x - y)‖ₑ ^ (1 / 2 : ℝ) * ‖f y‖ₑ) y = ∫⁻ y, ‖K (x - y) * f y‖ₑ :=
    lintegral_congr fun y => by rw [Pi.mul_apply, ← mul_assoc, hh, eNorm_mul]
  have e2 : ∫⁻ y, (‖K (x - y)‖ₑ ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = eLpNorm K 1 := by
    simp_rw [h2]
    rw [lintegral_sub_left_eq_self (fun z => ‖K z‖ₑ), eLpNorm_one_eq_lintegral_eNorm hK]
  have e3 : ∫⁻ y, (‖K (x - y)‖ₑ ^ (1 / 2 : ℝ) * ‖f y‖ₑ) ^ (2 : ℝ) =
      ∫⁻ y, ‖K (x - y)‖ₑ * ‖f y‖ₑ ^ 2 :=
    lintegral_congr fun y => by
      rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, h2, ENNReal.rpow_two]
  rw [e1, e2, e3] at h
  calc _ ≤ _ := pow_le_pow_left h 2
    _ = _ := by
      rw [mul_pow, ← ENNReal.rpow_two, ← ENNReal.rpow_two, h2, h2]

/-- Integrate over `x`. -/
lemma square_bound (hK : AEStronglyMeasurable K volume) (hf : AEStronglyMeasurable f volume) :
    ∫⁻ x, (∫⁻ y, ‖K (x - y) * f y‖ₑ) ^ 2 ≤ (eLpNorm K 1 * eLpNorm f 2) ^ 2 := by
  have mk : AEMeasurable (fun p : Sp n × Sp n => ‖K (p.1 - p.2)‖ₑ * ‖f p.2‖ₑ ^ 2) (volume.prod volume) :=
    (hK.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_sub_of_right_invariant volume volume)).eNorm.mul (hf.comp_snd.eNorm.pow_const 2)
  have s1 : ∫⁻ x, (∫⁻ y, ‖K (x - y) * f y‖ₑ) ^ 2 ≤
      ∫⁻ x, eLpNorm K 1 * ∫⁻ y, ‖K (x - y)‖ₑ * ‖f y‖ₑ ^ 2 := lintegral_mono (cauchy_schwarz hK hf)
  have s2 : ∫⁻ x, eLpNorm K 1 * ∫⁻ y, ‖K (x - y)‖ₑ * ‖f y‖ₑ ^ 2 =
      eLpNorm K 1 * ∫⁻ x, ∫⁻ y, ‖K (x - y)‖ₑ * ‖f y‖ₑ ^ 2 :=
    lintegral_const_mul'' _ mk.lintegral_prod_right'
  have s3 : ∫⁻ x, ∫⁻ y, ‖K (x - y)‖ₑ * ‖f y‖ₑ ^ 2 = ∫⁻ y, ∫⁻ x, ‖K (x - y)‖ₑ * ‖f y‖ₑ ^ 2 :=
    lintegral_lintegral_swap mk
  have s4 (y : Sp n) : ∫⁻ x, ‖K (x - y)‖ₑ * ‖f y‖ₑ ^ 2 = eLpNorm K 1 * ‖f y‖ₑ ^ 2 := by
    have m : AEMeasurable (fun x => ‖K (x - y)‖ₑ) volume := (hK.comp_quasiMeasurePreserving
      (measurePreserving_sub_right volume y).quasiMeasurePreserving).eNorm
    rw [lintegral_mul_const'' _ m,
      lintegral_sub_right_eq_self (fun z => ‖K z‖ₑ), eLpNorm_one_eq_lintegral_eNorm hK]
  have s5 : ∫⁻ y, eLpNorm K 1 * ‖f y‖ₑ ^ 2 = eLpNorm K 1 * eLpNorm f 2 ^ 2 := by
    rw [lintegral_const_mul'' _ (hf.eNorm.pow_const 2), eLpNorm_sq hf]
  rw [s2, s3, lintegral_congr s4, s5] at s1
  refine s1.trans_eq ?_
  rw [mul_pow, pow_two (eLpNorm K 1 volume), mul_assoc]

/-- The convolution exists almost everywhere. -/
theorem conv_exists (hK : Integrable K) (hf : MemLp f 2) :
    ∀ᵐ x : Sp n, Integrable fun y => K (x - y) * f y := by
  have fin : ∫⁻ x, (∫⁻ y, ‖K (x - y) * f y‖ₑ) ^ 2 ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (square_bound hK.aestronglyMeasurable hf.aestronglyMeasurable)
    exact ENNReal.pow_ne_top (ENNReal.mul_ne_top (memLp_one_iff_integrable.mpr hK).eLpNorm_ne_top
      hf.eLpNorm_ne_top)
  have m := integrand_meas hK.aestronglyMeasurable hf.aestronglyMeasurable
  filter_upwards [ae_lt_top' (m.eNorm.lintegral_prod_right'.pow_const 2) fin, m.prodMk_left] with x hx mx
  refine ⟨mx, ?_⟩
  by_contra h
  rw [HasFiniteIntegral, not_lt, top_le_iff] at h
  rw [h] at hx
  simp at hx

lemma conv_meas (hK : AEStronglyMeasurable K volume) (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (conv K f) volume := (integrand_meas hK hf).integral_prod_right'

/-- `‖K * f‖₂ ≤ ‖K‖₁ ‖f‖₂`. -/
theorem conv_le (hK : AEStronglyMeasurable K volume) (hf : AEStronglyMeasurable f volume) :
    eLpNorm (conv K f) 2 ≤ eLpNorm K 1 * eLpNorm f 2 := by
  rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, eLpNorm_sq (conv_meas hK hf)]
  refine le_trans (lintegral_mono fun x => ?_) (square_bound hK hf)
  exact pow_le_pow_left (eNorm_integral_le_lintegral_eNorm _) 2

theorem conv_memLp (hK : Integrable K) (hf : MemLp f 2) : MemLp (conv K f) 2 :=
  (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr ((conv_le hK.1 hf.aestronglyMeasurable).trans_lt
    (ENNReal.mul_lt_top (memLp_one_iff_integrable.mpr hK).eLpNorm_lt_top hf.eLpNorm_lt_top))

/-- Fubini's theorem gives the transform of `K * f` for integrable `f`. -/
lemma fourier_conv (hK : Integrable K) (hf : Integrable f) (ξ : Sp n) :
    Integrable (conv K f) ∧ 𝓕 (conv K f) ξ = 𝓕 K ξ * 𝓕 f ξ := by
  have i : Integrable (fun p : Sp n × Sp n => K (p.1 - p.2) * f p.2) (volume.prod volume) :=
    hf.convolution_integrand (ContinuousLinearMap.mul ℂ ℂ).flip hK
  refine ⟨i.integral_prod_left, ?_⟩
  let k (x : Sp n) : ℂ := cexp ((2 * π * (-1) * ⟪x, ξ⟫ : ℝ) * I)
  have kc : Continuous k := by unfold k; fun_prop
  have i2 : Integrable (fun p : Sp n × Sp n => k p.1 * (K (p.1 - p.2) * f p.2)) (volume.prod volume) :=
    i.bdd_mul (c := 1) (kc.comp continuous_fst).aestronglyMeasurable
      (ae_of_all _ fun p => (norm_exp_ofReal_mul_I _).le)
  calc 𝓕 (conv K f) ξ = ∫ x, ∫ y, k x * (K (x - y) * f y) := by
        rw [fourier_def]
        exact integral_congr_ae (ae_of_all _ fun x => (integral_const_mul _ _).symm)
    _ = ∫ y, ∫ x, k x * (K (x - y) * f y) := integral_integral_swap i2
    _ = ∫ y, 𝓕 K ξ * (k y * f y) := by
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        simp only
        rw [fourier_def, ← integral_mul_const,
          ← integral_sub_right_eq_self (fun x => cexp ((2 * π * (-1) * ⟪x, ξ⟫ : ℝ) * I) * K x * (k y * f y)) y]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        have : k x = cexp ((2 * π * (-1) * ⟪x - y, ξ⟫ : ℝ) * I) * k y := by
          simp only [k]
          rw [← Complex.exp_add, inner_sub_left]
          congr 1; push_cast; ring
        simp only [this]; ring
    _ = _ := by rw [integral_const_mul, fourier_def f]

/-- The transform of `K * f` is `K̂ f̂`, first for Schwartz functions `f` and then by density. -/
theorem F_conv (hK : Integrable K) (hf : MemLp f 2) :
    F n (conv_memLp hK hf).toLp =ᵐ[volume] fun ξ => 𝓕 K ξ * F n hf.toLp ξ := by
  let D (ξ : Sp n) : ℂ := F n (conv_memLp hK hf).toLp ξ - 𝓕 K ξ * F n hf.toLp ξ
  have Fm (u : L2 n) : AEStronglyMeasurable (F n u) volume := Lp.aestronglyMeasurable _
  have Kc : AEStronglyMeasurable (𝓕 K) volume := (fourier_cont hK).aestronglyMeasurable
  have mD : AEStronglyMeasurable D volume := (Fm _).sub (Kc.mul (Fm _))
  have norm_F (u v : L2 n) : eLpNorm (⇑(F n u) - ⇑(F n v)) 2 = eLpNorm (⇑u - ⇑v) 2 := by
    rw [← Lp.edist_def, ← Lp.edist_def, (F n).isometry.edist_eq]
  let k := eLpNorm K 1
  have kt : k ≠ ∞ := (memLp_one_iff_integrable.mpr hK).eLpNorm_ne_top
  have key (ε : ℝ≥0∞) (hε : ε ≠ 0) : eLpNorm D 2 ≤ k * ε + k * ε := by
    obtain ⟨_, ⟨g, rfl⟩, hg⟩ := EMetric.mem_closure_iff.mp (J_dense hf.toLp) _ hε.bot_lt
    have g2 : MemLp g 2 := g.memLp 2 two_ne_zero volume
    have hd : eLpNorm (f - ⇑g) 2 ≤ ε := by
      rw [Lp.edist_def] at hg
      exact (eLpNorm_congr_ae (hf.coeFn_toLp.symm.sub (J_coe g).symm)).trans_le hg.le
    -- the formula for `g`
    have eg : F n (conv_memLp hK g2).toLp =ᵐ[volume] fun ξ => 𝓕 K ξ * F n (J g) ξ := by
      have ic := (fourier_conv hK g.integrable 0).1
      filter_upwards [F_eq ic (conv_memLp hK g2), J_coe (hat g)] with ξ h1 h2
      rw [h1, (fourier_conv hK g.integrable ξ).2, F_J, h2, hat_coe]
    have split : D =ᵐ[volume] (⇑(F n (conv_memLp hK hf).toLp) - ⇑(F n (conv_memLp hK g2).toLp)) +
        fun ξ => 𝓕 K ξ * (⇑(F n (J g)) - ⇑(F n hf.toLp)) ξ := by
      filter_upwards [eg] with ξ h
      simp only [D, Pi.add_apply, Pi.sub_apply, h]; ring
    rw [eLpNorm_congr_ae split]
    refine (eLpNorm_add_le (by norm_num)).trans (add_le_add ?_ ?_)
    · rw [norm_F]
      have e : ⇑(conv_memLp hK hf).toLp - ⇑(conv_memLp hK g2).toLp =ᵐ[volume] conv K (f - ⇑g) := by
        filter_upwards [(conv_memLp hK hf).coeFn_toLp, (conv_memLp hK g2).coeFn_toLp, conv_exists hK hf,
          conv_exists hK g2] with x h1 h2 i1 i2
        rw [Pi.sub_apply, h1, h2, conv, conv, conv, ← integral_sub i1 i2]
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        simp only [Pi.sub_apply]; ring
      rw [eLpNorm_congr_ae e]
      exact (conv_le hK.1 (hf.aestronglyMeasurable.sub g2.aestronglyMeasurable)).trans (mul_le_mul_right hd _)
    · have b : eLpNorm (fun ξ => 𝓕 K ξ * (⇑(F n (J g)) - ⇑(F n hf.toLp)) ξ) 2 ≤
          k * eLpNorm (⇑(F n (J g)) - ⇑(F n hf.toLp)) 2 := by
        have := eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (μ := volume) (c := k.toNNReal) (p := 2)
          (f := fun ξ => 𝓕 K ξ * (⇑(F n (J g)) - ⇑(F n hf.toLp)) ξ)
          (g := ⇑(F n (J g)) - ⇑(F n hf.toLp)) (Kc.mul ((Fm _).sub (Fm _))) (ae_of_all _ fun ξ => ?_)
        · rwa [ENNReal.smul_def, ENNReal.coe_toNNReal kt, smul_eq_mul] at this
        · rw [nnNorm_mul]
          refine mul_le_mul_left ?_ _
          rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal kt]
          have := ENNReal.ofReal_le_ofReal (fourier_le K ξ)
          rw [ofReal_norm, ofReal_integral_norm_eq_lintegral_eNorm hK] at this
          rwa [← eLpNorm_one_eq_lintegral_eNorm hK.1] at this
      refine b.trans (mul_le_mul_right ?_ _)
      rw [norm_F, ← eLpNorm_neg, neg_sub]
      exact (eLpNorm_congr_ae (hf.coeFn_toLp.sub (J_coe g))).trans_le hd
  have z : eLpNorm D 2 = 0 := by
    refine le_antisymm (ge_of_tendsto (x := 𝓝[>] (0 : ℝ≥0∞)) (f := fun ε => k * ε + k * ε) ?_ ?_) zero_le
    · have := ENNReal.Tendsto.const_mul (a := k) (show Tendsto (fun a : ℝ≥0∞ => a) (𝓝[>] 0) (𝓝 0) from
        nhdsWithin_le_nhds) (Or.inr kt)
      simpa using this.add this
    · filter_upwards [self_mem_nhdsWithin] with ε hε using key ε (ne_of_gt hε)
  filter_upwards [(eLpNorm_eq_zero_iff two_ne_zero).mp z] with ξ h
  exact sub_eq_zero.mp h

end Convolution

/-! ### The theorem -/

/-- ana.multipliers.transform.proof. The parts (a) to (e) of the statement, in dimension `n`. -/
theorem transform (n : ℕ) :
    -- (a)
    (∀ f : Sp n → ℂ, Integrable f → Continuous (𝓕 f) ∧ ∀ ξ, ‖𝓕 f ξ‖ ≤ ∫ x, ‖f x‖) ∧
    (∀ f : 𝓢(Sp n, ℂ), (∃ g : 𝓢(Sp n, ℂ), ⇑g = 𝓕 (f : Sp n → ℂ)) ∧
      ∀ (j : Fin n) (ξ : Sp n),
        𝓕 (fun x => fderiv ℝ f x (e j)) ξ = 2 * π * I * ξ j * 𝓕 (f : Sp n → ℂ) ξ ∧
        𝓕 (fun x => -2 * π * I * x j * f x) ξ = fderiv ℝ (𝓕 (f : Sp n → ℂ)) ξ (e j)) ∧
    -- (b)
    (∀ (f : 𝓢(Sp n, ℂ)) (x : Sp n),
      f x = ∫ ξ, 𝓕 (f : Sp n → ℂ) ξ * cexp (2 * π * I * ⟪x, ξ⟫)) ∧
    -- (c)
    (∃ F : L2 n →L[ℂ] L2 n,
      (∀ f : 𝓢(Sp n, ℂ), F (f.toLp 2 volume) =ᵐ[volume] 𝓕 (f : Sp n → ℂ)) ∧
      (∀ H : L2 n →L[ℂ] L2 n, (∀ f : 𝓢(Sp n, ℂ), H (f.toLp 2 volume) =ᵐ[volume] 𝓕 (f : Sp n → ℂ)) →
        H = F) ∧
      Function.Bijective F ∧
      (∀ u v : L2 n, ∫ x, F u x * conj (F v x) = ∫ x, u x * conj (v x)) ∧
      (∀ f : Sp n → ℂ, Integrable f → ∀ h : MemLp f 2 volume, F h.toLp =ᵐ[volume] 𝓕 f) ∧
      -- (d)
      ∀ K f : Sp n → ℂ, Integrable K → ∀ hf : MemLp f 2 volume,
        (∀ᵐ x, Integrable fun y => K (x - y) * f y) ∧
        ∃ h : MemLp (conv K f) 2 volume,
          eLpNorm (conv K f) 2 volume ≤ eLpNorm K 1 volume * eLpNorm f 2 volume ∧
          F h.toLp =ᵐ[volume] fun ξ => 𝓕 K ξ * F hf.toLp ξ) ∧
    -- (e)
    (∀ (a : Sp n) (t : ℝ), 0 < t → ∀ f : Sp n → ℂ, Integrable f → ∀ ξ,
      𝓕 (fun x => f (x - a)) ξ = cexp (-2 * π * I * ⟪a, ξ⟫) * 𝓕 f ξ ∧
      𝓕 (fun x => cexp (2 * π * I * ⟪a, x⟫) * f x) ξ = 𝓕 f (ξ - a) ∧
      𝓕 (fun x => f (t⁻¹ • x)) ξ = t ^ n * 𝓕 f (t • ξ)) := by
  have FJ (f : 𝓢(Sp n, ℂ)) : F n (f.toLp 2 volume) =ᵐ[volume] 𝓕 (f : Sp n → ℂ) := by
    rw [← hat_coe]
    have h := J_coe (hat f)
    rwa [← F_J] at h
  refine ⟨fun f hf => ⟨fourier_cont hf, fourier_le f⟩,
    fun f => ⟨⟨hat f, hat_coe f⟩, fun j ξ => ⟨fourier_deriv f j ξ, deriv_fourier f j ξ⟩⟩, inversion,
    ⟨(F n).toContinuousLinearEquiv.toContinuousLinearMap, FJ, fun H hH => ?_, (F n).bijective,
      fun u v => ?_, fun f h1 h2 => F_eq h1 h2,
      fun K f hK hf => ⟨conv_exists hK hf, conv_memLp hK hf, conv_le hK.1 hf.aestronglyMeasurable, F_conv hK hf⟩⟩,
    fun a t ht f _ ξ => ⟨fourier_translate f a ξ, fourier_modulate f a ξ, fourier_dilate f ht ξ⟩⟩
  · refine DFunLike.coe_injective (J_dense.equalizer H.continuous (F n).continuous (funext fun f => ?_))
    exact Lp.ext ((hH f).trans (FJ f).symm)
  · change ∫ x, F n u x * conj (F n v x) = _
    rw [← inner_eq, ← inner_eq, (F n).inner_map_map]

end
end Arche.Lessons.FourierMeans.Transform

import Arche.Lessons.Unbounded.Hardy
import Arche.Lessons.Unbounded.KatoRellich
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Function.L2Space

/-!
# The energy operator of the hydrogen atom

Certificate for `ana.unbounded.hydrogen.proof`: the attraction is small compared with the motion.
-/

namespace Arche.Lessons.Unbounded.Hydrogen

open MeasureTheory Filter Topology Basics Hardy LineDeriv SchwartzMap FourierTransform
open Complex (I)
open scoped ENNReal

local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-- `L²(ℝ³)`. -/
noncomputable abbrev L2 := Lp ℂ 2 (volume : Measure E3)

/-- The unit vector `e_j`. -/
noncomputable abbrev e (j : Fin 3) : E3 := EuclideanSpace.single j 1

/-- A Schwartz function as an element of `L²(ℝ³)`. -/
noncomputable def cl : 𝓢(E3, ℂ) →ₗ[ℂ] L2 := (toLpCLM ℂ ℂ 2 volume).toLinearMap

theorem cl_apply (u : 𝓢(E3, ℂ)) : cl u = u.toLp 2 volume := rfl

theorem cl_ae (u : 𝓢(E3, ℂ)) : (cl u : E3 → ℂ) =ᵐ[volume] u := by
  rw [cl_apply]; exact coeFn_toLp u two_ne_zero volume

theorem cl_injective : Function.Injective cl :=
  injective_toLp (E := E3) (F := ℂ) (p := 2) two_ne_zero volume

theorem cl_dense : Dense (LinearMap.range cl : Set L2) :=
  denseRange_toLpCLM (F := ℂ) (E := E3) (μ := volume) (p := 2) (by norm_num)

/-- An operator with the domain `𝒮(ℝ³)`, given by its values on Schwartz functions. -/
noncomputable def onS (S : 𝓢(E3, ℂ) →ₗ[ℂ] L2) : L2 →ₗ.[ℂ] L2 :=
  ⟨LinearMap.range cl, S ∘ₗ (LinearEquiv.ofInjective cl cl_injective).symm.toLinearMap⟩

theorem mem_onS (S : 𝓢(E3, ℂ) →ₗ[ℂ] L2) (u : 𝓢(E3, ℂ)) : cl u ∈ (onS S).domain := ⟨u, rfl⟩

theorem onS_apply (S : 𝓢(E3, ℂ) →ₗ[ℂ] L2) (u : 𝓢(E3, ℂ)) : onS S ⟨cl u, mem_onS S u⟩ = S u := by
  have h : (LinearEquiv.ofInjective cl cl_injective).symm ⟨cl u, u, rfl⟩ = u :=
    (LinearEquiv.symm_apply_eq _).2 (Subtype.ext rfl)
  exact congrArg S h

theorem exists_onS (S : 𝓢(E3, ℂ) →ₗ[ℂ] L2) (x : (onS S).domain) :
    ∃ u, x = ⟨cl u, mem_onS S u⟩ := by
  obtain ⟨_, u, rfl⟩ := x; exact ⟨u, rfl⟩

/-! ### Step 1: the operator `-Δ` -/

/-- `Δ u = ∂₁² u + ∂₂² u + ∂₃² u` as a linear map of Schwartz functions. -/
noncomputable def lap : 𝓢(E3, ℂ) →ₗ[ℂ] 𝓢(E3, ℂ) :=
  ∑ j, (lineDerivOpCLM ℂ 𝓢(E3, ℂ) (e j)).toLinearMap ∘ₗ
    (lineDerivOpCLM ℂ 𝓢(E3, ℂ) (e j)).toLinearMap

theorem lap_eq (u : 𝓢(E3, ℂ)) : lap u = ∑ j, ∂_{e j} (∂_{e j} u : 𝓢(E3, ℂ)) := by
  simp [lap]

theorem lap_apply (u : 𝓢(E3, ℂ)) (x : E3) : lap u x = ∑ j, pd j (pd j u) x := by
  rw [lap_eq, sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← pd_schwartz]
  congr 1

/-- `A = -Δ`. -/
noncomputable def SA : 𝓢(E3, ℂ) →ₗ[ℂ] L2 := -(cl ∘ₗ lap)

theorem SA_apply (u : 𝓢(E3, ℂ)) : SA u = cl (-lap u) := by simp [SA]

theorem inner_cl (u v : 𝓢(E3, ℂ)) :
    ⟪cl u, cl v⟫ = ∫ x, starRingEnd ℂ (u x) * v x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [cl_ae u, cl_ae v] with x a b
  rw [a, b, RCLike.inner_apply, mul_comm]

theorem integrable_mul (u v : 𝓢(E3, ℂ)) : Integrable fun x => starRingEnd ℂ (u x) * v x := by
  have h := L2.integrable_inner (𝕜 := ℂ) (cl u) (cl v)
  refine h.congr ?_
  filter_upwards [cl_ae u, cl_ae v] with x a b
  rw [a, b, RCLike.inner_apply, mul_comm]

/-- Integration by parts in the variable `x_j`. -/
theorem parts (u v : 𝓢(E3, ℂ)) (j : Fin 3) :
    ∫ x, starRingEnd ℂ (u x) * (∂_{e j} v : 𝓢(E3, ℂ)) x =
      -∫ x, starRingEnd ℂ ((∂_{e j} u : 𝓢(E3, ℂ)) x) * v x :=
  integral_bilinear_lineDerivOp_right_eq_neg_left u v
    ((ContinuousLinearMap.mul ℝ ℂ).comp (Complex.conjCLE : ℂ →L[ℝ] ℂ)) (e j)

/-- `∑_j ∫ ∂_j u̅ ∂_j v`. -/
noncomputable def form (u v : 𝓢(E3, ℂ)) : ℂ :=
  ∑ j, ∫ x, starRingEnd ℂ ((∂_{e j} u : 𝓢(E3, ℂ)) x) * (∂_{e j} v : 𝓢(E3, ℂ)) x

theorem inner_left (u v : 𝓢(E3, ℂ)) : ⟪SA u, cl v⟫ = form u v := by
  rw [SA_apply, lap_eq, map_neg, map_sum, inner_neg_left, sum_inner, form, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_cl, parts]

theorem inner_right (u v : 𝓢(E3, ℂ)) : ⟪cl u, SA v⟫ = form u v := by
  rw [SA_apply, lap_eq, map_neg, map_sum, inner_neg_right, inner_sum, form,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_cl, parts, neg_neg]

theorem symmetric_A : Symmetric (onS SA) := by
  refine ⟨cl_dense, fun x y => ?_⟩
  obtain ⟨u, rfl⟩ := exists_onS SA x
  obtain ⟨v, rfl⟩ := exists_onS SA y
  rw [onS_apply, onS_apply, inner_left, inner_right]

/-- `⟨-Δu, u⟩ = ∫ |∇u|²`. -/
theorem form_self (u : 𝓢(E3, ℂ)) : form u u = ((∫ x, gradSq u x : ℝ) : ℂ) := by
  unfold form gradSq
  rw [integral_finsetSum _ fun j _ => integrable_pd_sq j u, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [pd_schwartz]
  rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]

/-- `4π²|ξ|²`. -/
noncomputable def w (ξ : E3) : ℝ := (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2

theorem w_growth : w.HasTemperateGrowth :=
  (Function.HasTemperateGrowth.const ((2 * Real.pi) ^ 2)).mul
    (Function.hasTemperateGrowth_norm_sq (H := E3))

/-- The transform of `-Δu` is `4π²|ξ|² û`. -/
theorem fourier_lap (u : 𝓢(E3, ℂ)) (ξ : E3) : 𝓕 (-lap u) ξ = w ξ * 𝓕 u ξ := by
  have one : ∀ (v : 𝓢(E3, ℂ)) j, 𝓕 (∂_{e j} v : 𝓢(E3, ℂ)) ξ = 2 * Real.pi * I * ξ j * 𝓕 v ξ := by
    intro v j
    have g : (inner ℝ · (e j) : E3 → ℝ).HasTemperateGrowth :=
      Function.hasTemperateGrowth_inner_left (e j)
    rw [fourier_lineDerivOp_eq, smul_apply, smulLeftCLM_apply_apply g]
    simp [EuclideanSpace.inner_single_right]
    ring
  have lin : 𝓕 (-lap u) = -∑ j, 𝓕 (∂_{e j} (∂_{e j} u : 𝓢(E3, ℂ)) : 𝓢(E3, ℂ)) := by
    simp only [← fourierTransformCLM_apply (𝕜 := ℂ)]
    rw [lap_eq, map_neg, map_sum]
  rw [lin, neg_apply, sum_apply]
  simp only [one, w]
  have s : (‖ξ‖ : ℂ) ^ 2 = ∑ j, (ξ j : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, ← sum_sq]; push_cast; rfl
  push_cast
  rw [s, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  linear_combination (-(2 * Real.pi * ξ j : ℂ) ^ 2 * 𝓕 u ξ) * Complex.I_sq

/-- Division by `4π²|ξ|² ± i` keeps Schwartz functions, so `(-Δ + c) u = f` has a solution
`u ∈ 𝒮(ℝ³)` for `c = ±i`. -/
theorem solve {c : ℂ} (hc : c = I ∨ c = -I) (f : 𝓢(E3, ℂ)) : ∃ u, -lap u + c • u = f := by
  let g : E3 → ℂ := fun ξ => ((w ξ : ℂ) - c) * (((1 + ‖w ξ‖ ^ 2) ^ (-1 : ℝ) : ℝ) : ℂ)
  have hg : g.HasTemperateGrowth :=
    ((Complex.hasTemperateGrowth_ofReal.comp w_growth).sub
      (Function.HasTemperateGrowth.const c)).mul
    (Complex.hasTemperateGrowth_ofReal.comp
      ((Function.hasTemperateGrowth_one_add_norm_sq_rpow (H := ℝ) (-1)).comp w_growth))
  have hinv : ∀ ξ, ((w ξ : ℂ) + c) * g ξ = 1 := fun ξ => by
    have p : (0 : ℝ) < 1 + w ξ ^ 2 := by positivity
    have c2 : c ^ 2 = -1 := by rcases hc with rfl | rfl <;> simp
    have p' : (1 : ℂ) + (w ξ : ℂ) ^ 2 ≠ 0 := by exact_mod_cast p.ne'
    simp only [g]
    rw [Real.rpow_neg_one, Real.norm_eq_abs, sq_abs]
    push_cast
    field_simp
    linear_combination -c2
  let u : 𝓢(E3, ℂ) := 𝓕⁻ (smulLeftCLM ℂ g (𝓕 f))
  refine ⟨u, ?_⟩
  have key : 𝓕 (-lap u + c • u) = 𝓕 f := by
    ext ξ
    have lin : 𝓕 (-lap u + c • u) = 𝓕 (-lap u) + c • 𝓕 u := by
      simp only [← fourierTransformCLM_apply (𝕜 := ℂ)]
      rw [map_add, map_smul]
    have hu : 𝓕 u ξ = g ξ * 𝓕 f ξ := by
      rw [show 𝓕 u = _ from fourier_fourierInv_eq _, smulLeftCLM_apply_apply hg, smul_eq_mul]
    rw [lin, add_apply, smul_apply, fourier_lap, smul_eq_mul, hu]
    linear_combination (𝓕 f ξ) * hinv ξ
  have := congrArg (fun v : 𝓢(E3, ℂ) => 𝓕⁻ v) key
  simpa only [fourierInv_fourier_eq] using this

/-- Step 1. `-Δ` on the Schwartz functions is essentially self-adjoint. -/
theorem essential_A : IsSelfAdjoint (onS SA).closure := by
  have d : ∀ c : ℂ, (c = I ∨ c = -I) → Dense (image (onS SA) c : Set L2) := fun c hc => by
    refine cl_dense.mono ?_
    rintro _ ⟨f, rfl⟩
    obtain ⟨u, hu⟩ := solve hc f
    refine mem_image.2 ⟨⟨cl u, mem_onS SA u⟩, ?_⟩
    rw [onS_apply, SA_apply, ← hu, map_add, map_smul]
  refine (SelfAdjoint.closure_isSelfAdjoint_iff symmetric_A one_ne_zero).2 ⟨d _ ?_, d _ ?_⟩
  · left; simp
  · right; simp

/-! ### Step 2: the bound for the potential -/

section Potential

variable (Z : ℝ)

/-- `(B u)(x) = -Z u(x) / |x|`. -/
noncomputable def pot (u : 𝓢(E3, ℂ)) (x : E3) : ℂ := -((Z / ‖x‖ : ℝ) : ℂ) * u x

theorem pot_sq (u : 𝓢(E3, ℂ)) (x : E3) : ‖pot Z u x‖ ^ 2 = Z ^ 2 * (‖u x‖ ^ 2 / ‖x‖ ^ 2) := by
  rw [pot, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]; ring

theorem pot_memLp (u : 𝓢(E3, ℂ)) : MemLp (pot Z u) 2 volume := by
  have m : AEStronglyMeasurable (pot Z u) volume := by
    have h1 : Measurable fun x : E3 => -((Z / ‖x‖ : ℝ) : ℂ) := by fun_prop
    exact h1.aestronglyMeasurable.mul u.continuous.aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm m).2 ?_
  simp only [pot_sq]
  exact (partA u).1.const_mul _

/-- The multiplication by `-Z / |x|` on Schwartz functions, with values in `L²(ℝ³)`. -/
noncomputable def SB : 𝓢(E3, ℂ) →ₗ[ℂ] L2 where
  toFun u := (pot_memLp Z u).toLp
  map_add' u v := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ (ae_of_all _ fun x => ?_)
    simp only [pot, add_apply, Pi.add_apply]; ring
  map_smul' c u := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ (ae_of_all _ fun x => ?_)
    simp only [pot, smul_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem SB_ae (u : 𝓢(E3, ℂ)) : (SB Z u : E3 → ℂ) =ᵐ[volume] pot Z u := (pot_memLp Z u).coeFn_toLp

theorem norm_SB_sq (u : 𝓢(E3, ℂ)) : ‖SB Z u‖ ^ 2 = Z ^ 2 * ∫ x, ‖u x‖ ^ 2 / ‖x‖ ^ 2 := by
  rw [← integral_const_mul]
  have h : ⟪SB Z u, SB Z u⟫ = ((∫ x, Z ^ 2 * (‖u x‖ ^ 2 / ‖x‖ ^ 2) : ℝ) : ℂ) := by
    rw [L2.inner_def, ← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [SB_ae Z u] with x a
    rw [a, inner_self_eq_norm_sq_to_K, ← pot_sq]; push_cast; rfl
  rw [inner_self_eq_norm_sq_to_K] at h
  exact Complex.ofReal_injective ((Complex.ofReal_pow _ _).trans h)

/-- Step 2. `‖B u‖ ≤ ½ ‖A u‖ + 2 Z² ‖u‖`. -/
theorem bound (u : 𝓢(E3, ℂ)) : ‖SB Z u‖ ≤ 1 / 2 * ‖SA u‖ + 2 * Z ^ 2 * ‖cl u‖ := by
  have h1 : ‖SB Z u‖ ^ 2 ≤ 4 * Z ^ 2 * ∫ x, gradSq u x := by
    rw [norm_SB_sq]
    nlinarith [(partA u).2, sq_nonneg Z]
  have h2 : ∫ x, gradSq u x ≤ ‖SA u‖ * ‖cl u‖ := by
    have := norm_inner_le_norm (𝕜 := ℂ) (SA u) (cl u)
    rw [inner_left, form_self, Complex.norm_real] at this
    exact (le_abs_self _).trans this
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  nlinarith [sq_nonneg (1 / 2 * ‖SA u‖ - 2 * Z ^ 2 * ‖cl u‖),
    mul_le_mul_of_nonneg_left h2 (show 0 ≤ 4 * Z ^ 2 by positivity)]

theorem symmetric_B : Symmetric (onS (SB Z)) := by
  refine ⟨cl_dense, fun x y => ?_⟩
  obtain ⟨u, rfl⟩ := exists_onS _ x
  obtain ⟨v, rfl⟩ := exists_onS _ y
  rw [onS_apply, onS_apply, L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [SB_ae Z u, SB_ae Z v, cl_ae u, cl_ae v] with x a b c d
  rw [a, b, c, d]
  simp only [RCLike.inner_apply, pot, map_mul, map_neg, Complex.conj_ofReal]
  ring

/-! ### Step 3: self-adjointness -/

/-- The operator `C` of the atom, with the domain `𝒮(ℝ³)`. -/
noncomputable def C : L2 →ₗ.[ℂ] L2 := KatoRellich.sum (onS SA) (onS (SB Z)) le_rfl

theorem mem_C (u : 𝓢(E3, ℂ)) : cl u ∈ (C Z).domain := ⟨u, rfl⟩

theorem C_apply (u : 𝓢(E3, ℂ)) : C Z ⟨cl u, mem_C Z u⟩ = SA u + SB Z u := by
  rw [← onS_apply SA u, ← onS_apply (SB Z) u]; rfl

theorem exists_C (x : (C Z).domain) : ∃ u, x = ⟨cl u, mem_C Z u⟩ := by
  obtain ⟨_, u, rfl⟩ := x; exact ⟨u, rfl⟩

theorem symmetric_C : Symmetric (C Z) :=
  KatoRellich.sum_symmetric (A := onS SA) (B := onS (SB Z)) le_rfl symmetric_A (symmetric_B Z).inner_eq

theorem essential_C : IsSelfAdjoint (C Z).closure := by
  refine (KatoRellich.katoRellich (onS SA) (onS (SB Z)) symmetric_A (symmetric_B Z) le_rfl
    (1 / 2) (2 * Z ^ 2) (by norm_num) (by norm_num) (by positivity) fun x => ?_).2.1 essential_A
  obtain ⟨u, rfl⟩ := exists_onS SA x
  have e1 := onS_apply SA u
  have e2 := onS_apply (SB Z) u
  rw [e1]
  exact (congrArg norm e2).trans_le (bound Z u)

/-! ### Step 4: the lower bound -/

theorem inner_SB (u : 𝓢(E3, ℂ)) :
    ⟪SB Z u, cl u⟫ = ((-(Z * ∫ x, ‖u x‖ ^ 2 / ‖x‖) : ℝ) : ℂ) := by
  rw [← integral_const_mul, ← integral_neg, L2.inner_def, ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [SB_ae Z u, cl_ae u] with x a b
  rw [a, b]
  simp only [RCLike.inner_apply, pot, map_mul, map_neg, Complex.conj_ofReal]
  have h : (u x) * starRingEnd ℂ (u x) = ((‖u x‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  calc _ = -((Z / ‖x‖ : ℝ) : ℂ) * (u x * starRingEnd ℂ (u x)) := by ring
    _ = _ := by rw [h]; push_cast; ring

theorem norm_cl_sq (u : 𝓢(E3, ℂ)) : ‖cl u‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 := by
  have h : ⟪cl u, cl u⟫ = ((∫ x, ‖u x‖ ^ 2 : ℝ) : ℂ) := by
    rw [L2.inner_def, ← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [cl_ae u] with x a
    rw [a, inner_self_eq_norm_sq_to_K]; push_cast; rfl
  rw [inner_self_eq_norm_sq_to_K] at h
  exact Complex.ofReal_injective ((Complex.ofReal_pow _ _).trans h)

variable {Z}

theorem lower_schwartz (hZ : 0 < Z) (x : (C Z).domain) :
    -(Z ^ 2 / 4) * ‖(x : L2)‖ ^ 2 ≤ (⟪C Z x, (x : L2)⟫).re := by
  obtain ⟨u, rfl⟩ := exists_C Z x
  rw [C_apply, inner_add_left, inner_left, form_self, inner_SB, ← Complex.ofReal_add,
    Complex.ofReal_re, norm_cl_sq]
  linarith [(partB u hZ).2]

theorem lower (hZ : 0 < Z) (x : (C Z).closure.domain) :
    -(Z ^ 2 / 4) * ‖(x : L2)‖ ^ 2 ≤ (⟪(C Z).closure x, (x : L2)⟫).re := by
  obtain ⟨u, hu, hv⟩ := Closed.exists_seq (Closed.symmetric_isClosable (symmetric_C Z)) x
  exact le_of_tendsto_of_tendsto' ((hu.norm.pow 2).const_mul _)
    ((Complex.continuous_re.tendsto _).comp (hv.inner (𝕜 := ℂ) hu)) fun n => lower_schwartz hZ _

end Potential

/-- **ana.unbounded.hydrogen.proof.** For every `Z > 0` the operator `C u = -Δu - (Z/|x|) u` with
the domain `𝒮(ℝ³)` has values in `L²(ℝ³)`, is symmetric and essentially self-adjoint, and its
closure is bounded from below by `-Z²/4`. -/
theorem hydrogen (Z : ℝ) (hZ : 0 < Z) :
    ((C Z).domain : Set L2) = Set.range (fun u : 𝓢(E3, ℂ) => u.toLp 2 volume) ∧
    (∀ (u : 𝓢(E3, ℂ)) (h : u.toLp 2 volume ∈ (C Z).domain),
      MemLp (fun x => -(∑ j, pd j (pd j u) x) - ((Z / ‖x‖ : ℝ) : ℂ) * u x) 2 volume ∧
      (C Z ⟨u.toLp 2 volume, h⟩ : E3 → ℂ) =ᵐ[volume]
        fun x => -(∑ j, pd j (pd j u) x) - ((Z / ‖x‖ : ℝ) : ℂ) * u x) ∧
    Symmetric (C Z) ∧ IsSelfAdjoint (C Z).closure ∧
    ∀ x : (C Z).closure.domain,
      (⟪(C Z).closure x, (x : L2)⟫).im = 0 ∧
      -(Z ^ 2 / 4) * ‖(x : L2)‖ ^ 2 ≤ (⟪(C Z).closure x, (x : L2)⟫).re := by
  refine ⟨rfl, fun u h => ?_, symmetric_C Z, essential_C Z, fun x => ⟨?_, lower hZ x⟩⟩
  · have e : C Z ⟨u.toLp 2 volume, h⟩ = SA u + SB Z u := C_apply Z u
    have a : (SA u + SB Z u : E3 → ℂ) =ᵐ[volume]
        fun x => -(∑ j, pd j (pd j u) x) - ((Z / ‖x‖ : ℝ) : ℂ) * u x := by
      rw [SA_apply]
      filter_upwards [cl_ae (-lap u), SB_ae Z u] with x b c
      rw [Pi.add_apply, b, c, neg_apply, lap_apply, pot]; ring
    have a' := (Lp.coeFn_add (SA u) (SB Z u)).trans a
    rw [e]
    exact ⟨(memLp_congr_ae a').1 (Lp.memLp _), a'⟩
  · exact SelfAdjoint.im_inner_self (symmetric_of_isSelfAdjoint (essential_C Z)) x

end Arche.Lessons.Unbounded.Hydrogen

import Arche.Lessons.Forms.Divergence
import Arche.Lessons.Pde.MeanValue
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff RealInnerProductSpace
open Arche.Lessons.Pde.MeanValue (D surface S σ)
namespace Arche.Lessons.Distributions.Spheres

/-!
# Radial functions against the Laplacian

Step 3 of `ana.distributions.fundamental.proof` for real functions on `ℝⁿ`. The integral over the unit
sphere, `surface ψ r = ∫_S ψ(rθ) dσ(θ)`, is the mean `M(r)` times the area `ω_n` of the sphere.
-/

/-- `ℝⁿ`. -/
abbrev R (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {ψ : R n → ℝ}

/-- The Laplacian of a real function. -/
noncomputable def lapR (ψ : R n → ℝ) (x : R n) : ℝ := ∑ i, D (D ψ i) i x

/-- The radial derivative, integrated over the unit sphere. It is `ω_n M'(r)`. -/
noncomputable def slope (ψ : R n → ℝ) (r : ℝ) : ℝ := ∫ θ : S n, fderiv ℝ ψ (r • θ.val) θ.val ∂σ n

/-- `A(r) = ∫_{|x| < r} Δψ`. -/
noncomputable def A (ψ : R n → ℝ) (r : ℝ) : ℝ := ∫ x in ball (0 : R n) r, lapR ψ x

/-- `ω_n`, the area of the unit sphere. -/
noncomputable def area (n : ℕ) : ℝ := (σ n).real univ

lemma D_smooth (h : ContDiff ℝ ∞ ψ) (i : Fin n) : ContDiff ℝ ∞ (D ψ i) :=
  (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma lapR_continuous (h : ContDiff ℝ ∞ ψ) : Continuous (lapR ψ) :=
  continuous_finsetSum _ fun i _ => (D_smooth (D_smooth h i) i).continuous

/-- Outside of a closed ball outside of which `ψ` is `0`, the derivatives are `0`. -/
lemma fderiv_zero {ρ : ℝ} (h0 : ∀ x : R n, ρ < ‖x‖ → ψ x = 0) {x : R n} (hx : ρ < ‖x‖) :
    fderiv ℝ ψ x = 0 := by
  have : ψ =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
    exact h0 y hy
  rw [this.fderiv_eq]; simp

lemma lapR_zero {ρ : ℝ} (h0 : ∀ x : R n, ρ < ‖x‖ → ψ x = 0) {x : R n} (hx : ρ < ‖x‖) :
    lapR ψ x = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  have h1 (y : R n) (hy : ρ < ‖y‖) : D ψ i y = 0 := by rw [D, fderiv_zero h0 hy]; rfl
  rw [D, fderiv_zero h1 hx]; rfl

lemma norm_smul_sphere {r : ℝ} (hr : 0 ≤ r) (θ : S n) : ‖r • θ.val‖ = r := by
  rw [norm_smul, mem_sphere_zero_iff_norm.1 θ.2, mul_one, Real.norm_of_nonneg hr]

lemma radial_continuous (h : ContDiff ℝ ∞ ψ) :
    Continuous fun p : ℝ × S n => fderiv ℝ ψ (p.1 • p.2.val) p.2.val := by
  have hc : Continuous (fderiv ℝ ψ) := h.continuous_fderiv (by simp)
  have h1 : Continuous fun p : ℝ × S n => p.1 • p.2.val := by fun_prop
  have h2 : Continuous fun p : ℝ × S n => p.2.val := by fun_prop
  exact (hc.comp h1).clm_apply h2

lemma slope_continuous (h : ContDiff ℝ ∞ ψ) : Continuous (slope ψ) := by
  unfold slope
  simpa only [Measure.restrict_univ] using
    (continuous_parametric_integral_of_continuous (μ := σ n)
      (f := fun t : ℝ => fun θ : S n => fderiv ℝ ψ (t • θ.val) θ.val)
      (radial_continuous h) isCompact_univ)

/-- `ω_n M(r)` has the derivative `ω_n M'(r)`: differentiation under the integral. -/
lemma surface_hasDerivAt (h : ContDiff ℝ ∞ ψ) (r : ℝ) : HasDerivAt (surface ψ) (slope ψ r) r := by
  have cF' := radial_continuous h
  obtain ⟨C, hC⟩ := ((isCompact_closedBall r 1).prod
    (isCompact_univ (X := S n))).exists_bound_of_continuousOn cF'.continuousOn
  have cθ (t : ℝ) : Continuous fun θ : S n => ψ (t • θ.val) := by
    have h1 : Continuous fun θ : S n => t • θ.val := by fun_prop
    exact h.continuous.comp h1
  have cθ' (t : ℝ) : Continuous fun θ : S n => fderiv ℝ ψ (t • θ.val) θ.val := by
    have hc : Continuous (fderiv ℝ ψ) := h.continuous_fderiv (by simp)
    have h1 : Continuous fun θ : S n => t • θ.val := by fun_prop
    exact (hc.comp h1).clm_apply continuous_subtypeVal
  have int {f : S n → ℝ} (hf : Continuous f) : Integrable f (σ n) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have d (θ : S n) (t : ℝ) : HasDerivAt (fun t : ℝ => ψ (t • θ.val))
      (fderiv ℝ ψ (t • θ.val) θ.val) t := by
    have h1 : HasDerivAt (fun t : ℝ => t • θ.val) ((1 : ℝ) • θ.val) t :=
      (hasDerivAt_id' t).smul_const θ.val
    rw [one_smul] at h1
    have h2 : HasFDerivAt ψ (fderiv ℝ ψ (t • θ.val)) (t • θ.val) :=
      (h.differentiable (by simp) _).hasFDerivAt
    exact h2.comp_hasDerivAt t h1
  have b : ∀ θ : S n, ∀ t ∈ closedBall r 1, ‖fderiv ℝ ψ (t • θ.val) θ.val‖ ≤ C :=
    fun θ t ht => hC (t, θ) ⟨ht, mem_univ _⟩
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := σ n)
    (F := fun t (θ : S n) => ψ (t • θ.val)) (F' := fun t (θ : S n) => fderiv ℝ ψ (t • θ.val) θ.val)
    (bound := fun _ => C) (closedBall_mem_nhds r one_pos)
    (.of_forall fun t => (cθ t).aestronglyMeasurable) (int (cθ r)) (cθ' r).aestronglyMeasurable
    (.of_forall b) (integrable_const _) (.of_forall fun θ t _ => d θ t)
  exact key.2

variable [NeZero n]

/-- By the divergence theorem `A(r) = ω_n r^{n-1} M'(r)`. -/
theorem A_eq (h : ContDiff ℝ ∞ ψ) {r : ℝ} (hr : 0 < r) : A ψ r = r ^ (n - 1) * slope ψ r := by
  let F (x : R n) : R n := ∑ i, D ψ i x • Forms.Divergence.b n i
  have sF : ContDiff ℝ ∞ F := ContDiff.sum fun i _ => (D_smooth h i).smul contDiff_const
  have key := Forms.Divergence.ballFlux (0 : R n) hr F fun x _ =>
    (sF.of_le (by exact_mod_cast le_top)).contDiffAt
  have coordF (x : R n) (i : Fin n) : ⟪F x, Forms.Divergence.b n i⟫ = D ψ i x := by
    simp only [F, sum_inner, inner_smul_left]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hj => by
      rw [(Forms.Divergence.b n).inner_eq_zero hj, mul_zero]]
    simp
  have e1 : A ψ r = ∫ x in ball (0 : R n) r, Forms.Divergence.divergence F x := by
    refine setIntegral_congr_fun measurableSet_ball fun x _ => ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    have d : HasFDerivAt F (fderiv ℝ F x) x := (sF.differentiable (by simp) x).hasFDerivAt
    have d1 := (innerSL ℝ (Forms.Divergence.b n i)).hasFDerivAt.comp x d
    have e : (innerSL ℝ (Forms.Divergence.b n i)) ∘ F = D ψ i := by
      ext y
      simp only [Function.comp_apply, innerSL_apply_apply]
      rw [real_inner_comm, coordF]
    rw [e] at d1
    rw [D, d1.fderiv, real_inner_comm]
    simp [Pde.MeanValue.e, Forms.Divergence.b]
  rw [e1, key]
  congr 1
  refine integral_congr_ae (.of_forall fun θ => ?_)
  change ⟪F (0 + r • θ.val), θ.val⟫ = fderiv ℝ ψ (r • θ.val) θ.val
  rw [zero_add]
  refine Eq.trans ?_ (congrArg (fderiv ℝ ψ (r • θ.val))
    ((Forms.Divergence.b n).sum_repr θ.val))
  rw [map_sum]
  simp only [F, sum_inner, inner_smul_left, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(Forms.Divergence.b n).repr_apply_apply]
  simp [D, Pde.MeanValue.e, Forms.Divergence.b, mul_comm]

/-- `A'(r) = r^{n-1} ∫_S Δψ(rθ) dσ(θ)`, by polar coordinates. -/
lemma A_hasDerivAt (h : ContDiff ℝ ∞ ψ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (A ψ) (r ^ (n - 1) * surface (lapR ψ) r) r :=
  Pde.MeanValue.polarDerivative (lapR ψ) (lapR_continuous h) hr

end Arche.Lessons.Distributions.Spheres

import Arche.Lessons.Astra.ProbLine1.Shared

noncomputable section
namespace Arche.Lessons.Astra.ProbLine1.Markov

open MeasureTheory ProbabilityTheory Shared
open scoped RealInnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {σ : ℝ} {ε : Ω → E} {X : F →ₗ[ℝ] E} {l : F}

def Unbiased (P : Measure Ω) (ε : Ω → E) (X : F →ₗ[ℝ] E) (l : F) (a : E) : Prop :=
  ∀ β : F, (∫ ω, ⟪a,X β + ε ω⟫ ∂P) = ⟪l,β⟫

lemma expectation (h : Errors P σ ε) (X : F →ₗ[ℝ] E) (a : E) (β : F) :
    (∫ ω, ⟪a,X β + ε ω⟫ ∂P) = ⟪X.adjoint a,β⟫ := by
  simp only [inner_add_right]
  rw [integral_add (integrable_const _) ((h.l2.const_inner (𝕜 := ℝ) a).integrable (by simp)),
    h.mean, add_zero, integral_const, probReal_univ, one_smul, LinearMap.adjoint_inner_left]

/-- Step 1. Testing all parameter vectors identifies the adjoint condition. -/
lemma unbiased_iff (h : Errors P σ ε) (a : E) :
    Unbiased P ε X l a ↔ X.adjoint a = l := by
  unfold Unbiased
  simp_rw [expectation h]
  exact ⟨fun H => ext_inner_right ℝ H, fun e _ => by rw [e]⟩

/-- Step 2. Removing the part perpendicular to the range preserves the target. -/
lemma project (X : F →ₗ[ℝ] E) (a : E) :
    X.adjoint (X.range.starProjection a) = X.adjoint a := by
  have z : X.adjoint (a - X.range.starProjection a) = 0 := by
    apply ext_inner_right ℝ
    intro x
    rw [LinearMap.adjoint_inner_left,inner_zero_left]
    exact Submodule.starProjection_inner_eq_zero a (X x) (LinearMap.mem_range_self X x)
  rw [map_sub,sub_eq_zero] at z
  exact z.symm

lemma common {a a₀ : E} (ha : a₀ ∈ X.range) (hl : X.adjoint a₀ = l)
    (h : X.adjoint a = l) : X.range.starProjection a = a₀ := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero ha
  rintro _ ⟨x,rfl⟩
  rw [← LinearMap.adjoint_inner_left,map_sub,h,hl,sub_self,inner_zero_left]

lemma fit {a₀ Y : E} {b : F} (ha : a₀ ∈ X.range) (hl : X.adjoint a₀ = l)
    (hb : X b = X.range.starProjection Y) : ⟪l,b⟫ = ⟪a₀,Y⟫ := by
  rw [← hl, LinearMap.adjoint_inner_left, hb, ← Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr ha]

omit [FiniteDimensional ℝ E] in
lemma weighted_variance (h : Errors P σ ε) (a μ : E) :
    Var[fun ω => ⟪a,μ + ε ω⟫; P] = σ^2 * ‖a‖^2 := by
  have hm := (h.l2.const_inner (𝕜 := ℝ) a).aestronglyMeasurable
  simp only [inner_add_right]
  rw [variance_const_add hm, variance_eq_integral hm.aemeasurable, h.mean]
  simpa only [sub_zero, sq, real_inner_self_eq_norm_sq] using h.second a a

/-- Step 3. Pythagoras separates the exact variance penalty. -/
lemma decomposition (h : Errors P σ ε) {a a₀ : E} (ha : a₀ ∈ X.range)
    (hl : X.adjoint a₀ = l) (h' : X.adjoint a = l) (β : F) :
    Var[fun ω => ⟪a,X β + ε ω⟫; P] = σ^2 * ‖a₀‖^2 + σ^2 * ‖a - a₀‖^2 := by
  rw [weighted_variance h, Submodule.norm_sq_eq_add_norm_sq_starProjection a X.range,
    Submodule.starProjection_orthogonal_val, common ha hl h', mul_add]

/-- prob.line.gauss-markov.proof. This also covers a rank-deficient design,
an arbitrary choice of the least squares coefficients, and zero noise. -/
theorem gauss_markov (h : Errors P σ ε) (estimable : ∃ a : E, X.adjoint a = l) :
    (∀ a, Unbiased P ε X l a ↔ X.adjoint a = l) ∧
    (∀ Y, ∃ b, X b = X.range.starProjection Y) ∧
    ∃ a₀ : E, a₀ ∈ X.range ∧ X.adjoint a₀ = l ∧
      (∀ a ∈ X.range, X.adjoint a = l → a = a₀) ∧
      (∀ a, X.adjoint a = l → X.range.starProjection a = a₀) ∧
      (∀ (Y : E) (b : F), X b = X.range.starProjection Y → ⟪l,b⟫ = ⟪a₀,Y⟫) ∧
      Unbiased P ε X l a₀ ∧
      (∀ a, X.adjoint a = l → ∀ β : F, Var[fun ω => ⟪a,X β + ε ω⟫; P] =
        σ^2 * ‖a₀‖^2 + σ^2 * ‖a - a₀‖^2) ∧
      ∀ (β : F) (b : Ω → F), (∀ ω, X (b ω) = X.range.starProjection (X β + ε ω)) →
        (∫ ω, ⟪l,b ω⟫ ∂P) = ⟪l,β⟫ ∧
        Var[fun ω => ⟪l,b ω⟫; P] = σ^2 * ‖a₀‖^2 ∧
        ∀ a, Unbiased P ε X l a →
          Var[fun ω => ⟪l,b ω⟫; P] ≤ Var[fun ω => ⟪a,X β + ε ω⟫; P] ∧
          (0 < σ → (Var[fun ω => ⟪a,X β + ε ω⟫; P] = Var[fun ω => ⟪l,b ω⟫; P] ↔ a = a₀)) := by
  obtain ⟨w,hw⟩ := estimable
  let a₀ := X.range.starProjection w
  have ha : a₀ ∈ X.range := X.range.starProjection_apply_mem _
  have hl : X.adjoint a₀ = l := (project X w).trans hw
  have hu := (unbiased_iff h a₀).mpr hl
  refine ⟨unbiased_iff h, fun Y => X.range.starProjection_apply_mem Y, a₀, ha, hl,
    ?_, fun _ => common ha hl, fun _ _ => fit ha hl, hu,
    fun _ e => decomposition h ha hl e, ?_⟩
  · intro a hmem e
    exact (Submodule.starProjection_eq_self_iff.mpr hmem).symm.trans (common ha hl e)
  intro β b hb
  have ident (ω) := fit ha hl (hb ω)
  simp_rw [ident, weighted_variance h]
  refine ⟨hu β, trivial, ?_⟩
  intro a hua
  have dec := decomposition h ha hl ((unbiased_iff h a).mp hua) β
  rw [weighted_variance h] at dec
  rw [dec]
  refine ⟨le_add_of_nonneg_right (by positivity), ?_⟩
  intro hs
  simp [hs.ne', sub_eq_zero]

end Arche.Lessons.Astra.ProbLine1.Markov

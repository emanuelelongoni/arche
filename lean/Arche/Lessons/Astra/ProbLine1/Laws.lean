import Arche.Lessons.Astra.ProbLine1.Shared
noncomputable section
namespace Arche.Lessons.Astra.ProbLine1.Laws
open MeasureTheory ProbabilityTheory Module Shared Set
open scoped RealInnerProductSpace
variable {Ω E F : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]


omit [IsProbabilityMeasure P] in
lemma standard {Z : Ω → E} (hZ : HasLaw Z (stdGaussian E) P) (u : E) (hu : ‖u‖ = 1) :
    HasLaw (fun ω => ⟪u,Z ω⟫) (gaussianReal 0 1) P := by
  have h : HasLaw (innerSL ℝ u) (gaussianReal 0 1) (stdGaussian E) := by
    refine ⟨by fun_prop,?_⟩
    rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian,
      variance_dual_stdGaussian,innerSL_apply_norm,hu]
    norm_num
  exact h.fun_comp hZ

lemma chiPos {k : ℕ} (hk : 0 < k) : ∀ᵐ q ∂chi k, 0 < q := by
  let i : Fin k := ⟨0,hk⟩
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hz : ∀ᵐ z ∂stdGaussian (space k), z i ≠ 0 := by
    unfold space
    rw [← map_pi_eq_stdGaussian, ae_map_iff (by fun_prop) (by measurability)]
    exact (measurePreserving_eval (μ := fun _ => gaussianReal 0 1) i).quasiMeasurePreserving.ae
      ((gaussianReal 0 1).ae_ne 0)
  rw [chi, ae_map_iff (by fun_prop) (by measurability)]
  filter_upwards [hz] with z h
  exact pow_pos (norm_pos_iff.mpr (fun e => h (by simp [e]))) _

lemma quotient {x y : Ω → ℝ} {ν τ : Measure ℝ} (hx : HasLaw x ν P)
    (hy : HasLaw y τ P) (hi : IndepFun x y P) (g : ℝ × ℝ → ℝ) (hg : Measurable g) :
    HasLaw (fun ω => g (x ω,y ω)) ((ν.prod τ).map g) P :=
  (hasLaw_map hg.aemeasurable).fun_comp (hi.hasLaw_prod hx hy)

end Arche.Lessons.Astra.ProbLine1.Laws


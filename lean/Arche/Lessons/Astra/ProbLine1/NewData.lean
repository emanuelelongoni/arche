import Arche.Lessons.Astra.ProbLine1.Shared

open MeasureTheory Module
open scoped RealInnerProductSpace
namespace Arche.Lessons.Astra.ProbLine1.NewData
open Shared

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {P : Measure Ω} {σ : ℝ} {ε η : Ω → E}

/-- Trace calculation for two sets of errors. Use the same errors with c = σ²
or old and new errors with c = 0. -/
private theorem mixed (W : Submodule ℝ E) (h : Errors P σ ε) (k : Errors P σ η)
    (c : ℝ) (cov : ∀ a b : E, (∫ ω, ⟪a, η ω⟫ * ⟪b, ε ω⟫ ∂P) = c * ⟪a,b⟫) :
    Integrable (fun ω => ⟪η ω, W.starProjection (ε ω)⟫) P ∧
    (∫ ω, ⟪η ω, W.starProjection (ε ω)⟫ ∂P) = (finrank ℝ W : ℝ) * c := by
  let b := stdOrthonormalBasis ℝ E
  have proj : LinearMap.IsProj W W.starProjection.toLinearMap :=
    ⟨W.starProjection_apply_mem, fun _ hx => W.starProjection_eq_self_iff.mpr hx⟩
  have eq (ω : Ω) : ⟪η ω, W.starProjection (ε ω)⟫ =
      ∑ i, ⟪b i, η ω⟫ * ⟪W.starProjection (b i), ε ω⟫ := by
    rw [← b.sum_inner_mul_inner]
    exact Finset.sum_congr rfl fun i _ => by
      rw [real_inner_comm (η ω), W.inner_starProjection_left_eq_right]
  have hi (i) : Integrable (fun ω => ⟪b i, η ω⟫ * ⟪W.starProjection (b i), ε ω⟫) P :=
    (k.l2.const_inner (𝕜 := ℝ) (b i)).integrable_mul
      (h.l2.const_inner (𝕜 := ℝ) (W.starProjection (b i)))
  simp_rw [eq]
  refine ⟨integrable_finsetSum _ (fun i _ => hi i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i), ← proj.trace,
    LinearMap.trace_eq_sum_inner _ b, mul_comm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => cov _ _

theorem projected (W : Submodule ℝ E) (h : Errors P σ ε) :
    (∫ ω, ‖W.starProjection (ε ω)‖^2 ∂P) = (finrank ℝ W : ℝ) * σ^2 := by
  have eq (x : E) : ‖W.starProjection x‖^2 = ⟪x, W.starProjection x⟫ := by
    have he := Submodule.starProjection_inner_eq_zero x _ (W.starProjection_apply_mem x)
    rw [inner_sub_left, real_inner_self_eq_norm_sq] at he
    exact (sub_eq_zero.mp he).symm
  simp_rw [eq]
  exact (mixed W h h _ h.second).2

variable [IsProbabilityMeasure P]

private theorem meanSq (W : Submodule ℝ E) (h : Errors P σ ε) (k : Errors P σ η)
    (c : ℝ) (cov : ∀ a b : E, (∫ ω, ⟪a, η ω⟫ * ⟪b, ε ω⟫ ∂P) = c * ⟪a,b⟫)
    (μ : E) :
    (∫ ω, ‖μ + η ω - W.starProjection (μ + ε ω)‖^2 ∂P) =
      ‖μ - W.starProjection μ‖^2 +
      ((finrank ℝ E : ℝ) * σ^2 - 2 * ((finrank ℝ W : ℝ) * c) + (finrank ℝ W : ℝ) * σ^2) := by
  let d := μ - W.starProjection μ
  have eq (ω : Ω) : ‖μ + η ω - W.starProjection (μ + ε ω)‖^2 =
      ‖d‖^2 + 2 * (⟪d, η ω⟫ - ⟪W.starProjection d, ε ω⟫) +
      (‖η ω‖^2 - 2 * ⟪η ω, W.starProjection (ε ω)⟫ + ‖W.starProjection (ε ω)‖^2) := by
    rw [map_add, add_sub_add_comm, norm_add_sq_real, norm_sub_sq_real (η ω),
      inner_sub_right, W.inner_starProjection_left_eq_right]
  have hi := (k.l2.const_inner (𝕜 := ℝ) d).integrable (by norm_num)
  have hj := (h.l2.const_inner (𝕜 := ℝ) (W.starProjection d)).integrable (by norm_num)
  have ha := k.l2.norm.integrable_sq
  have hb := (h.l2.continuousLinearMap_comp W.starProjection).norm.integrable_sq
  obtain ⟨hc, hc'⟩ := mixed W h k c cov
  have ht : (∫ ω, ‖η ω‖^2 ∂P) = (finrank ℝ E : ℝ) * σ^2 := by
    simpa [Submodule.starProjection_top] using projected ⊤ k
  simp_rw [eq]
  rw [integral_add, integral_add (integrable_const _) ((hi.sub' hj).const_mul 2),
    integral_add (ha.sub' (hc.const_mul 2)) hb,
    integral_sub ha (hc.const_mul 2), integral_const_mul, integral_sub hi hj,
    integral_const_mul, hc', projected W h, ht, k.mean, h.mean]
  · simp [d]
  · exact (integrable_const _).add ((hi.sub hj).const_mul 2)
  · exact (ha.sub (hc.const_mul 2)).add hb

/-- Part (a). -/
theorem old (W : Submodule ℝ E) (h : Errors P σ ε) (μ : E) :
    (∫ ω, ‖μ + ε ω - W.starProjection (μ + ε ω)‖^2 ∂P) =
      ‖μ - W.starProjection μ‖^2 + ((finrank ℝ E : ℝ) - finrank ℝ W) * σ^2 := by
  rw [meanSq W h h _ h.second]
  ring

/-- Part (b). -/
theorem fresh (W : Submodule ℝ E) (h : Errors P σ ε) (k : Errors P σ η)
    (cross : ∀ a b : E, (∫ ω, ⟪a, η ω⟫ * ⟪b, ε ω⟫ ∂P) = 0) (μ : E) :
    (∫ ω, ‖μ + η ω - W.starProjection (μ + ε ω)‖^2 ∂P) =
      ‖μ - W.starProjection μ‖^2 + ((finrank ℝ E : ℝ) + finrank ℝ W) * σ^2 := by
  rw [meanSq W h k 0 (fun a b => by rw [cross, zero_mul])]
  ring

/-- Parts (a)–(c), expected gap and corrected risk. -/
theorem new_data (W : Submodule ℝ E) (h : Errors P σ ε) (k : Errors P σ η)
    (cross : ∀ a b : E, (∫ ω, ⟪a, η ω⟫ * ⟪b, ε ω⟫ ∂P) = 0) (μ : E) :
    let train := fun ω => ‖μ + ε ω - W.starProjection (μ + ε ω)‖^2
    let risk := fun V : Submodule ℝ E => ∫ ω, ‖μ + η ω - V.starProjection (μ + ε ω)‖^2 ∂P
    let bias := ‖μ - W.starProjection μ‖^2
    let r : ℝ := finrank ℝ W
    let n : ℝ := finrank ℝ E
    (∫ ω, train ω ∂P) = bias + (n - r) * σ^2 ∧
    risk W = bias + (n + r) * σ^2 ∧
    (∀ V : Submodule ℝ E, V ≤ W →
      (risk V < risk W ↔ ‖W.starProjection μ - V.starProjection μ‖^2 <
        (r - finrank ℝ V) * σ^2)) ∧
    risk W - (∫ ω, train ω ∂P) = 2 * r * σ^2 ∧
    (∫ ω, train ω + 2 * r * σ^2 ∂P) = risk W := by
  dsimp only
  refine ⟨old W h μ, fresh W h k cross μ, ?_, ?_, ?_⟩
  · intro V hv
    have orth := Submodule.starProjection_inner_eq_zero μ _
      (W.sub_mem (W.starProjection_apply_mem μ) (hv (V.starProjection_apply_mem μ)))
    have py : ‖μ - V.starProjection μ‖^2 = ‖μ - W.starProjection μ‖^2 +
        ‖W.starProjection μ - V.starProjection μ‖^2 := by
      simpa only [sub_add_sub_cancel, orth, mul_zero, add_zero] using
        norm_add_sq_real (μ - W.starProjection μ) (W.starProjection μ - V.starProjection μ)
    rw [fresh V h k cross, fresh W h k cross, py]
    constructor <;> intro he <;> linarith
  · rw [fresh W h k cross, old W h]
    ring
  · have hl := (memLp_const (μ := P) (p := 2) μ).add h.l2
    have hi := (hl.sub (hl.continuousLinearMap_comp W.starProjection)).norm.integrable_sq
    rw [integral_add _ (integrable_const _), integral_const, fresh W h k cross, old W h]
    · simp
      ring
    · exact hi

end Arche.Lessons.Astra.ProbLine1.NewData

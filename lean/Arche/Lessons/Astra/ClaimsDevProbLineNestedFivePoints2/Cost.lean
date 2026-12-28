import Arche.Lessons.Astra.ClaimsDevProbLineNestedFivePoints2.Shared
import Arche.Lessons.Astra.ClaimsDevProbLineNestedFivePoints2.Weights

namespace Arche.Lessons.Astra.ClaimsDevProbLineNestedFivePoints2.Cost

open MeasureTheory ProbabilityTheory Matrix Weights Shared
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem new_data {n : ℕ} {v : ℝ} {e f : Fin n → Ω → ℝ} (h : Noise μ e f v)
    (m : Fin n → ℝ) {P : Matrix (Fin n) (Fin n) ℝ} (symm : Pᵀ = P) (idemp : P * P = P) :
    (∫ z, ∑ i, (error P m e f i z)^2 ∂μ) =
      (∑ i, (m i - (P *ᵥ m) i)^2) + ((n:ℝ)+P.rank)*v :=
  risk m symm idemp (weighted h)

variable {e f : Fin 10 → Ω → ℝ} {P : Matrix (Fin 10) (Fin 10) ℝ}

lemma saturated (h : Noise μ e f 2) (m : Fin 10 → ℝ)
    (idemp : P * P = P) (rank : P.rank = 10) (i : Fin 10) :
    (∀ z, error P m e f i z = f i z - e i z) ∧
    Var[error P m e f i; μ] = 4 := by
  have eq (z) : error P m e f i z = f i z - e i z := by
    rw [error,full idemp rank,Pi.add_apply]
    ring
  refine ⟨eq,?_⟩
  have mem : MemLp (error P m e f i) 2 μ := by
    rw [funext eq]
    exact (h.fresh i).sub (h.old i)
  have mean : (∫ z, error P m e f i z ∂μ) = 0 := by
    simp_rw [eq]
    rw [integral_sub ((h.fresh i).integrable (by norm_num)) ((h.old i).integrable (by norm_num)),
      h.mean',h.mean,sub_zero]
  rw [variance_eq_integral mem.aestronglyMeasurable.aemeasurable,mean]
  simp_rw [sub_zero,expand]
  rw [(weighted h i (P i) _).2,full idemp rank]
  have one : P = 1 := Matrix.mulVecLin_injective (by
    apply LinearMap.ext
    intro x
    simpa using full idemp rank x)
  simp [one,Matrix.one_apply]
  norm_num

theorem certificate (h : Noise μ e f 2) (m : Fin 10 → ℝ)
    (symm : Pᵀ = P) (idemp : P * P = P) (truth : m ∈ P.mulVecLin.range) :
    let cost := ∫ z, ∑ i, (error P m e f i z)^2 ∂μ
    (P.rank = 2 → cost = 24) ∧ (P.rank = 4 → cost = 28) ∧
    (P.rank = 10 → cost = 40 ∧ (∀ x, P *ᵥ x = x) ∧
      ∀ i, (∀ z, error P m e f i z = f i z - e i z) ∧ Var[error P m e f i; μ] = 4) := by
  have hm : P *ᵥ m = m := by
    obtain ⟨y,rfl⟩ := truth
    change P *ᵥ (P *ᵥ y) = P *ᵥ y
    rw [mulVec_mulVec,idemp]
  dsimp only
  rw [new_data h m symm idemp,hm]
  refine ⟨fun r => ?_,fun r => ?_,fun r => ⟨?_,full idemp r,saturated h m idemp r⟩⟩ <;>
    norm_num [r]

end Arche.Lessons.Astra.ClaimsDevProbLineNestedFivePoints2.Cost

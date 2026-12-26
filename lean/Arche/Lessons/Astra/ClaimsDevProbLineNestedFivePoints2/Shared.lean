import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevProbLineNestedFivePoints2.Shared

open Matrix MeasureTheory
noncomputable section

variable {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}

lemma trace_rank (idemp : P * P = P) : P.trace = P.rank := by
  let f := P.mulVecLin
  have comp : f.rangeRestrict ∘ₗ f.range.subtype = LinearMap.id := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    obtain ⟨x,⟨y,rfl⟩⟩ := x
    change P *ᵥ (P *ᵥ y) = P *ᵥ y
    rw [mulVec_mulVec,idemp]
  rw [← P.trace_mulVecLin_eq,← P.finrank_range_mulVecLin]
  change LinearMap.trace ℝ _ (f.range.subtype ∘ₗ f.rangeRestrict) = _
  rw [LinearMap.trace_comp_comm',comp,LinearMap.trace_id]

lemma squares (symm : Pᵀ = P) (idemp : P * P = P) (i : Fin n) :
    ∑ j, P i j ^ 2 = P i i := by
  calc
    _ = (P * Pᵀ) i i := by simp [Matrix.mul_apply,sq]
    _ = P i i := by rw [symm,idemp]

lemma full (idemp : P * P = P) (rank : P.rank = n) (x : Fin n → ℝ) : P *ᵥ x = x := by
  obtain ⟨y,rfl⟩ := (Matrix.mulVec_surjective_iff_rank_eq_card.mpr (by simpa using rank)) x
  rw [mulVec_mulVec,idemp]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {e f : Fin n → Ω → ℝ} {v : ℝ}

def error (P : Matrix (Fin n) (Fin n) ℝ) (m : Fin n → ℝ)
    (e f : Fin n → Ω → ℝ) (i : Fin n) (z : Ω) :=
  m i + f i z - (P *ᵥ (m + fun j => e j z)) i

omit [MeasurableSpace Ω] in
lemma expand (m : Fin n → ℝ) (i : Fin n) (z : Ω) :
    error P m e f i z = (m i - (P *ᵥ m) i) + f i z - ∑ j, P i j * e j z := by
  rw [error,mulVec_add,Pi.add_apply]
  simp only [mulVec,dotProduct]
  ring

theorem risk (m : Fin n → ℝ) (symm : Pᵀ = P) (idemp : P * P = P)
    (weighted : ∀ (i : Fin n) (w : Fin n → ℝ) (d : ℝ),
      Integrable (fun z => (d + f i z - ∑ j, w j * e j z)^2) μ ∧
      (∫ z, (d + f i z - ∑ j, w j * e j z)^2 ∂μ) = d^2 + v * (1 + ∑ j, w j ^ 2)) :
    (∫ z, ∑ i, (error P m e f i z)^2 ∂μ) =
      ∑ i, (m i - (P *ᵥ m) i)^2 + ((n:ℝ)+P.rank)*v := by
  simp_rw [expand]
  rw [integral_finsetSum _ (fun i _ => (weighted i (P i) _).1)]
  simp_rw [fun i => (weighted i (P i) (m i - (P *ᵥ m) i)).2,squares symm idemp]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_add_distrib,← trace_rank idemp]
  simp [trace,mul_comm]

end
end Arche.Lessons.Astra.ClaimsDevProbLineNestedFivePoints2.Shared

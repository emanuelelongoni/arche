import Arche.Lessons.Astra.ClaimsDevProbFamiliesLogisticNoBestCurve1.Opening
import Arche.Lessons.Astra.ClaimsDevProbFamiliesLogisticNoBestCurve2.Data

namespace Arche.Lessons.Astra.ProbFamilies2.Clear
open Real Filter Topology Matrix
open Arche.Lessons.Astra.ClaimsDevProbFamiliesLogisticNoBestCurve1.Opening
open Arche.Lessons.Astra.ClaimsDevProbFamiliesLogisticNoBestCurve2.Data
noncomputable section

/-- Signed rows for no at 1,2 and yes at 3,4, then yes at 1 and no at 4. -/
def added : Matrix (Fin 6) (Fin 2) ℝ :=
  !![-1,-1; -1,-2; 1,3; 1,4; 1,1; -1,-4]

lemma repaired : hasBest added := by
  rw [test]
  intro b h
  have h0 := h 0
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  norm_num [added, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h3 h4 h5
  have hb : b = 0 := by
    funext i
    fin_cases i <;> simp <;> linarith
  rw [hb, Matrix.mulVec_zero]

theorem witness :
    (∀ x ∈ ({1,2} : Set ℝ), ∀ y ∈ ({3,4} : Set ℝ), x < y) ∧
    (∀ b : ℝ, let a := -2.5*b
      1 - sigmoid (a+b) = 1/(1+exp (-1.5*b)) ∧
      1 - sigmoid (a+2*b) = 1/(1+exp (-0.5*b)) ∧
      sigmoid (a+3*b) = 1/(1+exp (-0.5*b)) ∧
      sigmoid (a+4*b) = 1/(1+exp (-1.5*b))) ∧
    (∀ c ∈ ({1.5,0.5} : Set ℝ), Tendsto (fun b : ℝ => 1/(1+exp (-c*b))) atTop (𝓝 1)) ∧
    (∀ a b, product a b < 1) ∧ StrictMono centered ∧ Tendsto centered atTop (𝓝 1) ∧
    (∀ a b, ∃ t > max b 0, product a b < centered t) ∧
    (¬ ∃ a b, ∀ x y, product x y ≤ product a b) ∧
    (∀ (n : ℕ) (Z : Matrix (Fin n) (Fin 2) ℝ),
      hasBest Z ↔ ∀ b, (∀ i, 0 ≤ (Z *ᵥ b) i) → Z *ᵥ b = 0) ∧ hasBest added := by
  refine ⟨?_,?_,?_,below,increasing,limit,?_,?_,fun _ => test,repaired⟩
  · norm_num
  · intro b
    dsimp
    rw [← sigmoid_neg, ← sigmoid_neg]
    simp only [sigmoid_def, one_div]
    ring_nf
    simp
  · intro c hc
    have hp : 0 < c := by simp at hc; rcases hc with rfl|rfl <;> norm_num
    have ht : Tendsto (fun b : ℝ => c*b) atTop atTop := tendsto_id.const_mul_atTop hp
    simpa [Function.comp_def,sigmoid_def,one_div,neg_mul] using tendsto_sigmoid_atTop.comp ht
  · intro a b
    exact ((eventually_gt_atTop (max b 0)).and
      (limit.eventually (lt_mem_nhds (below a b)))).exists
  · rintro ⟨a,b,h⟩
    obtain ⟨t,ht⟩ := (limit.eventually (lt_mem_nhds (below a b))).exists
    exact (h (-5*t/2) t).not_gt ht

end
end Arche.Lessons.Astra.ProbFamilies2.Clear

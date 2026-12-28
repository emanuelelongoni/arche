import Mathlib
namespace Arche.Lessons.Astra.ClaimsNearest1.Projection
open MeasureTheory Set Real Filter Topology
noncomputable section

open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def Best (s : Set E) (x p : E) := p ∈ s ∧ ‖x-p‖ = ⨅ q : s, ‖x-q‖

lemma unique {s : Set E} (hc : Convex ℝ s) {x p q : E}
    (h : Best s x p) (g : Best s x q) : p = q := by
  have a := (norm_eq_iInf_iff_real_inner_le_zero hc h.1).mp h.2 q g.1
  have b := (norm_eq_iInf_iff_real_inner_le_zero hc g.1).mp g.2 p h.1
  rw [← neg_sub q p, inner_neg_right] at b
  have r := inner_sub_left (𝕜 := ℝ) (x-p) (x-q) (q-p)
  rw [show x-p-(x-q) = q-p by abel,real_inner_self_eq_norm_sq] at r
  exact (sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith : ‖q-p‖ = 0))).symm

theorem angle (U : Submodule ℝ E) (x p : E) (hp : p ∈ U) :
    (Best U x p ↔ ∀ w ∈ U, ⟪x-p,w⟫_ℝ = 0) ∧
    (∀ q, Best U x p → Best U x q → p = q) := by
  refine ⟨?_,fun _ => unique U.convex⟩
  exact (and_iff_right hp).trans (U.norm_eq_iInf_iff_real_inner_eq_zero hp)

end
end Arche.Lessons.Astra.ClaimsNearest1.Projection

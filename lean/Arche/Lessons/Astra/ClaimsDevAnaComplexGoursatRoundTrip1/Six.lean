import Arche.Lessons.ComplexAnalysis.Goursat

namespace Arche.Lessons.Astra.ClaimsDevAnaComplexGoursatRoundTrip1.Six

open Arche.Lessons.ComplexAnalysis.Goursat
noncomputable section

/-- A point in a face, an open edge, or at a vertex has respectively six,
three, or one incidence slots. A point outside gets none. -/
def weight (a b c : ℝ) : ℕ :=
  if a < 0 ∨ b < 0 ∨ c < 0 then 0 else
  if a = 1 ∨ b = 1 ∨ c = 1 then 1 else
  if a = 0 ∨ b = 0 ∨ c = 0 then 3 else 6

set_option maxHeartbeats 800000 in
lemma conserve (a b c : ℝ) (s : a+b+c = 1) :
    weight (2*a-1) (2*b) (2*c) + weight (2*a) (2*b-1) (2*c) +
    weight (2*a) (2*b) (2*c-1) + weight (1-2*a) (1-2*b) (1-2*c) =
    weight a b c := by
  unfold weight
  grind

def repr (T : Tri) (a b c : ℝ) := a • T.x + b • T.y + c • T.z

lemma coords (T : Tri) (p : ℂ) (h : p ∈ T.K) :
    ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a+b+c = 1 ∧ repr T a b c = p := by
  let S : Set ℂ := {z | ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a+b+c = 1 ∧ repr T a b c = z}
  have init : ({T.x,T.y,T.z} : Set ℂ) ⊆ S := by
    simp only [Set.insert_subset_iff,Set.singleton_subset_iff]
    exact ⟨⟨1,0,0,by simp [repr]⟩,⟨0,1,0,by simp [repr]⟩,⟨0,0,1,by simp [repr]⟩⟩
  have cv : Convex ℝ S := by
    rintro _ ⟨a,b,c,ha,hb,hc,hs,rfl⟩ _ ⟨d,e,f,hd,he,hf,ht,rfl⟩ r s hr hk hrs
    refine ⟨r*a+s*d,r*b+s*e,r*c+s*f,by positivity,by positivity,by positivity,?_,?_⟩
    · linarith [congrArg (r * ·) hs,congrArg (s * ·) ht]
    · unfold repr
      module
  exact convexHull_min init cv h

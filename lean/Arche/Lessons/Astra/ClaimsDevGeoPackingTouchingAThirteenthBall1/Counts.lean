import Arche.Lessons.Packing.Delsarte

namespace Arche.Lessons.Astra.ClaimsDevGeoPackingTouchingAThirteenthBall1.Counts
open Arche.Lessons.Packing.Delsarte Arche.Lessons.Packing.Roots Finset

def score : Root → ℤ
  | .inl p => signed p 0 + signed p 1
  | .inr s => signs s.val 0 + signs s.val 1 + 1

def count (k : ℤ) := (univ.filter fun p => score p = k).card

def v : Fin 8 → ℝ := ![1, 1, 0, 0, 0, 0, 0, 0]

lemma inRoots : ∃ p, root p = v := by
  obtain ⟨p,hp⟩ := (signedRange ![1, 1, 0, 0, 0, 0, 0, 0]).mp (by unfold D Q; decide +kernel)
  refine ⟨.inl p, ?_⟩
  funext i
  simp only [root, hp]
  fin_cases i <;> norm_num [v]

lemma dot (p : Root) : v ⬝ᵥ root p = (score p : ℝ) := by
  have e : v ⬝ᵥ root p = root p 0 + root p 1 := by
    simp [dotProduct, v, Fin.sum_univ_succ]
  rw [e]
  cases p <;> simp [root, score]
  ring

noncomputable def frequency (t : ℝ) :=
  (univ.filter fun p => v ⬝ᵥ root p = t).card

lemma frequency_cast (k : ℤ) : frequency (k : ℝ) = count k := by
  unfold frequency count
  congr 1
  apply filter_congr
  intro p _
  simp [dot]

set_option maxHeartbeats 1500000 in
lemma table : count 2 = 1 ∧ count 1 = 56 ∧ count 0 = 126 ∧
    count (-1) = 56 ∧ count (-2) = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- Claim m8. The 240 indices represent distinct vectors of squared length two.
The vector with ones in the first two places is itself in this family. -/
theorem certificate :
    Fintype.card Root = 240 ∧ Function.Injective root ∧
    (∀ p, root p ⬝ᵥ root p = 2) ∧ (∃ p, root p = v) ∧
    frequency 2 = 1 ∧ frequency 1 = 56 ∧ frequency 0 = 126 ∧
    frequency (-1) = 56 ∧ frequency (-2) = 1 := by
  refine ⟨card_root, root_injective, fun p => (root_mem p).2, inRoots, ?_⟩
  have h := table
  simp only [← frequency_cast] at h
  norm_num at h
  exact h

end Arche.Lessons.Astra.ClaimsDevGeoPackingTouchingAThirteenthBall1.Counts

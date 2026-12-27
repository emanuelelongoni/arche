import Mathlib
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevAnaContractLagrangePriceOfAFence1.Garden
open Set

def cost (x y : ℝ) := (x-3)^2 + (y-1)^2

lemma best (t : ℝ) (ht : t ≤ 1) :
    cost (2+t) 1 = (1-t)^2 ∧
    ∀ x y, x ≤ 2+t → y ≤ 2 → (1-t)^2 ≤ cost x y ∧
      (cost x y = (1-t)^2 ↔ x = 2+t ∧ y = 1) := by
  unfold cost
  refine ⟨by ring,?_⟩
  intro x y hx _
  have a : (1-t)^2 ≤ (x-3)^2 := by
    nlinarith [mul_nonneg (show 0 ≤ 2+t-x by linarith) (show 0 ≤ 4-t-x by linarith)]
  refine ⟨by nlinarith [sq_nonneg (y-1)],?_,?_⟩
  · intro h
    have hy : y = 1 := by nlinarith [sq_nonneg (y-1)]
    exact ⟨by nlinarith [sq_nonneg (2+t-x),mul_nonneg (show 0 ≤ 2+t-x by linarith) (sub_nonneg.mpr ht)],hy⟩
  · rintro ⟨rfl,rfl⟩
    ring

theorem certificate :
    cost 2 1 = 1 ∧
    (∀ x y, x ≤ 2 → y ≤ 2 → 1 ≤ cost x y ∧ (cost x y = 1 ↔ x = 2 ∧ y = 1)) ∧
    (∀ t : ℝ, t ≤ 1 → IsLeast {v | ∃ x y, x ≤ 2+t ∧ y ≤ 2 ∧ cost x y = v} ((1-t)^2)) ∧
    HasDerivAt (fun t : ℝ => (1-t)^2) (-2) 0 := by
  refine ⟨by norm_num [cost],by simpa using (best 0 (by norm_num)).2,?_,?_⟩
  · intro t ht
    refine ⟨⟨2+t,1,le_rfl,by norm_num,(best t ht).1⟩,?_⟩
    rintro _ ⟨x,y,h,k,rfl⟩
    exact ((best t ht).2 x y h k).1
  · simpa using! (((hasDerivAt_id' (0:ℝ)).const_sub 1).pow 2)
end Arche.Lessons.Astra.ClaimsDevAnaContractLagrangePriceOfAFence1.Garden

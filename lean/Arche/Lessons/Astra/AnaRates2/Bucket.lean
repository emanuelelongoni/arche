import Mathlib

namespace Arche.Lessons.Astra.AnaRates2.Bucket
open Set
noncomputable section

def f (y : ℝ) : ℝ := -2 * Real.sqrt |y|
def x (t : ℝ) : ℝ := if t ≤ 1 then (1 - t)^2 else 0

private theorem left (t : ℝ) (ht : t ≤ 1) :
    HasDerivWithinAt x (f (x t)) (Iic 1) t := by
  have h : HasDerivAt (fun s : ℝ => (1 - s)^2) (f (x t)) t := by
    rw [show f (x t) = -2 * (1 - t) by
      simp [x, ht, f, abs_of_nonneg (sq_nonneg (1-t)), Real.sqrt_sq (sub_nonneg.mpr ht)]]
    convert ((hasDerivAt_id' t).const_sub (1 : ℝ)).pow 2 using 1
    norm_num
  exact h.hasDerivWithinAt.congr_of_mem (fun s hs => ite_eq_left (mem_Iic.mp hs)) ht

private theorem right (t : ℝ) (ht : 1 ≤ t) :
    HasDerivWithinAt x (f (x t)) (Ici 1) t := by
  have stop : ∀ s ∈ Ici (1 : ℝ), x s = 0 := by
    intro s hs
    rcases (mem_Ici.mp hs).eq_or_lt with h|h
    · simp [x, ← h]
    · simp [x, not_le.mpr h]
  rw [stop t ht, show f 0 = 0 by simp [f]]
  exact (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt.congr_of_mem stop ht

theorem bucket : Continuous f ∧ (∀ t : ℝ, 0 ≤ t → HasDerivAt x (f (x t)) t) ∧
    f (x 0) = -2 ∧ f (x 1) = 0 := by
  refine ⟨by unfold f; fun_prop, ?_, by norm_num [f,x], by norm_num [f,x]⟩
  intro t _
  rcases lt_trichotomy t 1 with h|h|h
  · exact (left t h.le).hasDerivAt (Iic_mem_nhds h)
  · subst t
    apply ((left 1 le_rfl).union (right 1 le_rfl)).hasDerivAt
    simp
  · exact (right t h.le).hasDerivAt (Ici_mem_nhds h)

end
end Arche.Lessons.Astra.AnaRates2.Bucket

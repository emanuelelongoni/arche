import Arche.Lessons.Simplicial.Brouwer


namespace Arche.Lessons.Astra.TopSimplicialHomology1.Antipode

open Metric Arche.Lessons.Simplicial.Brouwer

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

theorem certificate (n : ℕ) (_hn : 1 ≤ n) :
    ¬ ∃ r : closedBall (0 : E n) 1 → sphere (0 : E n) 1,
      Continuous r ∧ ∀ x, x.val ∈ sphere (0 : E n) 1 → (r x).val = x.val := by
  rintro ⟨r,hr,fix⟩
  have unit (x) : ‖(r x).val‖ = 1 := mem_sphere_zero_iff_norm.mp (r x).property
  have lands (x) : -(r x).val ∈ closedBall (0 : E n) 1 := by
    rw [mem_closedBall_zero_iff,norm_neg,unit]
  obtain ⟨x,h⟩ := brouwer (C := closedBall (0 : E n) 1) ⟨0,by simp⟩
    (isCompact_closedBall _ _) (convex_closedBall _ _)
    (fun x => ⟨_,lands x⟩) ((continuous_subtypeVal.comp hr).neg.subtype_mk lands)
  have e : -(r x).val = x.val := congrArg Subtype.val h
  have boundary : ‖x.val‖ = 1 := by rw [← e,norm_neg,unit]
  rw [fix x (mem_sphere_zero_iff_norm.mpr boundary)] at e
  have twice : (2 : ℝ) • x.val = 0 := by
    rw [two_smul,← neg_eq_iff_add_eq_zero]
    exact e
  have vanishes := (smul_eq_zero.mp twice).resolve_left two_ne_zero
  rw [vanishes,norm_zero] at boundary
  exact zero_ne_one boundary

end Arche.Lessons.Astra.TopSimplicialHomology1.Antipode

import Arche.Lessons.Astra.ClaimsDevTopIntersectionsPoincareHopfCalmPlaces2.Flat

namespace Arche.Lessons.Astra.ClaimsDevTopIntersectionsPoincareHopfCalmPlaces2.OneCorner

open Arche.Lessons.VectorFields.Surfaces
open Flat

private theorem at_start (b : Bool) (i j : Fin 3)
    (e : glue b (false,i) (corner false i) = corner true j) :
    (flat b).cls (false,i) = (flat b).cls (true,j) := by
  apply Quotient.sound
  exact Relation.EqvGen.rel _ _ (show (flat b).Glued (false,i) (true,j) from
    ⟨(false,i), rfl, rfl, left_mem_segment ℝ _ _, e⟩)

private theorem at_end (b : Bool) (i j : Fin 3)
    (e : glue b (false,i) (corner false (i+1)) = corner true j) :
    (flat b).cls (false,i+1) = (flat b).cls (true,j) := by
  apply Quotient.sound
  exact Relation.EqvGen.rel _ _ (show (flat b).Glued (false,i+1) (true,j) from
    ⟨(false,i), rfl, rfl, right_mem_segment ℝ _ _, e⟩)

@[instance_reducible] noncomputable def single (b : Bool) : Unique (flat b).Corner where
  default := (flat b).cls (false,0)
  uniq := by
    have h01 := at_start b 0 1 (by simp [glue, corner])
    have h10 : (flat b).cls (false,1) = (flat b).cls (true,0) :=
      at_end b 0 0 (by simp [glue, corner])
    have h20 := at_start b 2 0 (by simp [glue, corner])
    have h02 : (flat b).cls (false,0) = (flat b).cls (true,2) :=
      at_end b 2 2 (by simp [glue, corner, show (2 : Fin 3) + 1 = 0 by decide])
    have h : (flat b).cls (false,1) = (flat b).cls (false,0) := by
      cases b
      · exact (at_start false 1 2 (by simp [glue, corner])).trans h02.symm
      · exact (at_start true 1 1 (by simp [glue, corner])).trans h01.symm
    intro c
    refine Quotient.inductionOn c ?_
    rintro ⟨t,k⟩
    change (flat b).cls (t,k) = (flat b).cls (false,0)
    cases t <;> fin_cases k
    · rfl
    · exact h
    · exact h20.trans (h10.symm.trans h)
    · exact h10.symm.trans h
    · exact h01.symm
    · exact h02.symm

end Arche.Lessons.Astra.ClaimsDevTopIntersectionsPoincareHopfCalmPlaces2.OneCorner

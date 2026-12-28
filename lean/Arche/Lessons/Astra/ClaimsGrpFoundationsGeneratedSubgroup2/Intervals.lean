import Mathlib


namespace Arche.Lessons.Astra.ClaimsGrpFoundationsGeneratedSubgroup2.Intervals

open Set

def around := {I : Set ℝ | (∃ a b, I = Ioo a b) ∧ Icc 0 1 ⊆ I}

theorem no_smallest_interval :
    ⋂₀ around = Icc 0 1 ∧ ¬ ∃ I, IsLeast around I := by
  have e : ⋂₀ around = Icc 0 1 := by
    refine Subset.antisymm ?_ (subset_sInter fun I h => h.2)
    intro x hx
    constructor
    · by_contra! h
      have mem : Ioo x 2 ∈ around :=
        ⟨⟨_,_,rfl⟩,fun y hy => ⟨lt_of_lt_of_le h hy.1,lt_of_le_of_lt hy.2 (by norm_num)⟩⟩
      exact lt_irrefl _ ((mem_sInter.mp hx _ mem).1)
    · by_contra! h
      have mem : Ioo (-1) x ∈ around :=
        ⟨⟨_,_,rfl⟩,fun y hy => ⟨lt_of_lt_of_le (by norm_num) hy.1,lt_of_le_of_lt hy.2 h⟩⟩
      exact lt_irrefl _ ((mem_sInter.mp hx _ mem).2)
  refine ⟨e,?_⟩
  rintro ⟨I,⟨⟨a,b,rfl⟩,sub⟩,least⟩
  have le : Ioo a b ⊆ Icc (0:ℝ) 1 := e ▸ subset_sInter least
  have zero := sub (left_mem_Icc.mpr zero_le_one)
  obtain ⟨x,ax,x0⟩ := exists_between zero.1
  exact x0.not_ge (le ⟨ax,x0.trans zero.2⟩).1

end Arche.Lessons.Astra.ClaimsGrpFoundationsGeneratedSubgroup2.Intervals

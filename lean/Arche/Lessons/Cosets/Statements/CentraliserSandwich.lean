import Mathlib

namespace Arche.Lessons.Cosets.Statements.CentraliserSandwich

open Subgroup

variable {G : Type*} [Group G]

/-- Source: grp.cosets.centraliser-sandwich. -/
theorem centraliserSandwich (x : G) :
    let C := centralizer ({x} : Set G)
    center G ≤ C ∧ x ∈ C ∧ closure ((center G : Set G) ∪ {x}) ≤ C ∧
      (C = ⊤ ↔ x ∈ center G) ∧
      (x ∉ center G → center G < C ∧ C < ⊤) ∧
      (¬ IsMulCommutative G → center G < C) := by
  dsimp only
  have incl := center_le_centralizer ({x} : Set G)
  have self : x ∈ centralizer ({x} : Set G) := mem_centralizer_singleton_iff.mpr (Commute.refl x)
  have whole : centralizer ({x} : Set G) = ⊤ ↔ x ∈ center G := by
    rw [centralizer_eq_top_iff_subset, Set.singleton_subset_iff]
    rfl
  have strict (hx : x ∉ center G) : center G < centralizer ({x} : Set G) :=
    lt_of_le_of_ne incl (fun eq => hx (eq.symm ▸ self))
  refine ⟨incl, self, ?_, whole, fun hx => ⟨strict hx, lt_top_iff_ne_top.mpr (hx ∘ whole.mp)⟩, ?_⟩
  · exact (closure_le _).mpr (Set.union_subset incl (Set.singleton_subset_iff.mpr self))
  · intro nonabelian
    by_cases hx : x ∈ center G
    · rw [whole.mpr hx]
      exact lt_top_iff_ne_top.mpr (nonabelian ∘ center_eq_top_iff.mp)
    · exact strict hx

end Arche.Lessons.Cosets.Statements.CentraliserSandwich

import Arche.Lessons.Simplicial.Cone

namespace Arche.Lessons.Astra.ClaimsDevTopSimplicialTorusSevenTowns2.Shell
open Arche.Lessons.Simplicial.Chains Arche.Lessons.Simplicial.Cone

def rim : Finset (Fin 4) := {1,2,3}

/-- All faces except the solid tetrahedron and the removed triangle. -/
def rest : Complex (Fin 4) where
  faces := {s | ¬ rim ⊆ s}
  empty := by change ¬ rim ⊆ ∅; decide
  down := fun h sub inc => h (inc.trans sub)

theorem missing :
    (∀ s : Finset (Fin 4), s ∈ rest.faces ↔ s ≠ Finset.univ ∧ s ≠ rim) ∧
    Apex rest 0 ∧ Subsingleton (H ℤ rest false 2) := by
  have h : Apex rest 0 := by
    intro s hs
    change ¬ rim ⊆ insert 0 s
    intro sub
    apply hs
    intro i hi
    exact (Finset.mem_insert.mp (sub hi)).resolve_left (by
      rintro rfl
      exact (by decide : (0 : Fin 4) ∉ rim) hi)
  refine ⟨?_,h,(contraction ℤ h 0).2⟩
  change ∀ s : Finset (Fin 4), ¬ rim ⊆ s ↔ s ≠ Finset.univ ∧ s ≠ rim
  decide

end Arche.Lessons.Astra.ClaimsDevTopSimplicialTorusSevenTowns2.Shell

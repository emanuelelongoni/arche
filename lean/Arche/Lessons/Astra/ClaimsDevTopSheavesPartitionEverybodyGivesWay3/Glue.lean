import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevTopSheavesPartitionEverybodyGivesWay3.Glue
open TopologicalSpace

theorem glue {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (U : Fin 3 → Opens X) (cover : ⨆ i, U i = ⊤)
    (g : Fin 3 → X → Y) (cont : ∀ i, Continuous (g i))
    (agree : ∀ i j x, x ∈ U i → x ∈ U j → g i x = g j x) :
    ∃ h : X → Y, Continuous h ∧ ∀ i x, x ∈ U i → h x = g i x := by
  have covered : ∀ x : X, ∃ i, x ∈ U i := by
    intro x
    rw [← Opens.mem_iSup, cover]
    trivial
  choose index hi using covered
  let h := fun x => g (index x) x
  have eq : ∀ i x, x ∈ U i → h x = g i x :=
    fun i x hx => agree _ _ _ (hi x) hx
  refine ⟨h, continuous_iff_continuousAt.mpr (fun x => ?_), eq⟩
  exact (cont (index x)).continuousAt.congr
    (Filter.eventually_of_mem ((U (index x)).isOpen.mem_nhds (hi x))
      (fun y hy => (eq (index x) y hy).symm))

end Arche.Lessons.Astra.ClaimsDevTopSheavesPartitionEverybodyGivesWay3.Glue

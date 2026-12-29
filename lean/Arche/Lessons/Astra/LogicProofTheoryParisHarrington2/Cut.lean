import Arche.Lessons.Astra.LogicProofTheoryParisHarrington2.Symbol
import Arche.Lessons.Astra.LogicProofTheoryParisHarrington2.Compact

namespace Arche.Lessons.Astra.LogicProofTheoryParisHarrington2.Cut
noncomputable section
open Arche.Lessons.OrdinalsAndArithmetic.Shared
open Arche.Lessons.Astra.LogicProofTheoryParisHarrington1.Shared
open Arche.Lessons.Astra.LogicProofTheoryParisHarrington2.Shared
open Arche.Lessons.Next.N7Ramsey.Infinite
open Arche.Lessons.Astra.LogicProofTheoryParisHarrington2

example : R 1 1 1 = 1 := by
  obtain ⟨hit,first⟩ := least (show Valid 1 1 1 from ⟨le_rfl,le_rfl,le_rfl⟩)
  have one : Forces 1 1 1 1 := by
    intro f
    refine ⟨{1},by simp,by simp,⟨by simp,by simp⟩,0,fun _ _ _ => Subsingleton.elim _ _⟩
  have le : R 1 1 1 ≤ 1 := le_of_not_gt fun h => first 1 h one
  obtain ⟨S,sub,_,⟨ne,_⟩,_⟩ := hit (fun _ => 0)
  obtain ⟨x,hx⟩ := ne
  exact le_antisymm le ((Finset.mem_Icc.mp (sub hx)).1.trans (Finset.mem_Icc.mp (sub hx)).2)

theorem certificate :
    (∃ P : Sym 4, Describes P) ∧
    ∀ P q : Sym 4, Describes P → Often q → Below P q :=
  ⟨Symbol.symbol_exists,Compact.compact⟩

end
end Arche.Lessons.Astra.LogicProofTheoryParisHarrington2.Cut

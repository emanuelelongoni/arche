import Arche.Lessons.Astra.PermutationsGeneratorsOfSn1.Shared
import Arche.Lessons.CertFour.PermCycles.Transpositions


namespace Arche.Lessons.Astra.PermutationsGeneratorsOfSn1.Cycles

open Equiv Equiv.Perm Subgroup Shared
open Arche.Lessons.CertFour.PermCycles.Transpositions

theorem certificate {n : ℕ} [NeZero n] (hn : 2 ≤ n) : Generates n := by
  have hall : closure {σ : Perm (Fin n) | σ.IsSwap} = ⊤ := by
    apply top_unique
    intro σ _
    obtain ⟨_,_,L,hL,rfl,_⟩ := (followEachPoint.2.1 (by omega : 1 ≤ n)).1 σ
    exact Subgroup.list_prod_mem _ fun τ hτ => subset_closure (hL τ hτ)
  apply fromSpokes
  apply top_unique
  rw [← hall, closure_le]
  rintro _ ⟨a,b,_,rfl⟩
  exact trade a b

end Arche.Lessons.Astra.PermutationsGeneratorsOfSn1.Cycles

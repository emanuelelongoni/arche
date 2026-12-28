import Arche.Lessons.Simplicial.Skeleton
import Arche.Lessons.Simplicial.Components

namespace Arche.Lessons.Astra.ClaimsDevTopSimplicialBoundaryNoRim1.Shells
open Arche.Lessons.Simplicial.Chains Arche.Lessons.Simplicial.Components
open Arche.Lessons.Simplicial.Skeleton
open Finset
noncomputable section

/-- The chain index counts vertices, and the flag false means ordinary homology. -/
abbrev K := sk 5 2

abbrev connected : Unique (Parts (edge K)) := by
  let a : Vertex K := ⟨0, by change ({0} : Finset (Fin 5)).card ≤ 2+1; simp⟩
  refine ⟨⟨part _ a⟩, ?_⟩
  intro p
  induction p using Quotient.inductionOn with
  | _ x =>
    change part _ x = part _ a
    by_cases e : x = a
    · rw [e]
    apply Quotient.sound
    apply Relation.EqvGen.rel
    refine ⟨e, ?_⟩
    change ({x.val,a.val} : Finset (Fin 5)).card ≤ 2+1
    exact (card_insert_le _ _).trans (by simp)

lemma zero : Nonempty (H ℤ K false 1 ≃ₗ[ℤ] ℤ) := by
  let _ := connected
  exact ⟨(homologyBasis ℤ K).equivFun.trans (LinearEquiv.funUnique _ _ _)⟩

lemma one : Subsingleton (H ℤ K false 2) :=
  (skeleton ℤ (n := 5) 2 (by decide)).1 2 (by decide)

lemma two : Nonempty (H ℤ K false 3 ≃ₗ[ℤ] (Fin 4 → ℤ)) := by
  obtain ⟨B⟩ := (skeleton ℤ (n := 5) 2 (by decide)).2
  exact ⟨B.equivFun⟩

def shell (i : Fin 5) := d ℤ (basis ℤ (univ.erase i))

lemma shell_mem (i : Fin 5) : shell i ∈ Z ℤ K false 3 := by
  constructor
  · apply small ℤ 2
    have h := basis_mem ℤ (K := simplex univ) (s := univ.erase i) (subset_univ _)
    rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin] at h
    exact d_mem ℤ (k := 4) h
  · apply LinearMap.mem_ker.mpr
    exact CliffordAlgebra.contractLeft_contractLeft _ _

def tetra : Fin 5 → List (Fin 5) :=
  ![[1,2,3,4], [0,2,3,4], [0,1,3,4], [0,1,2,4], [0,1,2,3]]

lemma signs (i : Fin 5) : basis ℤ (univ.erase i) = word ℤ (tetra i) := by
  have f : ∀ j : Fin 5, univ.erase j = (tetra j).toFinset := by decide +kernel
  have s : ∀ j : Fin 5, (tetra j).SortedLT := by decide +kernel
  rw [canonical, ordered, List.ofFn_eq_map, listMap_orderEmbOfFin_finRange, f i,
    (s i).sort_toFinset]

lemma relation : shell 0 - shell 1 + shell 2 - shell 3 + shell 4 = 0 := by
  have e : d ℤ (word ℤ ([0,1,2,3,4] : List (Fin 5))) =
      basis ℤ (univ.erase (0 : Fin 5)) - basis ℤ (univ.erase 1) +
      basis ℤ (univ.erase 2) - basis ℤ (univ.erase 3) + basis ℤ (univ.erase 4) := by
    simp only [signs]
    change _ = word ℤ [1,2,3,4] - word ℤ [0,2,3,4] + word ℤ [0,1,3,4] -
      word ℤ [0,1,2,4] + word ℤ [0,1,2,3]
    simp only [word, d_join, d_one, mul_zero, sub_zero, mul_sub]
    abel
  unfold shell
  rw [← map_sub, ← map_add, ← map_sub, ← map_add, ← e]
  exact CliffordAlgebra.contractLeft_contractLeft _ _

/-- Each cone face adds the chosen vertex to a triple of the other four. -/
theorem certificate :
    Nonempty (H ℤ K false 1 ≃ₗ[ℤ] ℤ) ∧ Subsingleton (H ℤ K false 2) ∧
    Nonempty (H ℤ K false 3 ≃ₗ[ℤ] (Fin 4 → ℤ)) ∧
    (∀ a : Fin 5, Fintype.card (idx a 2) = 4 ∧
      ∃ B : Module.Basis (idx a 2) ℤ (Z ℤ K false 3),
        ∀ s, (B s).val = d ℤ (basis ℤ (coneFace a 2 s))) ∧
    (∀ i, shell i ∈ Z ℤ K false 3) ∧
    shell 0 - shell 1 + shell 2 - shell 3 + shell 4 = 0 := by
  refine ⟨zero, one, two, ?_, shell_mem, relation⟩
  intro a
  refine ⟨?_, Module.Basis.mk (independent ℤ a 2) (spanning ℤ a 2), ?_⟩
  · unfold idx
    rw [Fintype.card_coe, card_powersetCard, card_erase_of_mem (mem_univ _), card_univ,
      Fintype.card_fin]
    decide
  · intro s
    exact congrArg Subtype.val (Module.Basis.mk_apply (independent ℤ a 2) (spanning ℤ a 2) s)

end
end Arche.Lessons.Astra.ClaimsDevTopSimplicialBoundaryNoRim1.Shells

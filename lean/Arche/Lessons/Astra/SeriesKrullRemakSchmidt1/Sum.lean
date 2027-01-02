import Mathlib
import Arche.Lessons.GroupSeries.RemakCentralAutomorphisms
import Arche.Lessons.Astra.SeriesIndecomposableGroups1.Chain
namespace Arche.Lessons.Astra.SeriesKrullRemakSchmidt1.Sum
open Arche.Lessons.GroupSeries.Defs Arche.Lessons.GroupSeries.RemakDecompositionTools
open Arche.Lessons.GroupSeries.RemakCentralAutomorphisms Arche.Lessons.GroupSeries.CompositionSeriesChainConditions
open Arche.Lessons.Astra.SeriesIndecomposableGroups1.Chain
variable {G : Type*} [Group G]

theorem certificate {s : ℕ} (f : Fin s → G →* G)
    (hc : ∀ i j, i ≠ j → ∀ x y, f i x * f j y = f j y * f i x) :
    ∃ g : G →* G, (∀ x, g x = (List.ofFn fun i => f i x).prod) ∧
      (∀ (σ : Equiv.Perm (Fin s)) x, g x = (List.ofFn fun i => f (σ i) x).prod) ∧
      ((∀ i, NormalEnd (f i)) → NormalEnd g) ∧
      (Indecomposable G → MaxOn G Subgroup.Normal → MinOn G Subgroup.Normal →
       (∀ i, NormalEnd (f i)) → Function.Bijective g → ∃ i, Function.Bijective (f i)) := by
  obtain ⟨g,hg,hn⟩ := exists_sum f hc
  refine ⟨g,hg,?_,hn,fun hd a b norm bij => exists_bijective hd a b f hc norm ?_⟩
  · intro σ x
    rw [hg]
    apply (σ.ofFn_comp_perm (fun i => f i x)).symm.prod_eq'
    rw [List.pairwise_iff_get]
    intro i j hij
    simp only [List.get_eq_getElem,List.getElem_ofFn]
    apply hc
    intro e
    have eq := congrArg Fin.val e
    exact hij.ne (Fin.ext eq)
  · simpa only [← hg] using bij

end Arche.Lessons.Astra.SeriesKrullRemakSchmidt1.Sum

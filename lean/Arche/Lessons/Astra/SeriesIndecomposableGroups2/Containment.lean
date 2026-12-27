import Arche.Lessons.GroupSeries.Defs
import Arche.Lessons.Homomorphisms.SimpleGroups
import Mathlib
namespace Arche.Lessons.Astra.SeriesIndecomposableGroups2.Containment
open Arche.Lessons.GroupSeries.Defs
open Arche.Lessons.Homomorphisms.SimpleGroups (existsMaximalNormalByLargestOrder)
open scoped Pointwise

theorem certificate (G : Type*) [Group G] [Finite G]
    (h : ∃! M : Subgroup G, MaximalNormal M) :
    (∀ H K : Subgroup G, H.Normal → K.Normal → H ≠ ⊤ → K ≠ ⊤ →
      (H : Set G) * (K : Set G) ≠ Set.univ) ∧ Indecomposable G := by
  obtain ⟨M,hm,uniq⟩ := h
  have inside (N : Subgroup G) [N.Normal] (hn : N ≠ ⊤) : N ≤ M := by
    obtain ⟨L,i,m⟩ := existsMaximalNormalByLargestOrder N hn
    exact i.trans (uniq L m).le
  have proper (H K : Subgroup G) (a : H.Normal) (b : K.Normal) (u : H ≠ ⊤) (v : K ≠ ⊤) :
      (H : Set G) * (K : Set G) ≠ Set.univ := by
    intro eq
    apply hm.2.1
    apply top_unique
    intro x _
    have hx : x ∈ (H : Set G) * (K : Set G) := eq.symm ▸ Set.mem_univ x
    obtain ⟨y,hy,z,hz,rfl⟩ := Set.mem_mul.mp hx
    exact M.mul_mem (inside H u hy) (inside K v hz)
  refine ⟨proper,?_,?_⟩
  · by_contra! hs
    exact hm.2.1 (top_unique (fun x _ => (Subsingleton.elim (1:G) x) ▸ M.one_mem))
  · rintro ⟨H,K,hH,hK,a,b,s,d⟩
    have u : H ≠ ⊤ := fun e => hK (by simpa [e] using d)
    have v : K ≠ ⊤ := fun e => hH (by simpa [e] using d)
    apply proper H K a b u v
    rw [← Subgroup.mul_normal,s,Subgroup.coe_top]
end Arche.Lessons.Astra.SeriesIndecomposableGroups2.Containment

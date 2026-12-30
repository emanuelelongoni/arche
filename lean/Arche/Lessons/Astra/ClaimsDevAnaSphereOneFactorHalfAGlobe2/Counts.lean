import Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe2.Split

/-! The three requested spaces are spaces of functions after restriction. -/

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe2.Counts

open MvPolynomial Module
open Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe2.Shared (E S)

set_option maxHeartbeats 600000

open Spaces Quartics Quadratics Split


abbrev Ambient := restrictTotalDegree (Fin 3) ℂ 2

def components : Ambient ≃ₗ[ℂ] H 0 × H 1 × H 2 where
  toFun p := (⟨homogeneousComponent 0 p.val, homogeneousComponent_isHomogeneous _ _⟩,
    ⟨homogeneousComponent 1 p.val, homogeneousComponent_isHomogeneous _ _⟩,
    ⟨homogeneousComponent 2 p.val, homogeneousComponent_isHomogeneous _ _⟩)
  invFun u := ⟨u.1.val + u.2.1.val + u.2.2.val, by
    apply (mem_restrictTotalDegree _ _ _).mpr
    exact (totalDegree_add _ _).trans (max_le
      ((totalDegree_add _ _).trans (max_le
        ((mem_homogeneousSubmodule _ _ |>.mp u.1.property).totalDegree_le.trans (by decide))
        ((mem_homogeneousSubmodule _ _ |>.mp u.2.1.property).totalDegree_le.trans (by decide))))
      (mem_homogeneousSubmodule _ _ |>.mp u.2.2.property).totalDegree_le)⟩
  left_inv p := Subtype.ext (Quadratics.split ((mem_restrictTotalDegree _ _ _).mp p.property))
  right_inv u := by
    rcases u with ⟨⟨a,ha⟩,⟨b,hb⟩,⟨d,hd⟩⟩
    simp [map_add, homogeneousComponent_of_mem ha, homogeneousComponent_of_mem hb,
      homogeneousComponent_of_mem hd]
  map_add' p q := by ext <;> simp
  map_smul' z p := by ext <;> simp

lemma count_ambient : finrank ℂ Ambient = 10 := by
  rw [components.finrank_eq, Module.finrank_prod, Module.finrank_prod, count, count, count]
  decide

theorem how_many_functions :
    finrank ℂ low = 9 ∧
    finrank ℂ (LinearMap.range (restrictH 4)) = 15 ∧
    finrank ℂ Quartics.harmonic = 9 ∧
    (∀ f, f ∈ low ↔ ∃ p : Poly, p.totalDegree ≤ 2 ∧ view p = f) ∧
    (∀ f, f ∈ LinearMap.range (restrictH 4) ↔
      ∃ p : Poly, p.IsHomogeneous 4 ∧ view p = f) ∧
    (∀ f, f ∈ Quartics.harmonic ↔ ∃ p : Poly, p.IsHomogeneous 4 ∧ lap p = 0 ∧ view p = f) ∧
    finrank ℂ Ambient = 10 ∧ Function.Injective (restrictH 4) ∧
    finrank ℂ (LinearMap.range (restrictH 0)) = 1 ∧
    finrank ℂ (LinearMap.range (restrictH 1)) = 3 ∧ finrank ℂ orderTwo = 5 ∧
    (∀ f ∈ LinearMap.range (restrictH 4), ∃ u v w, u ∈ Quartics.harmonic ∧ v ∈ orderTwo ∧
      w ∈ LinearMap.range (restrictH 0) ∧ f = u + (v+w)) := by
  refine ⟨count_low,?_,dimension,?_,?_,mem_harmonic,count_ambient,injective _,?_,?_,count_two,
    fun _ hf => split_four hf⟩
  · rw [LinearMap.finrank_range_of_inj (injective _), count]; decide
  · intro f
    simp only [low, Submodule.mem_map, mem_restrictTotalDegree]
  · intro f
    exact ⟨fun ⟨p,hp⟩ => ⟨p.val,p.property,hp⟩,fun ⟨p,hp,he⟩ => ⟨⟨p,hp⟩,he⟩⟩
  · rw [LinearMap.finrank_range_of_inj (injective _), count]; decide
  · rw [LinearMap.finrank_range_of_inj (injective _), count]; decide

end Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe2.Counts

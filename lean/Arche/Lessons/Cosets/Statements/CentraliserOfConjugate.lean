import Mathlib

namespace Arche.Lessons.Cosets.Statements.CentraliserOfConjugate

open Subgroup
open scoped Cardinal

variable {G : Type*} [Group G]

private theorem transport (e : G ≃* G) (S : Set G) :
    centralizer (e '' S) = (centralizer S).map e.toMonoidHom := by
  apply le_antisymm _ (map_centralizer_le_centralizer_image S e.toMonoidHom)
  intro x hx
  refine ⟨e.symm x, mem_centralizer_iff.mpr (fun s hs => e.injective ?_), e.apply_symm_apply x⟩
  simpa only [map_mul, e.apply_symm_apply] using mem_centralizer_iff.mp hx (e s) ⟨s, hs, rfl⟩

/-- Source: grp.cosets.centraliser-of-conjugate. -/
theorem centraliserOfConjugate (g x : G) (S : Set G) :
    let e := MulAut.conj g
    let C := centralizer ({x} : Set G)
    let D := centralizer ({e x} : Set G)
    D = C.map e.toMonoidHom ∧
      centralizer (e '' S) = (centralizer S).map e.toMonoidHom ∧
      Nonempty (C ≃* D) ∧ #(G ⧸ C) = #(G ⧸ D) := by
  dsimp only
  let e := MulAut.conj g
  let C := centralizer ({x} : Set G)
  have he : centralizer ({e x} : Set G) = C.map e.toMonoidHom := by
    simpa only [Set.image_singleton] using transport e ({x} : Set G)
  refine ⟨he, transport e S, ?_, ?_⟩
  · rw [he]
    exact ⟨e.subgroupMap C⟩
  · rw [he]
    apply Cardinal.mk_congr
    apply Quotient.congr e.toEquiv
    intro a b
    simp only [QuotientGroup.leftRel_apply]
    change a⁻¹ * b ∈ C ↔ (e a)⁻¹ * e b ∈ C.map e.toMonoidHom
    rw [← map_inv, ← map_mul, mem_map_equiv, e.symm_apply_apply]
end Arche.Lessons.Cosets.Statements.CentraliserOfConjugate

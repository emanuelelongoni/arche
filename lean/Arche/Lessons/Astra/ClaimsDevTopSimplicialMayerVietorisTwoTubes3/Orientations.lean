import Arche.Lessons.Simplicial.ProjectivePlane

open Arche.Lessons.Simplicial.ProjectivePlane
noncomputable section

namespace Arche.Lessons.Astra.ClaimsDevTopSimplicialMayerVietorisTwoTubes3.Orientations

abbrev Cycles := LinearMap.ker (incidence (R := ℤ))
abbrev H₁ := (V ℤ × V ℤ) ⧸ LinearMap.range (faces (R := ℤ))

/-- Relative to [c,i,i+1] and [i,i+1,i+3], the two orders modulo even
permutations give signs +1 and -1, independently for all ten faces. -/
def oriented (a : V ℤ) := ∀ i, a i = 1 ∨ a i = -1

/-- The oriented edge bases are [i,i+1], [i,i+2], [c,i] in this order. -/
def small (a : V ℤ) := ∀ i, a i = 0 ∨ a i = 1 ∨ a i = -1

def star : V ℤ × V ℤ := (0,w 1)

lemma star_edges : (cycleCoord.symm star).val = (0,w 1,0) := by
  apply Prod.ext rfl
  apply Prod.ext rfl
  change spoke 0 (w (1:ℤ)) = 0
  funext i
  simp [spoke,S,w]

lemma nonzero : (Submodule.Quotient.mk star : H₁) ≠ 0 := by
  intro h
  have g : ∃ t, faces t = (0,w (1:ℤ)) := (Submodule.Quotient.mk_eq_zero _).mp h
  obtain ⟨q,hq⟩ := (relation (1:ℤ)).mp g
  omega

theorem certificate (d m : V ℤ) (hd : oriented d) (hm : oriented m) :
    Nonempty (H₁ ≃ₗ[ℤ] ZMod 2) ∧
    (cycleCoord.symm star).val = (0,w 1,0) ∧
    ∃ x : Cycles,
      cycleCoord.symm (faces (d,m)) = (2:ℤ) • x ∧
      small x.val.1 ∧ small x.val.2.1 ∧ small x.val.2.2 ∧
      cycleCoord x ∉ LinearMap.range (faces (R := ℤ)) ∧
      (Submodule.Quotient.mk (cycleCoord x) : H₁) = Submodule.Quotient.mk star := by
  let D : V ℤ := fun i => (d i + 1) / 2
  let M : V ℤ := fun i => (m i - 1) / 2
  let x := cycleCoord.symm (star + faces (D,M))
  have eq : cycleCoord x = star + faces (D,M) := LinearEquiv.apply_symm_apply _ _
  have cls : (Submodule.Quotient.mk (cycleCoord x) : H₁) = Submodule.Quotient.mk star := by
    apply (Submodule.Quotient.eq _).mpr
    exact ⟨(D,M),by rw [eq,add_sub_cancel_left]⟩
  have raw : x.val = (D+M,w 1 + L M,D-S D) := by
    unfold x
    rw [map_add,Submodule.coe_add,star_edges,rawFaces]
    simp
  refine ⟨first.1,star_edges,x,?_,?_,?_,?_,?_,cls⟩
  · apply cycleCoord.injective
    rw [LinearEquiv.apply_symm_apply,map_smul,eq]
    apply Prod.ext
    · funext i
      simp [faces,star,D,M]
      have h₁ := hd i
      have h₂ := hm i
      omega
    · funext i
      simp [faces,star,w,L,S,M]
      have h₁ := hm (i+4)
      have h₂ := hm (i+4+4+4)
      omega
  · rw [raw]
    intro i
    simp [D,M]
    have h₁ := hd i
    have h₂ := hm i
    omega
  · rw [raw]
    intro i
    simp [w,L,S,M]
    have h₁ := hm (i+4)
    have h₂ := hm (i+4+4+4)
    omega
  · rw [raw]
    intro i
    simp [S,D]
    have h₁ := hd i
    have h₂ := hd (i+4)
    omega
  · intro h
    exact nonzero (cls.symm.trans ((Submodule.Quotient.mk_eq_zero _).mpr h))

end Arche.Lessons.Astra.ClaimsDevTopSimplicialMayerVietorisTwoTubes3.Orientations

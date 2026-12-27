import Arche.Lessons.Linear.SymmetryGroupsOfSolids

namespace Arche.Lessons.Astra.ClaimsDevChemShapesOneFormOutOfThePlane1.Labels
open Arche.Lessons.Linear RotationGroupsOfSolids SymmetryGroupsOfSolids
open Matrix Equiv Equiv.Perm

/-- Labels 0, 1 and 2 denote A, B and C. The permutation assigns the
four tokens to the four positions, with the first two tokens identical. -/
def label (p : Perm (Fin 4)) (i : Fin 4) : Fin 3 := ![0,0,1,2] (p i)

private lemma unchanged (i : Fin 4) :
    (![0,0,1,2] : Fin 4 → Fin 3) (swap 0 1 i) = ![0,0,1,2] i := by
  fin_cases i <;> decide

/-- Every pair of placements is related by a rotation. Each placement
also has a mirror symmetry exchanging its two A positions. -/
theorem certificate :
    ∃ f : SymmetryGroupsOfSolids.Sym tetra ≃* Perm (Fin 4),
      (∀ g i, g.val.val *ᵥ v i = v (f g i)) ∧
      (∀ p q : Perm (Fin 4), ∃ g : SymmetryGroupsOfSolids.Sym tetra, g.val.val.det = 1 ∧
        ∀ i, label q (f g i) = label p i) ∧
      (∀ p : Perm (Fin 4), ∃ s : SymmetryGroupsOfSolids.Sym tetra,
        s.val.val = mirror (v (p.symm 0) - v (p.symm 1)) ∧
        s.val.val.det = -1 ∧ f s = swap (p.symm 0) (p.symm 1) ∧
        ∀ i, label p (f s i) = label p i) := by
  obtain ⟨_,_,f,act,mir,det,_⟩ := tetraStep
  refine ⟨f,act,?_,?_⟩
  · intro p q
    suffices ∃ r : Perm (Fin 4), sign r = 1 ∧ ∀ i, label q (r i) = label p i by
      obtain ⟨r,hr,h⟩ := this
      refine ⟨f.symm r,?_,?_⟩
      · rw [det,f.apply_symm_apply,hr]
        norm_num
      · rwa [f.apply_symm_apply]
    rcases Int.units_eq_one_or (sign (q⁻¹ * p)) with h|h
    · exact ⟨_,h,by simp [label]⟩
    refine ⟨q⁻¹ * swap 0 1 * p,?_,?_⟩
    · rw [map_mul] at h
      rw [map_mul,map_mul,sign_swap (by decide),mul_neg_one,neg_mul,h,neg_neg]
    · intro i
      simpa [label] using unchanged (p i)
  · intro p
    have ne := p.symm.injective.ne (show (0 : Fin 4) ≠ 1 by decide)
    obtain ⟨hm,hd⟩ := mir _ _ ne
    refine ⟨_,hm,hd,f.apply_symm_apply _,?_⟩
    intro i
    rw [f.apply_symm_apply]
    apply Equiv.apply_swap_eq_self
    simp only [label, p.apply_symm_apply]
    rfl

end Arche.Lessons.Astra.ClaimsDevChemShapesOneFormOutOfThePlane1.Labels

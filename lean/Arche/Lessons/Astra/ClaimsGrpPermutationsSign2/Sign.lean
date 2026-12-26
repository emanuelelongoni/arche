import Mathlib
namespace Arche.Lessons.Astra.ClaimsGrpPermutationsSign2.Sign
open Equiv Equiv.Perm Matrix
theorem matrix {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (σ : Perm ι) (M : Matrix ι ι R) (h : ∀ i, M *ᵥ Pi.single i 1 = Pi.single (σ i) 1) :
    M.det = (sign σ : ℤ) := by
  have e : M = (σ⁻¹).permMatrix R := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [h,Matrix.permMatrix_mulVec]
    ext j
    simp [Pi.single_apply,eq_comm]
    simp only [Equiv.eq_symm_apply,eq_comm (σ i)]
  rw [e,Matrix.det_permutation,sign_inv]

theorem onlySign {ι : Type*} [Fintype ι] [DecidableEq ι] (h : 2 ≤ Fintype.card ι) :
    (∀ f : Perm ι →* ℤˣ, f = 1 ∨ f = sign) ∧ (1 : Perm ι →* ℤˣ) ≠ sign := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp h
  constructor
  · intro f
    by_cases hf : ∀ x, f x = 1
    · exact Or.inl (MonoidHom.ext hf)
    push Not at hf
    obtain ⟨x,hx⟩ := hf
    right
    apply eq_sign_of_surjective_hom
    intro y
    rcases Int.units_eq_one_or y with rfl|rfl
    · exact ⟨1,map_one f⟩
    · exact ⟨x,(Int.units_eq_one_or _).resolve_left hx⟩
  · intro e
    obtain ⟨x,hx⟩ := sign_surjective (α := ι) (-1)
    rw [← e,MonoidHom.one_apply] at hx
    contradiction

end Arche.Lessons.Astra.ClaimsGrpPermutationsSign2.Sign

import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLinDetDivisionOneInFive1.FiniteRing

/-- The scalar case of the injectivity test: if multiplication by d kills
only zero, its image includes 1. -/
lemma scalar {R : Type*} [CommRing R] [Finite R] (d : R) :
    IsUnit d ↔ ¬ ∃ r : R, r ≠ 0 ∧ r * d = 0 := by
  constructor
  · rintro h ⟨r,hr,he⟩
    exact hr (h.mul_right_cancel (he.trans (zero_mul d).symm))
  · intro h
    have inj : Function.Injective (fun r => r*d) := by
      intro r s eq
      apply sub_eq_zero.mp
      by_contra ne
      exact h ⟨r-s, ne, by rw [sub_mul,sub_eq_zero]; exact eq⟩
    obtain ⟨r,hr⟩ := (Finite.injective_iff_surjective.mp inj) 1
    exact isUnit_iff_exists_inv.mpr ⟨r, (mul_comm d r).trans hr⟩

theorem certificate {R : Type*} [CommRing R] [Finite R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    Nat.card {x : Fin n → R // A.mulVec x = 0} * Nat.card (Set.range A.mulVec) =
      Nat.card (Fin n → R) ∧
    (Function.Injective A.mulVec ↔ Function.Surjective A.mulVec) ∧
    (Function.Surjective A.mulVec ↔ IsUnit A.det) ∧
    (IsUnit A.det ∨ ∃ r : R, r ≠ 0 ∧ r * A.det = 0) ∧
    ¬ (IsUnit A.det ∧ ∃ r : R, r ≠ 0 ∧ r * A.det = 0) := by
  refine ⟨?_,Finite.injective_iff_surjective,?_,?_,?_⟩
  · exact AddSubgroup.card_ker_mul_card_range A.mulVecLin.toAddMonoidHom
  · rw [Matrix.mulVec_surjective_iff_isUnit,Matrix.isUnit_iff_isUnit_det]
  · exact or_iff_not_imp_left.mpr fun h => not_not.mp (mt (scalar _).mpr h)
  · exact fun h => (scalar _).mp h.1 h.2

end Arche.Lessons.Astra.ClaimsDevLinDetDivisionOneInFive1.FiniteRing

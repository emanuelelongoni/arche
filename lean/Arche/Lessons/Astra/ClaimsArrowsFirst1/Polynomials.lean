import Mathlib

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsArrowsFirst1.Polynomials

open SimpleGraph

section Integers

open MvPolynomial
variable {n : ℕ}

/-- The residue classes of the variables in the quotient by f give a
single test that detects divisibility. -/
private theorem quotient_test (f g : MvPolynomial (Fin n) ℤ)
    (h : ∀ (R : Type) [CommRing R] (x : Fin n → R), aeval x f = 0 → aeval x g = 0) :
    f ∣ g := by
  let I : Ideal (MvPolynomial (Fin n) ℤ) := Ideal.span {f}
  let π := Ideal.Quotient.mk I
  let x : Fin n → (MvPolynomial (Fin n) ℤ ⧸ I) := fun i => π (X i)
  have he : (aeval x : MvPolynomial (Fin n) ℤ →ₐ[ℤ] _).toRingHom = π := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => aeval_X x i)
    simp
  have he' (p : MvPolynomial (Fin n) ℤ) : aeval x p = π p := DFunLike.congr_fun he p
  have hf : π f = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hg := h _ x ((he' f).trans hf)
  have hπ : π g = 0 := (he' g).symm.trans hg
  exact Ideal.mem_span_singleton.mp ((Ideal.Quotient.eq_zero_iff_mem (I := I)).mp hπ)

theorem equations (f g : MvPolynomial (Fin n) ℤ) :
    ((∀ (R : Type) [CommRing R] (x : Fin n → R), aeval x f = 0 → aeval x g = 0) → f ∣ g) ∧
    ((∀ (R : Type) [CommRing R] (x : Fin n → R), aeval x f = 0 ↔ aeval x g = 0) →
      g = f ∨ g = -f) := by
  refine ⟨quotient_test f g, fun h => ?_⟩
  obtain ⟨u,e⟩ := associated_of_dvd_dvd
    (quotient_test f g (fun R _ x => (h R x).mp))
    (quotient_test g f (fun R _ x => (h R x).mpr))
  obtain ⟨a,ha,hu⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  rw [← e, hu]
  rcases Int.isUnit_iff.mp ha with rfl | rfl <;> simp

theorem identities (f : MvPolynomial (Fin n) ℤ)
    (h : ∀ x : Fin n → ℤ, eval x f = 0) :
    f = 0 ∧ ∀ (R : Type*) [CommRing R] (x : Fin n → R), aeval x f = 0 := by
  have z : f = 0 := MvPolynomial.funext fun x => (h x).trans (map_zero _).symm
  exact ⟨z,fun _ _ _ => by rw [z,map_zero]⟩

end Integers

open Polynomial in
theorem complex_zeros (f g : ℂ[X]) (hf : 0 < f.natDegree)
    (h : ∀ x : ℂ, f.eval x = 0 → g.eval x = 0) : f ∣ g ^ f.natDegree := by
  have ne : f ≠ 0 := by rintro rfl; simp at hf
  have unit := Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr ne))
  have sp := IsAlgClosed.splits f
  have dv := Multiset.prod_dvd_prod_of_dvd (S := f.roots)
    (fun x => X - C x) (fun _ => g)
    (fun x hx => dvd_iff_isRoot.mpr (h x ((mem_roots ne).mp hx)))
  have product (s : Multiset ℂ) : (s.map (fun _ => g)).prod = g ^ s.card := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons x s ih => simp [pow_succ']
  rw [product, ← sp.natDegree_eq_card_roots] at dv
  have both := mul_dvd_mul (unit.dvd : C f.leadingCoeff ∣ 1) dv
  rwa [← sp.eq_prod_roots,one_mul] at both

end Arche.Lessons.Astra.ClaimsArrowsFirst1.Polynomials


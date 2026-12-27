import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

namespace Arche.Lessons.Astra.ClaimsDevRingSpecSurfaceWhereCurvesMeet1.Linear
open Polynomial

-- Reduction as in MissingAlgebra.Primary.IntegerPolynomials.span_pair.
private lemma maximal (p : ℕ) (hp : p.Prime) (a : ℤ) :
    (Ideal.span {(p : ℤ[X]), X - C a}).IsMaximal := by
  letI : Fact p.Prime := ⟨hp⟩
  let r : ℤ[X] →+* (ZMod p)[X] := mapRingHom (Int.castRingHom (ZMod p))
  have hs : Function.Surjective r := map_surjective _ (ZMod.ringHom_surjective _)
  have hk : RingHom.ker r = Ideal.span {(p : ℤ[X])} := by
    unfold r
    rw [ker_mapRingHom, ZMod.ker_intCastRingHom, Ideal.map_span,
      Set.image_singleton]
    simp
  have hi : Irreducible (r (X - C a)) := by
    simpa [r] using irreducible_X_sub_C (a : ZMod p)
  have hm := PrincipalIdealRing.isMaximal_of_irreducible hi
  have he : Ideal.span {(p : ℤ[X]), X - C a} =
      (Ideal.span {r (X - C a)}).comap r := by
    have h : Ideal.span {r (X - C a)} = (Ideal.span {X - C a}).map r := by
      rw [Ideal.map_span, Set.image_singleton]
    rw [h, Ideal.comap_map_of_surjective _ hs, Ideal.span_insert, sup_comm, hk]
    rfl
  rw [he]
  exact Ideal.comap_isMaximal_of_surjective _ hs

private lemma point (P : Ideal ℤ[X]) (p : ℕ) (hp : p.Prime) (a : ℤ) :
    (P.IsPrime ∧ (p : ℤ[X]) ∈ P ∧ X - C a ∈ P) ↔
    P = Ideal.span {(p : ℤ[X]), X - C a} := by
  constructor
  · rintro ⟨h,b,c⟩
    exact ((maximal p hp a).eq_of_le h.ne_top (Ideal.span_le.mpr (by simp [b,c]))).symm
  · rintro rfl
    exact ⟨(maximal p hp a).isPrime, Ideal.subset_span (by simp), Ideal.subset_span (by simp)⟩


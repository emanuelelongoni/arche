import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

namespace Arche.Lessons.Astra.ClaimsDevRingSpecSurfaceWhereCurvesMeet1.Linear
open Polynomial

-- Reduction as in MissingAlgebra.Primary.IntegerPolynomials.span_pair.
private lemma maximal (p : ℕ) (hp : p.Prime) (a : ℤ) :
    (Ideal.span {(p : ℤ[X]), X - C a}).IsMaximal := by
  let : Fact p.Prime := ⟨hp⟩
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
    rw [h, Ideal.comap_map_of_surjective _ hs, Ideal.span_insert, sup_comm, ← hk]
    rfl
  rw [he]
  exact Ideal.comap_isMaximal_of_surjective _ hs

private lemma point (P : Ideal ℤ[X]) (p : ℕ) (hp : p.Prime) (a : ℤ) :
    (P.IsPrime ∧ (p : ℤ[X]) ∈ P ∧ X - C a ∈ P) ↔
    P = Ideal.span {(p : ℤ[X]), X - C a} := by
  constructor
  · rintro ⟨h,b,c⟩
    exact ((maximal p hp a).eq_of_le h.ne_top (Ideal.span_le.mpr (by rw [Set.insert_subset_iff, Set.singleton_subset_iff]; exact ⟨b,c⟩))).symm
  · rintro rfl
    exact ⟨(maximal p hp a).isPrime, Ideal.subset_span (by simp), Ideal.subset_span (by simp)⟩

theorem certificate (P : Ideal ℤ[X]) :
    ((P.IsPrime ∧ X^2+1 ∈ P ∧ X-5 ∈ P) ↔
      P = Ideal.span {2, X-5} ∨ P = Ideal.span {13, X-5}) ∧
    ((P.IsPrime ∧ X ∈ P ∧ X-5 ∈ P) ↔ P = Ideal.span {5,X}) ∧
    ((P.IsPrime ∧ X ∈ P ∧ X-7 ∈ P) ↔ P = Ideal.span {7,X}) ∧
    ((P.IsPrime ∧ X-5 ∈ P ∧ X-7 ∈ P) ↔ P = Ideal.span {2,X-5}) ∧
    ¬(P.IsPrime ∧ X ∈ P ∧ X^2+1 ∈ P) := by
  have a := point P 2 (by decide) 5
  have b := point P 13 (by decide) 5
  have c := point P 5 (by decide) 0
  have d := point P 7 (by decide) 0
  norm_num at a b c d
  rw [← a, ← b, ← c, ← d]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · rintro ⟨hp,h,k⟩
      have z : (2*13 : ℤ[X]) ∈ P := by
        convert P.sub_mem h (P.mul_mem_right (X+5) k) using 1
        ring
      exact (hp.mem_or_mem z).imp (fun e => ⟨hp,e,k⟩) (fun e => ⟨hp,e,k⟩)
    · rintro (⟨hp,e,k⟩|⟨hp,e,k⟩)
      · refine ⟨hp,?_,k⟩
        convert P.add_mem (P.mul_mem_right (X+5) k) (P.mul_mem_right 13 e) using 1
        ring
      · refine ⟨hp,?_,k⟩
        convert P.add_mem (P.mul_mem_right (X+5) k) (P.mul_mem_right 2 e) using 1
        ring
  · constructor
    · rintro ⟨hp,h,k⟩
      exact ⟨hp,by simpa using P.sub_mem h k,h⟩
    · rintro ⟨hp,h,k⟩
      exact ⟨hp,k,P.sub_mem k h⟩
  · constructor
    · rintro ⟨hp,h,k⟩
      exact ⟨hp,by simpa using P.sub_mem h k,h⟩
    · rintro ⟨hp,h,k⟩
      exact ⟨hp,k,P.sub_mem k h⟩
  · constructor
    · rintro ⟨hp,h,k⟩
      refine ⟨hp,?_,h⟩
      convert P.sub_mem h k using 1
      ring
    · rintro ⟨hp,h,k⟩
      refine ⟨hp,k,?_⟩
      convert P.sub_mem k h using 1
      ring
  · rintro ⟨hp,h,k⟩
    apply hp.one_notMem
    convert P.sub_mem k (P.mul_mem_right X h) using 1
    ring

end Arche.Lessons.Astra.ClaimsDevRingSpecSurfaceWhereCurvesMeet1.Linear

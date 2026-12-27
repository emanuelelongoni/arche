import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevRingSpecSurfaceWhereCurvesMeet1.Quadratic
open Polynomial
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

def J : Ideal ℤ[X] := Ideal.span {7, X^2+1}
def g : (ZMod 7)[X] := X^2+1
def red := mapRingHom (Int.castRingHom (ZMod 7))
def φ := (AdjoinRoot.mk g).comp red


lemma onto : Function.Surjective red :=
  Polynomial.map_surjective _ (ZMod.ringHom_surjective _)

lemma kernel : RingHom.ker φ = J := by
  have hk : RingHom.ker red = Ideal.span {(7:ℤ[X])} := by
    rw [red,ker_mapRingHom,ZMod.ker_intCastRingHom,Ideal.map_span,Set.image_singleton,map_natCast]
    norm_num
  have hm : RingHom.ker (AdjoinRoot.mk g) = Ideal.map red (Ideal.span {(X^2+1:ℤ[X])}) := by
    rw [Ideal.map_span, Set.image_singleton, show red (X^2+1) = g by simp [red,g]]
    ext f
    rw [RingHom.mem_ker,AdjoinRoot.mk_eq_zero,Ideal.mem_span_singleton]
  rw [φ, ← RingHom.comap_ker, hm, Ideal.comap_map_of_surjective' red onto,
    hk, ← Ideal.span_union]
  simp [J]

lemma irr : Irreducible g := by
  refine irreducible_of_degree_le_three_of_not_isRoot (p := g) ?_ ?_
  · simp [g]
  · simpa [g,IsRoot] using (show ∀ x : ZMod 7, x^2+1 ≠ 0 by decide)

lemma quotient : IsField (ℤ[X] ⧸ J) ∧ Nat.card (ℤ[X] ⧸ J) = 49 := by
  let : Fact (Irreducible g) := ⟨irr⟩
  let E := (Ideal.quotEquivOfEq kernel.symm).trans
    (RingHom.quotientKerEquivOfSurjective
      (show Function.Surjective φ from AdjoinRoot.mk_surjective.comp onto))
  constructor
  · exact E.toMulEquiv.isField_congr.mpr (Field.toIsField (AdjoinRoot g))
  rw [Nat.card_congr E.toEquiv,
    Nat.card_congr (AdjoinRoot.powerBasisAux (f := g) irr.ne_zero).equivFun.toEquiv, Nat.card_fun]
  simp [g,Nat.card_eq_fintype_card,ZMod.card]

theorem certificate :
    (∀ P : Ideal ℤ[X], P.IsPrime ∧ X^2+1 ∈ P ∧ X^2-6 ∈ P ↔ P = J) ∧
    IsField (ℤ[X] ⧸ J) ∧ Nat.card (ℤ[X] ⧸ J) = 49 := by
  refine ⟨fun P => ?_,quotient⟩
  have max := Ideal.Quotient.maximal_of_isField J quotient.1
  constructor
  · rintro ⟨hp,hf,hg⟩
    apply (max.eq_of_le hp.ne_top ?_).symm
    rw [J, Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨by rw [show (7:ℤ[X]) = (X^2+1)-(X^2-6) by ring]; exact P.sub_mem hf hg, hf⟩
  · rintro rfl
    have hf : X^2+1 ∈ J := Ideal.subset_span (by simp)
    have h7 : (7:ℤ[X]) ∈ J := Ideal.subset_span (by simp)
    refine ⟨max.isPrime,hf,?_⟩
    rw [show (X^2-6:ℤ[X]) = (X^2+1)-7 by ring]
    exact J.sub_mem hf h7

end
end Arche.Lessons.Astra.ClaimsDevRingSpecSurfaceWhereCurvesMeet1.Quadratic

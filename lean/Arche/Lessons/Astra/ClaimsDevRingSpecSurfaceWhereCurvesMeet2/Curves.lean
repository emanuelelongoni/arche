import Arche.Lessons.MissingAlgebra.Primary.EgIntegerPolynomials

namespace Arche.Lessons.Astra.ClaimsDevRingSpecSurfaceWhereCurvesMeet2.Curves

open Polynomial PrimeSpectrum Arche.Lessons.MissingAlgebra.Primary.IntegerPolynomials
open Arche.Lessons.MissingAlgebra.Primary.EgIntegerPolynomials
noncomputable section

def ClosedPoint (J : Ideal ℤ[X]) := ∃ P : PrimeSpectrum ℤ[X], P.asIdeal = J ∧ IsClosed {P}

lemma criterion (J : Ideal ℤ[X]) : ClosedPoint J ↔ Shape 3 J := by
  constructor
  · rintro ⟨P,rfl,h⟩
    exact (Arche.Lessons.MissingAlgebra.Primary.EgIntegerPolynomials.closed_points P).mp h
  · intro h
    exact ⟨⟨J,shape_prime h⟩,rfl,
      (Arche.Lessons.MissingAlgebra.Primary.EgIntegerPolynomials.closed_points _).mpr h⟩

abbrev point (p : ℕ) (f : ℤ[X]) := Ideal.span {C (p : ℤ), f}

lemma minus : Shape 3 (point 5 (X - 2)) := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine ⟨5, X-2, by decide, by simpa using monic_X_sub_C (2 : ℤ), ?_, rfl⟩
  rw [show (X - 2 : ℤ[X]) = X + C (-2) by rw [C_neg,C_ofNat,sub_eq_add_neg]]
  exact irreducible_linear 5 _

lemma quad {p : ℕ} (hp : Nat.Prime p) (h : ∀ a : ZMod p, a^2 + 1 ≠ 0) :
    Shape 3 (point p F) := by
  let : Fact p.Prime := ⟨hp⟩
  refine ⟨p,F,hp,F_monic,?_,rfl⟩
  rw [show red p F = X ^ 2 + 1 by simp]
  exact irreducible_sq h

theorem closed_points :
    ¬ ClosedPoint (Ideal.span {C (5:ℤ)}) ∧ ClosedPoint (point 5 (X-2)) ∧
    ¬ ClosedPoint (Ideal.span {F}) ∧ ClosedPoint (point 3 F) ∧ ClosedPoint (point 7 X) := by
  simp only [criterion]
  refine ⟨fun h => ?_,minus,fun h => ?_,quad Nat.prime_three no_root, ?_⟩
  · exact absurd (shape_unique (show Shape 1 _ from ⟨5,by decide,rfl⟩) h) (by decide)
  · have hz : Shape 2 (Ideal.span {F}) :=
      ⟨F, by rw [F_natDegree]; decide, F_irreducible, F_monic.isPrimitive,rfl⟩
    exact absurd (shape_unique hz h) (by decide)
  · let : Fact (Nat.Prime 7) := ⟨by decide⟩
    exact ⟨7,X,by decide,monic_X,by simpa using (irreducible_X (R := ZMod 7)),rfl⟩

abbrev meet (g : ℤ[X]) := {P : PrimeSpectrum ℤ[X] | F ∈ P.asIdeal ∧ g ∈ P.asIdeal}
abbrev atp (p : ℕ) := meet (C (p:ℤ))

lemma reduce (g : ℤ[X]) (n : ℕ) (h : g-F = C (n:ℤ) ∨ F-g = C (n:ℤ)) :
    meet g = atp n := by
  ext P
  change (F ∈ P.asIdeal ∧ g ∈ P.asIdeal) ↔ F ∈ P.asIdeal ∧ C (n:ℤ) ∈ P.asIdeal
  apply and_congr_right
  intro hf
  rcases h with h|h
  · rw [← h]
    exact ⟨fun hg => P.asIdeal.sub_mem hg hf,fun hm => by simpa using P.asIdeal.add_mem hm hf⟩
  · rw [← h]
    exact ⟨fun hg => P.asIdeal.sub_mem hf hg,fun hm => by simpa using P.asIdeal.sub_mem hf hm⟩

lemma charP {p : ℕ} (hp : p.Prime) (P : PrimeSpectrum ℤ[X]) :
    P ∈ atp p ↔ F ∈ P.asIdeal ∧ down P = Ideal.span {(p:ℤ)} :=
  and_congr_right fun _ => (down_eq_p hp P).symm

lemma singleton {p : ℕ} (hp : p.Prime) (h : ∀ a : ZMod p, a^2 + 1 ≠ 0) :
    (atp p).ncard = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let Q : PrimeSpectrum ℤ[X] := ⟨_,shape_prime (quad hp h)⟩
  have eq : atp p = {Q} := by
    ext P
    rw [charP hp, curve F_monic.isPrimitive hp, Set.mem_singleton_iff]
    have hir : Irreducible (red p F) := by
      rw [show red p F = X ^ 2 + 1 by simp]
      exact irreducible_sq h
    constructor
    · rintro ⟨g,_,hg,hd,eq⟩
      exact PrimeSpectrum.ext (eq.trans (point_eq (hg.associated_of_dvd hir hd)))
    · rintro rfl
      exact ⟨F,F_monic,hir,dvd_rfl,rfl⟩
  rw [eq,Set.ncard_singleton]

lemma two : (atp 2).ncard = 1 := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hi : Irreducible (red 2 (X+1)) := by simpa using irreducible_linear 2 1
  let Q : PrimeSpectrum ℤ[X] := ⟨_,(maximal_pair hi).isPrime⟩
  have eq : atp 2 = {Q} := by
    ext P
    rw [charP Nat.prime_two,Set.mem_singleton_iff,PrimeSpectrum.ext_iff]
    exact over_two P
  rw [eq,Set.ncard_singleton]

lemma five : (atp 5).ncard = 2 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hi : Irreducible (red 5 (X+2)) := by simpa using irreducible_linear 5 2
  let P : PrimeSpectrum ℤ[X] := ⟨_,shape_prime minus⟩
  let Q : PrimeSpectrum ℤ[X] := ⟨_,(maximal_pair hi).isPrime⟩
  have eq : atp 5 = {P,Q} := by
    ext R
    rw [charP Nat.prime_five,Set.mem_insert_iff, Set.mem_singleton_iff,
      PrimeSpectrum.ext_iff,PrimeSpectrum.ext_iff]
    exact (over_five R).1
  have ne : P ≠ Q := fun e => (over_five P).2 (congrArg PrimeSpectrum.asIdeal e)
  rw [eq,Set.ncard_pair ne]

lemma fifteen : (atp 15).ncard = 3 := by
  have eq : atp 15 = atp 3 ∪ atp 5 := by
    ext P
    change (F ∈ P.asIdeal ∧ C (15:ℤ) ∈ P.asIdeal) ↔
      (F ∈ P.asIdeal ∧ C (3:ℤ) ∈ P.asIdeal) ∨ (F ∈ P.asIdeal ∧ C (5:ℤ) ∈ P.asIdeal)
    rw [show (15:ℤ) = 3*5 by decide, C_mul, ← and_or_left]
    apply and_congr_right
    intro _
    exact ⟨P.isPrime.mem_or_mem, fun h => h.elim (P.asIdeal.mul_mem_right _) (P.asIdeal.mul_mem_left _)⟩
  have dis : Disjoint (atp 3) (atp 5) := by
    apply Set.disjoint_left.mpr
    intro P h3 h5
    have b := (charP Nat.prime_five P).mp h5
    have hm : (3:ℤ) ∈ down P := h3.2
    rw [b.2,Ideal.mem_span_singleton] at hm
    norm_num at hm
  have three := singleton Nat.prime_three no_root
  rw [eq,Set.ncard_union_eq dis (Set.finite_of_ncard_pos (by rw [three]; decide))
    (Set.finite_of_ncard_pos (by rw [five]; decide)),three,five]

theorem meet_two_quadratics :
    (meet (X^2+12)).ncard = 1 ∧ (meet (X^2-4)).ncard = 2 ∧
    (meet (X^2-14)).ncard = 3 ∧ (meet (X^2+3)).ncard = 1 := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [reduce _ 11 (.inl (by simp [F]; ring))]
    exact singleton (by decide) (by decide)
  · rw [reduce _ 5 (.inr (by simp [F]; ring)),five]
  · rw [reduce _ 15 (.inr (by simp [F]; ring)),fifteen]
  · rw [reduce _ 2 (.inl (by simp [F]; ring)),two]

end
end Arche.Lessons.Astra.ClaimsDevRingSpecSurfaceWhereCurvesMeet2.Curves

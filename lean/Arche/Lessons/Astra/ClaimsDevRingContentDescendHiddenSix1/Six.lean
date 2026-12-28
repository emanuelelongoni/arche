import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevRingContentDescendHiddenSix1.Six
open Polynomial

abbrev D := Zsqrtd (-5)
def w : D := ⟨0,1⟩

lemma product {R : Type*} [CommRing R] (z : R) (hz : z^2 = -5) :
    Ideal.span {2,1+z} * Ideal.span {2,1-z} = Ideal.span {(2:R)} := by
  have six : (1+z)*(1-z) = 6 := by linear_combination -hz
  rw [Ideal.span_pair_mul_span_pair,six]
  apply le_antisymm
  · rw [Ideal.span_le]
    intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rw [SetLike.mem_coe,Ideal.mem_span_singleton]
    rcases hx with rfl|rfl|rfl|rfl
    · exact dvd_mul_right _ _
    · exact dvd_mul_right _ _
    · exact dvd_mul_left _ _
    · exact ⟨3,by ring⟩
  · rw [Ideal.span_singleton_le_iff_mem]
    let I := Ideal.span {(2:R)*2,2*(1-z),(1+z)*2,6}
    have a : (6:R) ∈ I := Ideal.subset_span (by simp)
    have b : (2:R)*2 ∈ I := Ideal.subset_span (by simp)
    change (2:R) ∈ I
    exact (show (6:R)-2*2 = 2 by ring) ▸ I.sub_mem a b

theorem coefficients {R : Type*} [CommRing R] (w : R) (hw : w^2 = -5) :
    (2*X+C (1+w))*(2*X+C (1-w)) = 4*X^2+4*X+6 ∧
    Ideal.span (Set.range ((2*X+C (1+w))*(2*X+C (1-w))).coeff) = Ideal.span {(2:R)} := by
  have eq : (2*X+C (1+w))*(2*X+C (1-w)) = 4*X^2+4*X+6 := by
    have h := congrArg (C : R →+* R[X]) hw
    simp only [map_pow,map_neg,map_ofNat] at h
    simp only [map_add,map_sub,map_one]
    linear_combination -h
  refine ⟨eq,?_⟩
  rw [eq]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply Ideal.mem_span_singleton.mpr
    rw [show (4*X^2+4*X+6 : R[X]) = C 2 * (2*X^2+2*X+3) by rw [map_ofNat]; ring,
      coeff_C_mul]
    exact dvd_mul_right _ _
  · apply Ideal.span_le.mpr
    rintro _ (rfl : _ = (2:R))
    let f : R[X] := 4*X^2+4*X+6
    have mem (i : ℕ) : f.coeff i ∈ Ideal.span (Set.range f.coeff) :=
      Ideal.subset_span ⟨i,rfl⟩
    have m := Ideal.sub_mem _ (mem 0) (mem 1)
    have e : f.coeff 0 - f.coeff 1 = 2 := by
      unfold f
      rw [show (4:R[X]) = C 4 by rw [map_ofNat],show (6:R[X]) = C 6 by rw [map_ofNat]]
      norm_num [coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    rw [e] at m
    exact m

theorem certificate :
    w^2 = -5 ∧
    Ideal.span {2,1+w} * Ideal.span {2,1-w} = Ideal.span {(2:D)} ∧
    (2*X+C (1+w))*(2*X+C (1-w)) = 4*X^2+4*X+6 ∧
    Ideal.span (Set.range ((2*X+C (1+w))*(2*X+C (1-w))).coeff) = Ideal.span {(2:D)} := by
  have hw : w^2 = -5 := by decide
  exact ⟨hw,product w hw,coefficients w hw⟩

end Arche.Lessons.Astra.ClaimsDevRingContentDescendHiddenSix1.Six

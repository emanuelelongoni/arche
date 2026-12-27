import Mathlib

open Polynomial
namespace Arche.Lessons.Astra.ClaimsDevRingPointsNearAroundAPrime1.Curves
noncomputable section

/-- Real polynomials in two variables, written as polynomials in Y over ℝ[X]. -/
abbrev Plane := Polynomial (Polynomial ℝ)
def horizontal : Plane := C X
def vertical : Plane := X

def atPoint (x y : ℝ) : Plane →+* ℝ :=
  (evalRingHom x).comp (evalRingHom (C y))

private lemma circle : Prime (horizontal^2 + vertical^2 - 2) := by
  let a : Polynomial ℝ := 2 - X^2
  have eq : horizontal^2 + vertical^2 - 2 = X^2 - C a := by
    simp [a, horizontal, vertical, map_ofNat]
    ring
  rw [eq]
  have hm := monic_X_pow_sub_C a (n := 2) (by decide)
  have dn : (X^2 - C a).natDegree = 2 := natDegree_eq_of_degree_eq_some
    (degree_X_pow_sub_C (by decide : 0 < 2) a)
  apply Irreducible.prime
  rw [hm.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
    Multiset.eq_zero_iff_forall_notMem]
  intro f hf
  have root := (mem_roots hm.ne_zero).mp hf
  have e := congrArg (evalRingHom (2:ℝ)) (show eval f (X^2 - C a) = 0 from root)
  simp [a] at e
  nlinarith [sq_nonneg (eval 2 f)]

theorem certificate :
    (Ideal.span {horizontal - 1}).IsPrime ∧
    (Ideal.span {vertical - horizontal^2}).IsPrime ∧
    (Ideal.span {horizontal^2 + vertical^2 - 2}).IsPrime ∧
    ∀ x y : ℝ, ∀ f : Plane,
      (Ideal.span {f} ≤ RingHom.ker (atPoint x y) ↔ atPoint x y f = 0) ∧
      (Ideal.span {horizontal - 1} ≤ RingHom.ker (atPoint x y) ↔ x - 1 = 0) ∧
      (Ideal.span {vertical - horizontal^2} ≤ RingHom.ker (atPoint x y) ↔ y - x^2 = 0) ∧
      (Ideal.span {horizontal^2 + vertical^2 - 2} ≤ RingHom.ker (atPoint x y) ↔
        x^2 + y^2 - 2 = 0) := by
  have h : Prime (horizontal - 1) := by
    have e := Polynomial.prime_C_iff.mpr (prime_X_sub_C (1:ℝ))
    rw [map_one, map_sub, map_one] at e
    exact e
  have v : Prime (vertical - horizontal^2) := by
    have e := prime_X_sub_C ((X : Polynomial ℝ)^2)
    rw [map_pow] at e
    exact e
  refine ⟨(Ideal.span_singleton_prime h.ne_zero).mpr h,
    (Ideal.span_singleton_prime v.ne_zero).mpr v,
    (Ideal.span_singleton_prime circle.ne_zero).mpr circle, ?_⟩
  intro x y f
  simp [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, atPoint, horizontal, vertical, map_ofNat]

end
end Arche.Lessons.Astra.ClaimsDevRingPointsNearAroundAPrime1.Curves

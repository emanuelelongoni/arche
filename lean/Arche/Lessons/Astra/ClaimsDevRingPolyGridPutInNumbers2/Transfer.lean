import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace Arche.Lessons.Astra.ClaimsDevRingPolyGridPutInNumbers2.Transfer
open MvPolynomial

private theorem transfer {p q : MvPolynomial (Fin 4) ℤ}
    (h : ∀ x : Fin 4 → ℤ, eval x p = eval x q)
    {R : Type*} [CommRing R] (x : Fin 4 → R) :
    eval₂Hom (Int.castRingHom R) x p = eval₂Hom (Int.castRingHom R) x q :=
  congrArg _ (MvPolynomial.funext h)

theorem passToAllRings (R : Type*) [CommRing R] :
    (∀ a b c d : R, (a*d-b*c)^2+(a*c+b*d)^2 = (a^2+b^2)*(c^2+d^2)) ∧
    ((2 : ZMod 6)*3 = 0 ∧ (2 : ZMod 6) ≠ 0 ∧ (3 : ZMod 6) ≠ 0) ∧
    (∀ a b : R, (a+b)*(a^2-a*b+b^2) = a^3+b^3) ∧
    ((3 : ZMod 8)^2 = 1^2 ∧ (3 : ZMod 8) ≠ 1 ∧ (3 : ZMod 8) ≠ -1) ∧
    (∀ a b : ℤ, a*b = 0 → a = 0 ∨ b = 0) ∧
    (∀ a b : ℤ, a^2 = b^2 → a = b ∨ a = -b) := by
  refine ⟨?_, by decide, ?_, by decide, fun _ _ => mul_eq_zero.mp, fun _ _ => sq_eq_sq_iff_eq_or_eq_neg.mp⟩
  · intro a b c d
    have h := transfer
      (p := (X 0*X 3-X 1*X 2)^2+(X 0*X 2+X 1*X 3)^2)
      (q := (X 0^2+X 1^2)*(X 2^2+X 3^2))
      (by intro x; simp; ring) ![a,b,c,d]
    simp only [map_add, map_sub, map_mul, map_pow, eval₂Hom_X'] at h
    exact h
  · intro a b
    have h := transfer (p := (X 0+X 1)*(X 0^2-X 0*X 1+X 1^2))
      (q := X 0^3+X 1^3) (by intro x; simp; ring) ![a,b,0,0]
    simp only [map_add, map_sub, map_mul, map_pow, eval₂Hom_X'] at h
    exact h

end Arche.Lessons.Astra.ClaimsDevRingPolyGridPutInNumbers2.Transfer

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic
namespace Arche.Lessons.Astra.ClaimsDevRingRootsResultantNobodyFindsThem2.Divisor
open Polynomial

theorem common_divisor :
    let f : ℚ[X] := X^3 - 1
    let g : ℚ[X] := X^4 + X^2 + 1
    let d : ℚ[X] := X^2 + X + 1
    g = X*f + d ∧ f = (X-1)*d ∧ d.Monic ∧ gcd f g = d ∧
    gcd f g ≠ 1 ∧ gcd f g ≠ X-1 ∧ gcd f g ≠ X^2-X+1 ∧
    f.eval 1 = 0 ∧ g.eval 1 ≠ 0 := by
  intro f g d
  have rem : g = X*f + d := by unfold f g d; ring
  have fac : f = (X-1)*d := by unfold f d; ring
  have hd : d.Monic := by unfold d; monicity!
  have a : gcd f g ∣ d := by
    rw [show d = g - X * f by rw [rem]; ring]
    exact dvd_sub (gcd_dvd_right _ _) ((gcd_dvd_left _ _).mul_left _)
  have b : d ∣ gcd f g := by
    have h : d ∣ f := by rw [fac]; exact dvd_mul_left _ _
    exact dvd_gcd h (by rw [rem]; exact dvd_add (h.mul_left _) dvd_rfl)
  have h := (gcd_eq_normalize a b).trans hd.normalize_eq_self
  refine ⟨rem, fac, hd, h, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h]; intro e; have := congrArg (eval (1 : ℚ)) e; norm_num [d] at this
  · rw [h]; intro e; have := congrArg (eval (1 : ℚ)) e; norm_num [d] at this
  · rw [h]; intro e; have := congrArg (eval (1 : ℚ)) e; norm_num [d] at this
  · norm_num [f]
  · norm_num [g]

end Arche.Lessons.Astra.ClaimsDevRingRootsResultantNobodyFindsThem2.Divisor

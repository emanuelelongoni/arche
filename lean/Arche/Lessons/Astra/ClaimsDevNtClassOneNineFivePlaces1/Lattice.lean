import Mathlib

open Complex Set

namespace Arche.Lessons.Astra.ClaimsDevNtClassOneNineFivePlaces1.Lattice

noncomputable section

def latticePoint (p : ℤ × ℤ) : ℂ := (p.1 : ℂ) + (p.2 : ℂ)*I

def lattice : Set ℂ := range latticePoint

private def quarterTurn : (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun p := (-p.2, p.1)
  invFun p := (p.2, -p.1)
  left_inv p := by simp
  right_inv p := by simp

private theorem turn_point (p : ℤ × ℤ) :
    latticePoint (quarterTurn p) = I*latticePoint p := by
  change ((-p.2 : ℤ) : ℂ) + (p.1 : ℂ)*I = I*((p.1 : ℂ) + (p.2 : ℂ)*I)
  push_cast
  linear_combination -(p.2 : ℂ) * Complex.I_mul_I

private theorem inv_turn (w : ℂ) : ((I*w)^2)⁻¹ = -((w^2)⁻¹) := by
  rw [mul_pow, pow_two I, Complex.I_mul_I, neg_one_mul, inv_neg]

def term (z : ℂ) (p : ℤ × ℤ) : ℂ :=
  if p = 0 then 0 else ((z-latticePoint p)^2)⁻¹ - ((latticePoint p)^2)⁻¹

def squareP (z : ℂ) : ℂ := (z^2)⁻¹ + ∑' p : ℤ × ℤ, term z p

private theorem turn_term (z : ℂ) (p : ℤ × ℤ) :
    term (I*z) (quarterTurn p) = -(term z p) := by
  by_cases hp : p = 0
  · subst p
    have hr : quarterTurn 0 = 0 := by simp [quarterTurn]
    simp [term, hr]
  · have hn : quarterTurn p ≠ 0 := by
      intro he
      apply hp
      exact quarterTurn.injective (he.trans (show quarterTurn 0 = 0 by simp [quarterTurn]).symm)
    rw [term, term, ite_eq_right hp, ite_eq_right hn, turn_point, ← mul_sub, inv_turn, inv_turn]
    ring

theorem rotate (z : ℂ) (_hz : z ∉ lattice) : squareP (I*z) = -squareP z := by
  unfold squareP
  rw [inv_turn, ← quarterTurn.tsum_eq (term (I*z))]
  rw [show (fun p => term (I*z) (quarterTurn p)) = (fun p => -term z p) from funext (turn_term z)]
  rw [tsum_neg]
  ring

end

end Arche.Lessons.Astra.ClaimsDevNtClassOneNineFivePlaces1.Lattice

import Mathlib

noncomputable section
open Module Module.End Finset ComplexConjugate
open scoped InnerProductSpace

namespace Arche.Lessons.FiniteFourier.Convolution

variable {G : Type*} [AddCommGroup G] [Fintype G]

def ft (f : G → ℂ) (χ : AddChar G ℂ) : ℂ := ∑ x, f x * conj (χ x)

lemma inversion (f : G → ℂ) (x : G) :
    ∑ χ : AddChar G ℂ, ft f χ * χ x = Fintype.card G * f x := by
  classical
  unfold ft
  simp_rw [sum_mul, mul_assoc, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
  rw [sum_comm]
  simp_rw [← mul_sum, AddChar.sum_apply_eq_ite, neg_add_eq_zero]
  simp [mul_ite, mul_comm]

def conv (f g : G → ℂ) (x : G) := ∑ y, f y * g (-y+x)

/-- ana.finfourier.convolution.proof -/
theorem products (f g : G → ℂ) (χ : AddChar G ℂ) :
    ft (conv f g) χ = ft f χ * ft g χ ∧
    ft (f*g) χ = (Fintype.card G : ℂ)⁻¹ * ∑ ψ, ft f ψ * ft g (-ψ+χ) := by
  constructor
  · unfold ft conv
    simp_rw [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [mul_sum]
    refine Fintype.sum_equiv (Equiv.addLeft (-y)) _ _ fun x => ?_
    change _ = _ * (g (-y+x) * conj (χ (-y+x)))
    conv_lhs => arg 2; rw [show χ x = χ y * χ (-y+x) by rw [← χ.map_add_eq_mul]; simp, map_mul]
    ring
  · have hn : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    apply mul_left_cancel₀ hn
    rw [mul_inv_cancel_left₀ hn]
    change _ * (∑ x, f x * g x * conj (χ x)) = _
    simp_rw [mul_sum, ← mul_assoc, ← inversion, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun ψ _ => ?_
    rw [show ft g (-ψ+χ) = ∑ x, g x * conj ((-ψ+χ) x) from rfl, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [AddChar.add_apply, AddChar.neg_apply, AddChar.map_neg_eq_conj, map_mul, starRingEnd_self_apply]
    ring

end Arche.Lessons.FiniteFourier.Convolution

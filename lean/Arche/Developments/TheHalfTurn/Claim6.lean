import Arche.Lessons.Next.N1Cancel.FourElements

set_option autoImplicit false

namespace Arche.Developments.TheHalfTurn.Claim6

/-!
One addition and three products on four elements.
-/

open Arche.Lessons.Next.N1Cancel Addition FourElements

/-- `R` has exactly the four elements `0`, `1`, `a`, `a + 1`, with `1 + 1 = 0` and `a ^ 2 = b`. -/
def IsFour (R : Type*) [Ring R] (a b : R) : Prop :=
  Nat.card R = 4 ∧ (∀ x : R, x = 0 ∨ x = 1 ∨ x = a ∨ x = a + 1) ∧ (1 + 1 : R) = 0 ∧ a ^ 2 = b

/-- Two such rings have isomorphic additive groups. -/
theorem same_addition {R R' : Type} [Ring R] [Ring R'] {k l k' l' : ℕ} (h : Shape R k l)
    (h' : Shape R' k' l') : Nonempty (R ≃+ R') := by
  let _ : CommRing R := { ‹Ring R› with mul_comm := comm_prime_sq Nat.prime_two h.1 }
  let _ : CommRing R' := { ‹Ring R'› with mul_comm := comm_prime_sq Nat.prime_two h'.1 }
  obtain ⟨E, -⟩ := coordinates (R := R) h
  obtain ⟨E', -⟩ := coordinates (R := R') h'
  exact ⟨E.symm.trans E'⟩

/-- There are rings `R₁`, `R₂`, `R₃` with the four elements `0`, `1`, `a`, `a + 1` and `1 + 1 = 0`, the
first with `a ^ 2 = 0`, the second with `a ^ 2 = a`, the third with `a ^ 2 = a + 1`. No two of them are
isomorphic, but their additive groups are. In the third every element other than `0` is a unit, and
`a (a + 1) = 1`. In the first and in the second some element other than `0` is not a unit: `a a = 0` in
the first and `a (a + 1) = 0` in the second. -/
theorem certificate :
    ∃ (R₁ R₂ R₃ : Type) (_ : Ring R₁) (_ : Ring R₂) (_ : Ring R₃) (a₁ : R₁) (a₂ : R₂) (a₃ : R₃),
      (IsFour R₁ a₁ 0 ∧ IsFour R₂ a₂ a₂ ∧ IsFour R₃ a₃ (a₃ + 1)) ∧
      (¬ Nonempty (R₁ ≃+* R₂) ∧ ¬ Nonempty (R₁ ≃+* R₃) ∧ ¬ Nonempty (R₂ ≃+* R₃)) ∧
      (Nonempty (R₁ ≃+ R₂) ∧ Nonempty (R₁ ≃+ R₃) ∧ Nonempty (R₂ ≃+ R₃)) ∧
      ((∀ x : R₃, x ≠ 0 → IsUnit x) ∧ a₃ * (a₃ + 1) = 1) ∧
      ((∃ x : R₁, x ≠ 0 ∧ ¬ IsUnit x) ∧ a₁ ≠ 0 ∧ a₁ * a₁ = 0) ∧
      ((∃ x : R₂, x ≠ 0 ∧ ¬ IsUnit x) ∧ a₂ ≠ 0 ∧ a₂ + 1 ≠ 0 ∧ a₂ * (a₂ + 1) = 0) := by
  -- a zero divisor is not a unit
  have nonunit : ∀ {R : Type} [Ring R] {x y : R}, y ≠ 0 → x * y = 0 → ¬ IsUnit x :=
    fun hy h hu => hy ((hu.mul_right_eq_zero).mp h)
  have hS : (elt 0 1 : S) ≠ 0 := false_addition_decides.2.2.1.1
  refine ⟨S, ZMod 2 × ZMod 2, F, inferInstance, inferInstance, inferInstance, elt 0 1, (1, 0), α,
    ⟨⟨S_shape.1, S_all, S_two, by rw [pow_two, S_sq]⟩,
      ⟨pairs_shape.1, by decide, by decide, by decide⟩,
      ⟨F_card, F_all, F_shape.2.1, by rw [pow_two]; exact Subtype.ext A_sq⟩⟩,
    ⟨fun ⟨f⟩ => false_addition_decides.2.2.2.1 ⟨f.symm⟩, S_not_F, pairs_not_F⟩,
    ⟨same_addition S_shape pairs_shape, same_addition S_shape F_shape,
      same_addition pairs_shape F_shape⟩,
    ⟨fun x hx => ?_, Subtype.ext (by change A * (A + 1) = 1; decide)⟩,
    ⟨⟨elt 0 1, hS, nonunit hS S_sq⟩, hS, S_sq⟩,
    ⟨(1, 0), by decide, nonunit (y := (0, 1)) (by decide) (by decide)⟩,
    by decide, by decide, by decide⟩
  obtain ⟨y, hy⟩ := F_field.mul_inv_cancel hx
  exact isUnit_iff_exists.mpr ⟨y, hy, by rw [F_field.mul_comm, hy]⟩

end Arche.Developments.TheHalfTurn.Claim6

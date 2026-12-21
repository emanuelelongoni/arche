import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.Scalar

set_option autoImplicit false

open Pointwise

namespace Arche.Developments.LagrangeEqualCosets.Check02

/-!
Certificate for the check `dev.grp.cosets.lagrange.equal-cosets.check-02`.

In `S₃ = Equiv.Perm (Fin 3)` (letters 1, 2, 3 are `0, 1, 2`) let `H = {e, (1 2)}` and
`a = (1 3)`. Among `b = (1 2 3), (1 3 2), (2 3), (1 3)` exactly `(1 2 3)` and `(1 3)` satisfy
`bH = aH`, and the four products `a⁻¹b` are computed. The criterion `bH = aH ↔ a⁻¹b ∈ H` is
proved for any group and subgroup, then used for this `H`.
-/

/-- The subgroup `{e, (1 2)}` of `S₃`. -/
def H : Subgroup (Equiv.Perm (Fin 3)) where
  carrier := {x | x = 1 ∨ x = Equiv.swap 0 1}
  one_mem' := Or.inl rfl
  mul_mem' := by
    intro x y hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide
  inv_mem' := by
    intro x hx
    rcases hx with rfl | rfl <;> decide

/-- The members of `H` are exactly `1` and `(1 2)`. -/
theorem mem_H (x : Equiv.Perm (Fin 3)) : x ∈ H ↔ x = 1 ∨ x = Equiv.swap 0 1 := Iff.rfl

/-- Coset criterion in any group: `bK = aK` iff `a⁻¹b ∈ K`. -/
theorem coset_eq_iff {G : Type} [Group G] (K : Subgroup G) (a b : G) :
    b • (K : Set G) = a • (K : Set G) ↔ a⁻¹ * b ∈ K := by
  constructor
  · intro e
    have : b ∈ a • (K : Set G) := by
      rw [← e]; exact ⟨1, K.one_mem, by simp⟩
    obtain ⟨k, hk, hkb⟩ := this
    have : a⁻¹ * b = k := by rw [← hkb]; simp
    rw [this]; exact hk
  · intro m
    ext x
    simp only [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul, SetLike.mem_coe]
    constructor
    · intro hx
      have := K.mul_mem m hx
      simpa [mul_assoc] using this
    · intro hx
      have := K.mul_mem (K.inv_mem m) hx
      simpa [mul_assoc] using this

theorem a_inv_rotate :
    (Equiv.swap (0 : Fin 3) 2)⁻¹ * finRotate 3 = Equiv.swap 0 1 := by decide

theorem a_inv_rotate_inv :
    (Equiv.swap (0 : Fin 3) 2)⁻¹ * (finRotate 3)⁻¹ = Equiv.swap 1 2 := by decide

theorem a_inv_swap12 :
    (Equiv.swap (0 : Fin 3) 2)⁻¹ * Equiv.swap 1 2 = (finRotate 3)⁻¹ := by decide

theorem a_inv_a : (Equiv.swap (0 : Fin 3) 2)⁻¹ * Equiv.swap 0 2 = 1 := by decide

theorem swap12_not_mem : Equiv.swap (1 : Fin 3) 2 ∉ H := by
  rw [mem_H]; decide

theorem rotate_inv_not_mem_aux : (finRotate 3)⁻¹ ∉ H := by
  rw [mem_H]; decide

/-- Certificate for check 02. -/
theorem certificate :
    (∀ x : Equiv.Perm (Fin 3), x ∈ H ↔ x = 1 ∨ x = Equiv.swap 0 1) ∧
    (∀ b : Equiv.Perm (Fin 3),
      b • (H : Set (Equiv.Perm (Fin 3))) = Equiv.swap (0 : Fin 3) 2 • (H : Set (Equiv.Perm (Fin 3))) ↔
        (Equiv.swap 0 2)⁻¹ * b ∈ H) ∧
    finRotate 3 • (H : Set (Equiv.Perm (Fin 3))) =
      Equiv.swap (0 : Fin 3) 2 • (H : Set (Equiv.Perm (Fin 3))) ∧
    (finRotate 3)⁻¹ • (H : Set (Equiv.Perm (Fin 3))) ≠
      Equiv.swap (0 : Fin 3) 2 • (H : Set (Equiv.Perm (Fin 3))) ∧
    Equiv.swap (1 : Fin 3) 2 • (H : Set (Equiv.Perm (Fin 3))) ≠
      Equiv.swap (0 : Fin 3) 2 • (H : Set (Equiv.Perm (Fin 3))) ∧
    (Equiv.swap (0 : Fin 3) 2)⁻¹ * Equiv.swap 0 2 ∈ H ∧
    (Equiv.swap (0 : Fin 3) 2)⁻¹ * finRotate 3 = Equiv.swap 0 1 ∧
    (Equiv.swap (0 : Fin 3) 2)⁻¹ * (finRotate 3)⁻¹ = Equiv.swap 1 2 ∧
    (Equiv.swap (0 : Fin 3) 2)⁻¹ * Equiv.swap 1 2 = (finRotate 3)⁻¹ ∧
    (Equiv.swap (0 : Fin 3) 2)⁻¹ * Equiv.swap 0 2 = 1 := by
  have crit := coset_eq_iff H (Equiv.swap (0 : Fin 3) 2)
  refine ⟨mem_H, crit, ?_, ?_, ?_, ?_, a_inv_rotate, a_inv_rotate_inv, a_inv_swap12, a_inv_a⟩
  · rw [crit, a_inv_rotate, mem_H]; exact Or.inr rfl
  · rw [Ne, crit, a_inv_rotate_inv]; exact swap12_not_mem
  · rw [Ne, crit, a_inv_swap12]; exact rotate_inv_not_mem_aux
  · rw [a_inv_a]; exact H.one_mem

end Arche.Developments.LagrangeEqualCosets.Check02

import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.Module

set_option autoImplicit false

namespace Arche.Developments.CubeAndTetrahedron.Claim3

/-!
Certificate for the claim `m3` of `dev.lin.tensors.rings.cube-and-tetrahedron`,
stated in the section "Two groups, and no field".

`ZMod n` is the group of integers modulo `n`, and `⊗[ℤ]` is the tensor product of abelian groups.
`Subsingleton` says that a group has only one element, so that it is `0`.
-/

open scoped TensorProduct

/-- A tensor product is `0` if all products `a ⊗ b` are `0`. -/
theorem subsingleton_of_tmul {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (h : ∀ (a : A) (b : B), a ⊗ₜ[ℤ] b = 0) : Subsingleton (A ⊗[ℤ] B) := by
  refine subsingleton_of_forall_eq 0 fun z => ?_
  induction z with
  | tmul a b => exact h a b
  | add x y hx hy => rw [hx, hy, add_zero]

/-- The claim `m3`. -/
theorem certificate :
    (∀ n : ℕ, 1 ≤ n → Subsingleton (ℚ ⊗[ℤ] ZMod n)) ∧ Subsingleton (ZMod 2 ⊗[ℤ] ZMod 3) := by
  refine ⟨fun n hn => subsingleton_of_tmul fun x b => ?_, subsingleton_of_tmul fun a b => ?_⟩
  · have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hx : x = (n : ℤ) • (x / n) := by
      rw [zsmul_eq_mul, Int.cast_natCast, mul_div_cancel₀ _ hn']
    have hb : (n : ℤ) • b = 0 := by
      rw [zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
    rw [hx, TensorProduct.smul_tmul, hb, TensorProduct.tmul_zero]
  · have ha : (2 : ℤ) • a = 0 := by revert a; decide
    have hb : (3 : ℤ) • b = 0 := by revert b; decide
    have h2 : (2 : ℤ) • (a ⊗ₜ[ℤ] b) = 0 := by
      rw [TensorProduct.smul_tmul', ha, TensorProduct.zero_tmul]
    have h3 : (3 : ℤ) • (a ⊗ₜ[ℤ] b) = 0 := by
      rw [← TensorProduct.tmul_smul, hb, TensorProduct.tmul_zero]
    calc a ⊗ₜ[ℤ] b = (3 : ℤ) • (a ⊗ₜ[ℤ] b) - (2 : ℤ) • (a ⊗ₜ[ℤ] b) := by module
      _ = 0 := by rw [h2, h3, sub_zero]

end Arche.Developments.CubeAndTetrahedron.Claim3

import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace Arche.Developments.TwiceIsNothing.Claim4

open Module.End

/-!
Certificate for the claim `m4` of `dev.lin.invariant.diagonal.twice-is-nothing`: the example of the
section "After m times nothing".
-/

/-- The operator `P(x, y, z) = (z, x, y)` on complex triples. -/
def P : Module.End ℂ (Fin 3 → ℂ) where
  toFun v := ![v 2, v 0, v 1]
  map_add' v w := by
    ext i
    fin_cases i <;> rfl
  map_smul' c v := by
    ext i
    fin_cases i <;> rfl

/-- The number `e ^ (2 π i / 3)`. -/
noncomputable def w : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

/-- `w` is a primitive third root of unity. -/
theorem w_primitive : IsPrimitiveRoot w 3 := by
  simpa [w] using Complex.isPrimitiveRoot_exp 3 (by norm_num)

/-- The claim `m4`. -/
theorem certificate :
    (∀ x y z : ℂ, P ![x, y, z] = ![z, x, y]) ∧
    HasEigenvector P 1 ![1, 1, 1] ∧
    HasEigenvector P w ![1, w ^ 2, w] ∧
    HasEigenvector P (w ^ 2) ![1, w, w ^ 2] ∧
    ∃ b : Module.Basis (Fin 3) ℂ (Fin 3 → ℂ),
      b 0 = ![1, 1, 1] ∧ b 1 = ![1, w ^ 2, w] ∧ b 2 = ![1, w, w ^ 2] := by
  have h3 : w ^ 3 = 1 := w_primitive.pow_eq_one
  have hw : w ≠ 1 := w_primitive.ne_one (by norm_num)
  have hw2 : w ^ 2 ≠ 1 := w_primitive.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
  have hw3 : w ≠ w ^ 2 := fun h => hw2 (by linear_combination w * h + h3)
  have ne : ∀ a b : ℂ, (![1, a, b] : Fin 3 → ℂ) ≠ 0 := fun a b h => by
    simpa using congrFun h 0
  have e0 : HasEigenvector P 1 ![1, 1, 1] := by
    refine ⟨mem_eigenspace_iff.2 ?_, ne _ _⟩
    ext i
    fin_cases i <;> simp [P]
  have e1 : HasEigenvector P w ![1, w ^ 2, w] := by
    refine ⟨mem_eigenspace_iff.2 ?_, ne _ _⟩
    ext i
    fin_cases i
    · simp [P]
    · simp [P]
      linear_combination -h3
    · simp [P]
      ring
  have e2 : HasEigenvector P (w ^ 2) ![1, w, w ^ 2] := by
    refine ⟨mem_eigenspace_iff.2 ?_, ne _ _⟩
    ext i
    fin_cases i
    · simp [P]
    · simp [P]
      linear_combination -h3
    · simp [P]
      linear_combination -w * h3
  refine ⟨fun x y z => rfl, e0, e1, e2, ?_⟩
  have hinj : Function.Injective ![1, w, w ^ 2] := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  have hli : LinearIndependent ℂ ![![1, 1, 1], ![1, w ^ 2, w], ![1, w, w ^ 2]] := by
    refine eigenvectors_linearIndependent' P ![1, w, w ^ 2] hinj _ fun i => ?_
    fin_cases i
    · exact e0
    · exact e1
    · exact e2
  have hspan := (hli.span_eq_top_of_card_eq_finrank' (by simp)).ge
  refine ⟨Module.Basis.mk hli hspan, ?_, ?_, ?_⟩ <;> simp

end Arche.Developments.TwiceIsNothing.Claim4

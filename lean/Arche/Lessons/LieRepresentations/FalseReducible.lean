import Mathlib.Algebra.Lie.Submodule
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic

namespace Arche.Lessons.LieRepresentations.FalseReducible

open Module
attribute [local instance 100] LieRing.ofAssociativeRing

/-- The matrix `x ↦ (0 x; 0 0)`. -/
def matrix (x : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![0, x; 0, 0]

/-- These matrices commute. -/
lemma commute (x y : ℂ) : matrix x * matrix y = matrix y * matrix x := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrix, Matrix.mul_apply]

/-- The Lie algebra `ℂ` with bracket zero acts on `ℂ²` by the matrices. -/
instance : LieRingModule ℂ (Fin 2 → ℂ) where
  bracket x v := (matrix x).mulVec v
  add_lie x y v := by
    ext i; fin_cases i <;> simp [matrix, Matrix.mulVec, dotProduct]; ring
  lie_add x v w := Matrix.mulVec_add _ _ _
  leibniz_lie x y v := by
    change (matrix x).mulVec ((matrix y).mulVec v) = (matrix (x * y - y * x)).mulVec v +
      (matrix y).mulVec ((matrix x).mulVec v)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, commute, mul_comm x y, sub_self]
    ext i; fin_cases i <;> simp [matrix, Matrix.mulVec, dotProduct]

lemma act (x : ℂ) (v : Fin 2 → ℂ) : ⁅x, v⁆ = ![x * v 1, 0] := by
  change (matrix x).mulVec v = _
  ext i; fin_cases i <;> simp [matrix, Matrix.mulVec, dotProduct]

instance : LieModule ℂ ℂ (Fin 2 → ℂ) where
  smul_lie c x v := by
    rw [act, act]; ext i; fin_cases i <;> simp [mul_assoc]
  lie_smul c x v := by
    rw [act, act]; ext i; fin_cases i <;> simp [mul_left_comm]

/-- The line `ℂ(1,0)` is invariant. -/
def line : LieSubmodule ℂ ℂ (Fin 2 → ℂ) where
  toSubmodule := Submodule.span ℂ {![1, 0]}
  lie_mem := by
    intro x v _
    rw [act]
    exact Submodule.mem_span_singleton.mpr ⟨x * v 1, by ext i; fin_cases i <;> simp⟩

/-- A complement contains a vector `(s,1)`, which goes to `(1,0)`. -/
lemma no_complement (W : LieSubmodule ℂ ℂ (Fin 2 → ℂ)) : ¬ IsCompl line W := by
  intro h
  have m : ![0, 1] ∈ line ⊔ W := by rw [h.sup_eq_top]; trivial
  obtain ⟨a, ha, v, hv, e⟩ := (LieSubmodule.mem_sup _ _ _).mp m
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp ha
  have v1 : v 1 = 1 := by simpa using congrFun e 1
  have hw : ⁅(1 : ℂ), v⁆ ∈ line ⊓ W :=
    ⟨by
      rw [act, v1, one_mul]; exact Submodule.mem_span_singleton_self _, W.lie_mem hv⟩
  rw [h.inf_eq_bot, act, v1, one_mul] at hw
  exact one_ne_zero (congrFun (show ![(1 : ℂ), 0] = 0 from hw) 0)

/-- ring.lie-representations.false-reducible.witness. Not every representation splits. -/
theorem witness : ¬ ∀ (L : Type) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    (V : Type) [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
    [FiniteDimensional ℂ V] (U : LieSubmodule ℂ L V),
    ∃ W : LieSubmodule ℂ L V, IsCompl U W := by
  intro h
  obtain ⟨W, hW⟩ := h ℂ (Fin 2 → ℂ) line
  exact no_complement W hW

end Arche.Lessons.LieRepresentations.FalseReducible

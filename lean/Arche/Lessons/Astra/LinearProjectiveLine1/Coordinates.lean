import Arche.Lessons.CertFour.LinIwasawa.Line

namespace Arche.Lessons.Astra.LinearProjectiveLine1.Coordinates
open Matrix OnePoint
open scoped MatrixGroups LinearAlgebra.Projectivization
open Matrix.ProjGenLinGroup (mk)
open Arche.Lessons.CertFour.LinIwasawa.Line
variable {F : Type*} [Field F] [DecidableEq F]

/-- The inverse coordinate is read from any nonzero representative. -/
theorem coordinate (v : Fin 2 → F) (hv : v ≠ 0) :
    (equivProjectivization F).symm (Projectivization.mk F v hv) =
      if v 1 = 0 then ∞ else ((v 0 / v 1 : F) : OnePoint F) := by
  rw [equivProjectivization_symm_apply_mk, div_eq_inv_mul]

private theorem faithful {g h : PGL(2, F)} (e : ∀ x : OnePoint F, g • x = h • x) :
    g = h := by
  have fixed (x : OnePoint F) : (h⁻¹ * g) • x = x := by rw [mul_smul, e, inv_smul_smul]
  exact (inv_mul_eq_one.mp (eq_one_of_fix (fixed _) (fixed _) (fixed _))).symm

/-- Projective coordinates, action on representatives, and the faithful quotient. -/
theorem certificate (F : Type*) [Field F] [DecidableEq F] :
    (∀ L : ℙ F (Fin 2 → F), ∃! x : OnePoint F, equivProjectivization F x = L) ∧
    equivProjectivization F ∞ = Projectivization.mk F ![1, 0] (by simp) ∧
    (∀ z : F, equivProjectivization F z = Projectivization.mk F ![z, 1] (by simp)) ∧
    (∀ (v : Fin 2 → F) (hv : v ≠ 0),
      (equivProjectivization F).symm (Projectivization.mk F v hv) =
        if v 1 = 0 then ∞ else ((v 0 / v 1 : F) : OnePoint F)) ∧
    (∀ A : GL (Fin 2) F, (∀ x : OnePoint F,
      equivProjectivization F (A • x) = A • equivProjectivization F x) ∧
      (∀ z : F, A • (z : OnePoint F) = if A 1 0 * z + A 1 1 = 0 then ∞ else
        (((A 0 0 * z + A 0 1) / (A 1 0 * z + A 1 1) : F) : OnePoint F)) ∧
      A • (∞ : OnePoint F) = (if A 1 0 = 0 then ∞ else ((A 0 0 / A 1 0 : F) : OnePoint F)) ∧
      ∀ x : OnePoint F, mk A • x = A • x) ∧
    (∀ g h : PGL(2, F), (∀ x : OnePoint F, g • x = h • x) → g = h) ∧
    (∀ A B : GL (Fin 2) F, (∀ x : OnePoint F, A • x = B • x) ↔
      ∃ u : Fˣ, ∀ i j, A i j * u = B i j) ∧
    (∀ (A B : GL (Fin 2) F) (x : OnePoint F), (A * B) • x = A • B • x) ∧
    (Finite F → Nat.card (OnePoint F) = Nat.card F + 1) := by
  refine ⟨fun L => ⟨(equivProjectivization F).symm L, Equiv.apply_symm_apply _ _,
    fun y hy => (equivProjectivization F).injective (by rw [hy, Equiv.apply_symm_apply])⟩,
    rfl, fun _ => rfl, coordinate, ?_, fun _ _ => faithful, ?_, mul_smul, fun _ => card_line⟩
  · exact fun A => ⟨equivProjectivization_smul, fun _ => smul_some_eq_ite,
      smul_infty_eq_ite A, mk_smul A⟩
  · intro A B
    rw [← mk_eq]
    exact ⟨fun e => faithful (g := mk A) (h := mk B) e,
      fun h x => by rw [← mk_smul, ← mk_smul B, h]⟩

end Arche.Lessons.Astra.LinearProjectiveLine1.Coordinates

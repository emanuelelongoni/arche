import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.GroupTheory.Perm.Fin

set_option autoImplicit false

namespace Arche.Developments.OrbitMapFibres.Check02

/-!
Certificate for the check `dev.grp.actions.orbit-map.fibres-are-cosets.check-02`.

If `g • x = h • x` in an action of a group `G`, then both accepted answers `h⁻¹ * g` and
`g⁻¹ * h` fix `x`, and the element `g * h⁻¹` fixes `h • x`. The tempting wrong answer
`g * h⁻¹` need not fix `x`: in `S₃` acting on `Fin 3`, with `g = (1 2)`, `h = (1 2 3)`,
`x = 1` (the points `1, 2, 3` are `0, 1, 2`), `g • x = h • x` but `g * h⁻¹ = (1 3)` sends
`x` to `3`.
-/

section
variable {G X : Type} [Group G] [MulAction G X] {x : X} {g h : G}

/-- Accepted answer `h⁻¹ g`. -/
theorem hinv_g_fixes (e : g • x = h • x) : (h⁻¹ * g) • x = x := by
  rw [mul_smul, e, inv_smul_smul]

/-- Accepted answer `g⁻¹ h`. -/
theorem ginv_h_fixes (e : g • x = h • x) : (g⁻¹ * h) • x = x := by
  rw [mul_smul, ← e, inv_smul_smul]

/-- A claim of the explanation: `g h⁻¹` fixes `h • x`. -/
theorem g_hinv_fixes_hx (e : g • x = h • x) : (g * h⁻¹) • (h • x) = h • x := by
  rw [mul_smul, inv_smul_smul, e]

end

open Equiv in
/-- The wrong answer `g h⁻¹` is refuted in `S₃`. -/
theorem wrong_answer_refuted :
    (Equiv.swap (0 : Fin 3) 1) • (0 : Fin 3) = (finRotate 3) • (0 : Fin 3) ∧
    ((Equiv.swap (0 : Fin 3) 1) * (finRotate 3)⁻¹) • (0 : Fin 3) ≠ (0 : Fin 3) ∧
    (Equiv.swap (0 : Fin 3) 1) * (finRotate 3)⁻¹ = Equiv.swap 0 2 ∧
    ((Equiv.swap (0 : Fin 3) 1) * (finRotate 3)⁻¹) • (0 : Fin 3) = 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

theorem certificate :
    (∀ (G X : Type) [Group G] [MulAction G X] (x : X) (g h : G), g • x = h • x →
      (h⁻¹ * g) • x = x ∧ (g⁻¹ * h) • x = x) ∧
    (∀ (G X : Type) [Group G] [MulAction G X] (x : X) (g h : G), g • x = h • x →
      (g * h⁻¹) • (h • x) = h • x) ∧
    ((Equiv.swap (0 : Fin 3) 1) • (0 : Fin 3) = (finRotate 3) • (0 : Fin 3) ∧
    ((Equiv.swap (0 : Fin 3) 1) * (finRotate 3)⁻¹) • (0 : Fin 3) ≠ (0 : Fin 3) ∧
    (Equiv.swap (0 : Fin 3) 1) * (finRotate 3)⁻¹ = Equiv.swap 0 2 ∧
    ((Equiv.swap (0 : Fin 3) 1) * (finRotate 3)⁻¹) • (0 : Fin 3) = 2) :=
  ⟨fun _ _ _ _ _ _ _ e => ⟨hinv_g_fixes e, ginv_h_fixes e⟩,
   fun _ _ _ _ _ _ _ e => g_hinv_fixes_hx e,
   wrong_answer_refuted⟩

end Arche.Developments.OrbitMapFibres.Check02

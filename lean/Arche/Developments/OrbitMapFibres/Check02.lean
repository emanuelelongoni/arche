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

The question asks for a product of two factors, one of `g, g⁻¹` and one of `h, h⁻¹`, in either
order, that fixes `x` for every action. There are eight such words (`Word` below). Besides the
two accepted ones, `h * g⁻¹` is refuted in the same `S₃` instance, and the four words with equal
signs (`g * h`, `h * g`, `g⁻¹ * h⁻¹`, `h⁻¹ * g⁻¹`) are refuted with `g = h = (1 2 3)` and `x = 1`,
where `g • x = h • x` trivially; there `(1 2 3)² ` sends `1` to `3` and `(1 3 2)²` sends `1` to
`2`. `completeness` states the whole key: a word fixes `x` whenever `g • x = h • x`, in every
action of every group, exactly when it is `g⁻¹ * h` or `h⁻¹ * g`.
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

open Equiv in
/-- The remaining mixed word with opposite signs, `h g⁻¹`, is refuted in the same instance. -/
theorem h_ginv_refuted :
    (Equiv.swap (0 : Fin 3) 1) • (0 : Fin 3) = (finRotate 3) • (0 : Fin 3) ∧
    ((finRotate 3) * (Equiv.swap (0 : Fin 3) 1)⁻¹) • (0 : Fin 3) ≠ (0 : Fin 3) := by
  refine ⟨?_, ?_⟩ <;> decide

open Equiv in
/-- The four equal-sign words are refuted with `g = h = (1 2 3)` and `x = 1`. -/
theorem equal_signs_refuted :
    (finRotate 3) • (0 : Fin 3) = (finRotate 3) • (0 : Fin 3) ∧
    ((finRotate 3) * (finRotate 3)) • (0 : Fin 3) ≠ (0 : Fin 3) ∧
    ((finRotate 3) * (finRotate 3)) • (0 : Fin 3) ≠ (0 : Fin 3) ∧
    ((finRotate 3)⁻¹ * (finRotate 3)⁻¹) • (0 : Fin 3) ≠ (0 : Fin 3) ∧
    ((finRotate 3)⁻¹ * (finRotate 3)⁻¹) • (0 : Fin 3) ≠ (0 : Fin 3) ∧
    (finRotate 3 * finRotate 3) (0 : Fin 3) = 2 ∧
    ((finRotate 3)⁻¹ * (finRotate 3)⁻¹) (0 : Fin 3) = 1 := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- The eight words, coded as (first factor is `g`, `g` is inverted, `h` is inverted). -/
def word {G : Type} [Group G] : Bool × Bool × Bool → G → G → G
  | (true, false, false), g, h => g * h
  | (true, false, true), g, h => g * h⁻¹
  | (true, true, false), g, h => g⁻¹ * h
  | (true, true, true), g, h => g⁻¹ * h⁻¹
  | (false, false, false), g, h => h * g
  | (false, true, false), g, h => h * g⁻¹
  | (false, false, true), g, h => h⁻¹ * g
  | (false, true, true), g, h => h⁻¹ * g⁻¹

/-- Completeness of the key: among the eight words, exactly `g⁻¹ * h` (code `(true, true, false)`)
and `h⁻¹ * g` (code `(false, false, true)`) fix `x` whenever `g • x = h • x`, for every action. -/
theorem completeness (code : Bool × Bool × Bool) :
    (∀ (G X : Type) [Group G] [MulAction G X] (x : X) (g h : G), g • x = h • x →
      (word code g h) • x = x) ↔
    (code = (true, true, false) ∨ code = (false, false, true)) := by
  constructor
  · intro hall
    obtain ⟨a, b, c⟩ := code
    cases a <;> cases b <;> cases c
    · exact absurd (hall (Equiv.Perm (Fin 3)) (Fin 3) 0 (finRotate 3) (finRotate 3) rfl)
        (by decide)
    · simp
    · exact absurd (hall (Equiv.Perm (Fin 3)) (Fin 3) 0 (Equiv.swap 0 1) (finRotate 3) (by decide))
        (by decide)
    · exact absurd (hall (Equiv.Perm (Fin 3)) (Fin 3) 0 (finRotate 3) (finRotate 3) rfl)
        (by decide)
    · exact absurd (hall (Equiv.Perm (Fin 3)) (Fin 3) 0 (finRotate 3) (finRotate 3) rfl)
        (by decide)
    · exact absurd (hall (Equiv.Perm (Fin 3)) (Fin 3) 0 (Equiv.swap 0 1) (finRotate 3) (by decide))
        (by decide)
    · simp
    · exact absurd (hall (Equiv.Perm (Fin 3)) (Fin 3) 0 (finRotate 3) (finRotate 3) rfl)
        (by decide)
  · rintro (rfl | rfl)
    · intro G X _ _ x g h e
      exact ginv_h_fixes e
    · intro G X _ _ x g h e
      exact hinv_g_fixes e

theorem certificate :
    (∀ (G X : Type) [Group G] [MulAction G X] (x : X) (g h : G), g • x = h • x →
      (h⁻¹ * g) • x = x ∧ (g⁻¹ * h) • x = x) ∧
    (∀ (G X : Type) [Group G] [MulAction G X] (x : X) (g h : G), g • x = h • x →
      (g * h⁻¹) • (h • x) = h • x) ∧
    ((Equiv.swap (0 : Fin 3) 1) • (0 : Fin 3) = (finRotate 3) • (0 : Fin 3) ∧
    ((Equiv.swap (0 : Fin 3) 1) * (finRotate 3)⁻¹) • (0 : Fin 3) ≠ (0 : Fin 3) ∧
    (Equiv.swap (0 : Fin 3) 1) * (finRotate 3)⁻¹ = Equiv.swap 0 2 ∧
    ((Equiv.swap (0 : Fin 3) 1) * (finRotate 3)⁻¹) • (0 : Fin 3) = 2) ∧
    ((Equiv.swap (0 : Fin 3) 1) • (0 : Fin 3) = (finRotate 3) • (0 : Fin 3) ∧
    ((finRotate 3) * (Equiv.swap (0 : Fin 3) 1)⁻¹) • (0 : Fin 3) ≠ (0 : Fin 3)) ∧
    ((finRotate 3) • (0 : Fin 3) = (finRotate 3) • (0 : Fin 3) ∧
    ((finRotate 3) * (finRotate 3)) • (0 : Fin 3) ≠ (0 : Fin 3) ∧
    ((finRotate 3) * (finRotate 3)) • (0 : Fin 3) ≠ (0 : Fin 3) ∧
    ((finRotate 3)⁻¹ * (finRotate 3)⁻¹) • (0 : Fin 3) ≠ (0 : Fin 3) ∧
    ((finRotate 3)⁻¹ * (finRotate 3)⁻¹) • (0 : Fin 3) ≠ (0 : Fin 3) ∧
    (finRotate 3 * finRotate 3) (0 : Fin 3) = 2 ∧
    ((finRotate 3)⁻¹ * (finRotate 3)⁻¹) (0 : Fin 3) = 1) ∧
    (∀ code : Bool × Bool × Bool,
      (∀ (G X : Type) [Group G] [MulAction G X] (x : X) (g h : G), g • x = h • x →
        (word code g h) • x = x) ↔
      (code = (true, true, false) ∨ code = (false, false, true))) :=
  ⟨fun _ _ _ _ _ _ _ e => ⟨hinv_g_fixes e, ginv_h_fixes e⟩,
   fun _ _ _ _ _ _ _ e => g_hinv_fixes_hx e,
   wrong_answer_refuted,
   h_ginv_refuted,
   equal_signs_refuted,
   fun code => completeness code⟩

end Arche.Developments.OrbitMapFibres.Check02

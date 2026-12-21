import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.Scalar

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 200

open Pointwise

namespace Arche.Developments.LagrangeEqualCosets.Check07

/-!
Certificate for the check `dev.grp.cosets.lagrange.equal-cosets.check-07`.

In `S₃ = Equiv.Perm (Fin 3)` (letters `1, 2, 3` as `0, 1, 2`) let `H = {e, (1 2)}`,
`T = {e, (1 3), (2 3)}` and `T' = {e, (1 2 3), (1 3 2)}`. We certify that `H` is closed under
product and inverse, that the left cosets are as stated, that `T` and `T'` are both left
transversals (every element factors uniquely as `t h`), and that for `g = (1 3 2)` the factorisations are
`g = (2 3)(1 2)` for `T` and `g = (1 3 2) e` for `T'`, with no other choice of `t, h` working.
-/

abbrev G := Equiv.Perm (Fin 3)

/-- `H = {e, (1 2)}`. -/
def H : Finset G := {1, Equiv.swap 0 1}
/-- `T = {e, (1 3), (2 3)}`. -/
def T : Finset G := {1, Equiv.swap 0 2, Equiv.swap 1 2}
/-- `T' = {e, (1 2 3), (1 3 2)}`. -/
def T' : Finset G := {1, finRotate 3, (finRotate 3)⁻¹}
/-- `g = (1 3 2)`. -/
def g : G := (finRotate 3)⁻¹

theorem H_closed :
    (1 : G) ∈ H ∧ (∀ a ∈ H, ∀ b ∈ H, a * b ∈ H) ∧ (∀ a ∈ H, a⁻¹ ∈ H) := by
  unfold H; decide

theorem cosets :
    Equiv.swap (0 : Fin 3) 2 • (H : Set G) = {Equiv.swap 0 2, finRotate 3} ∧
    Equiv.swap (1 : Fin 3) 2 • (H : Set G) = {Equiv.swap 1 2, (finRotate 3)⁻¹} := by
  have h1 : (Equiv.swap (0 : Fin 3) 2) • H = {Equiv.swap 0 2, finRotate 3} := by
    unfold H; decide
  have h2 : (Equiv.swap (1 : Fin 3) 2) • H = {Equiv.swap 1 2, (finRotate 3)⁻¹} := by
    unfold H; decide
  constructor
  · have := congrArg (fun s : Finset G => (s : Set G)) h1
    simpa [Finset.coe_smul_finset] using this
  · have := congrArg (fun s : Finset G => (s : Set G)) h2
    simpa [Finset.coe_smul_finset] using this

theorem T_transversal :
    ∀ x : G, ∃! p : G × G, p.1 ∈ T ∧ p.2 ∈ H ∧ p.1 * p.2 = x := by
  unfold T H
  intro x
  have h : ∃ p : G × G, (p.1 ∈ T ∧ p.2 ∈ H ∧ p.1 * p.2 = x) ∧
      ∀ q : G × G, (q.1 ∈ T ∧ q.2 ∈ H ∧ q.1 * q.2 = x) → q = p := by
    revert x; decide
  exact h

theorem T'_transversal :
    ∀ x : G, ∃! p : G × G, p.1 ∈ T' ∧ p.2 ∈ H ∧ p.1 * p.2 = x := by
  unfold T' H
  intro x
  have h : ∃ p : G × G, (p.1 ∈ T' ∧ p.2 ∈ H ∧ p.1 * p.2 = x) ∧
      ∀ q : G × G, (q.1 ∈ T' ∧ q.2 ∈ H ∧ q.1 * q.2 = x) → q = p := by
    revert x; decide
  exact h

theorem key_T :
    ∀ t h : G, t ∈ T → h ∈ H → (t * h = g ↔ t = Equiv.swap 1 2 ∧ h = Equiv.swap 0 1) := by
  unfold T H g; decide

theorem key_T' :
    ∀ t h : G, t ∈ T' → h ∈ H → (t * h = g ↔ t = (finRotate 3)⁻¹ ∧ h = 1) := by
  unfold T' H g; decide

theorem explanation : (Equiv.swap (1 : Fin 3) 2)⁻¹ * g = Equiv.swap 0 1 := by
  unfold g; decide

/-- All claims of the check, with the sets written out. -/
theorem certificate :
    ((1 : Equiv.Perm (Fin 3)) ∈ ({1, Equiv.swap 0 1} : Finset (Equiv.Perm (Fin 3))) ∧
      (∀ a ∈ ({1, Equiv.swap 0 1} : Finset (Equiv.Perm (Fin 3))),
        ∀ b ∈ ({1, Equiv.swap 0 1} : Finset (Equiv.Perm (Fin 3))),
          a * b ∈ ({1, Equiv.swap 0 1} : Finset (Equiv.Perm (Fin 3)))) ∧
      (∀ a ∈ ({1, Equiv.swap 0 1} : Finset (Equiv.Perm (Fin 3))),
        a⁻¹ ∈ ({1, Equiv.swap 0 1} : Finset (Equiv.Perm (Fin 3))))) ∧
    (Equiv.swap (0 : Fin 3) 2 •
        (({1, Equiv.swap 0 1} : Finset (Equiv.Perm (Fin 3))) : Set (Equiv.Perm (Fin 3))) =
        {Equiv.swap 0 2, finRotate 3} ∧
      Equiv.swap (1 : Fin 3) 2 •
        (({1, Equiv.swap 0 1} : Finset (Equiv.Perm (Fin 3))) : Set (Equiv.Perm (Fin 3))) =
        {Equiv.swap 1 2, (finRotate 3)⁻¹}) ∧
    (∀ x : Equiv.Perm (Fin 3), ∃! p : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3),
      p.1 ∈ ({1, Equiv.swap 0 2, Equiv.swap 1 2} : Finset (Equiv.Perm (Fin 3))) ∧
      p.2 ∈ ({1, Equiv.swap 0 1} : Finset (Equiv.Perm (Fin 3))) ∧ p.1 * p.2 = x) ∧
    (∀ x : Equiv.Perm (Fin 3), ∃! p : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3),
      p.1 ∈ ({1, finRotate 3, (finRotate 3)⁻¹} : Finset (Equiv.Perm (Fin 3))) ∧
      p.2 ∈ ({1, Equiv.swap 0 1} : Finset (Equiv.Perm (Fin 3))) ∧ p.1 * p.2 = x) ∧
    (∀ t h : Equiv.Perm (Fin 3),
      t ∈ ({1, Equiv.swap 0 2, Equiv.swap 1 2} : Finset (Equiv.Perm (Fin 3))) →
      h ∈ ({1, Equiv.swap 0 1} : Finset (Equiv.Perm (Fin 3))) →
      (t * h = (finRotate 3)⁻¹ ↔ t = Equiv.swap 1 2 ∧ h = Equiv.swap 0 1)) ∧
    (∀ t h : Equiv.Perm (Fin 3),
      t ∈ ({1, finRotate 3, (finRotate 3)⁻¹} : Finset (Equiv.Perm (Fin 3))) →
      h ∈ ({1, Equiv.swap 0 1} : Finset (Equiv.Perm (Fin 3))) →
      (t * h = (finRotate 3)⁻¹ ↔ t = (finRotate 3)⁻¹ ∧ h = 1)) ∧
    ((Equiv.swap (1 : Fin 3) 2)⁻¹ * (finRotate 3)⁻¹ = Equiv.swap 0 1) :=
  ⟨H_closed, cosets, T_transversal, T'_transversal, key_T, key_T', explanation⟩

end Arche.Developments.LagrangeEqualCosets.Check07

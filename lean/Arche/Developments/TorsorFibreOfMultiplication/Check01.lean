import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Data.Fintype.Perm

set_option autoImplicit false

namespace Arche.Developments.TorsorFibreOfMultiplication.Check01

open Equiv.Perm

/-!
Certificate for the check `dev.grp.actions.torsors.fibre-of-multiplication.check-01`.

In S3 with H = K = A3 (`alternatingGroup (Fin 3)`) and c = (1 2 3) = `finRotate 3`
(points 1,2,3 are `0 1 2 : Fin 3`), the element c has exactly three expressions
(e, c), (c, e), (c², c²) in A3 × A3. With starting pair (h, k), the label of (h', k')
is `ψ (h') = h⁻¹ h'`. The label of (c², c²) is c² = (1 3 2) from (e, c), c = (1 2 3)
from (c, e), and e from (c², c²); the three labels are pairwise distinct, so the
matching in the answer key is the only correct one. The map φ(x) = (h x, x⁻¹ k)
recovers the expression: from (c, e) with x = c it gives (c², c²).
-/

/-- The symmetric group on three letters. -/
abbrev S3 := Equiv.Perm (Fin 3)

/-- The 3-cycle (1 2 3), as `0 → 1 → 2 → 0`. -/
def c : S3 := finRotate 3

/-- The label `ψ_start (h') = h⁻¹ h'`, where `start = (h, k)`. -/
def psi (start : S3 × S3) (h' : S3) : S3 := start.1⁻¹ * h'

/-- The map `φ_start (x) = (h x, x⁻¹ k)`, where `start = (h, k)`. -/
def phi (start : S3 × S3) (x : S3) : S3 × S3 := (start.1 * x, x⁻¹ * start.2)

/-- e, c, c² = c⁻¹ lie in A₃. -/
theorem members :
    (1 : S3) ∈ alternatingGroup (Fin 3) ∧ c ∈ alternatingGroup (Fin 3) ∧
      c⁻¹ ∈ alternatingGroup (Fin 3) := by
  simp only [mem_alternatingGroup]
  unfold c; decide

/-- c² = c⁻¹ in S3. -/
theorem c_sq : c * c = c⁻¹ := by
  unfold c; decide

/-- The pairs in A₃ × A₃ with product c are exactly the three expressions. -/
theorem fibre_exact :
    ∀ h k : S3, h ∈ alternatingGroup (Fin 3) → k ∈ alternatingGroup (Fin 3) →
      (h * k = c ↔ ((h, k) = (1, c) ∨ (h, k) = (c, 1) ∨ (h, k) = (c⁻¹, c⁻¹))) := by
  simp only [mem_alternatingGroup]
  unfold c; decide

/-- The labels of (c², c²) from the three starting expressions. -/
theorem labels :
    psi (1, c) c⁻¹ = c⁻¹ ∧ psi (c, 1) c⁻¹ = c ∧ psi (c⁻¹, c⁻¹) c⁻¹ = 1 := by
  unfold psi c; decide

/-- The three labels are pairwise distinct. -/
theorem labels_distinct : (1 : S3) ≠ c ∧ (1 : S3) ≠ c⁻¹ ∧ c ≠ c⁻¹ := by
  unfold c; decide

/-- φ recovers the expression: from (c, e) with x = c it gives (c², c²). -/
theorem phi_recovers : phi (c, 1) c = (c⁻¹, c⁻¹) := by
  unfold phi c; decide

/-- All parts of the check together. -/
theorem certificate :
    ((1 : S3) ∈ alternatingGroup (Fin 3) ∧ c ∈ alternatingGroup (Fin 3) ∧
      c⁻¹ ∈ alternatingGroup (Fin 3)) ∧
    (c * c = c⁻¹) ∧
    (∀ h k : S3, h ∈ alternatingGroup (Fin 3) → k ∈ alternatingGroup (Fin 3) →
      (h * k = c ↔ ((h, k) = (1, c) ∨ (h, k) = (c, 1) ∨ (h, k) = (c⁻¹, c⁻¹)))) ∧
    (psi (1, c) c⁻¹ = c⁻¹ ∧ psi (c, 1) c⁻¹ = c ∧ psi (c⁻¹, c⁻¹) c⁻¹ = 1) ∧
    ((1 : S3) ≠ c ∧ (1 : S3) ≠ c⁻¹ ∧ c ≠ c⁻¹) ∧
    (phi (c, 1) c = (c⁻¹, c⁻¹)) :=
  ⟨members, c_sq, fibre_exact, labels, labels_distinct, phi_recovers⟩

end Arche.Developments.TorsorFibreOfMultiplication.Check01

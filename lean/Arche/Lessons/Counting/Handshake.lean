import Mathlib

namespace Arche.Lessons.Counting.Handshake
open Finset
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

def degree (a b : E → V) (v : V) :=
  ∑ e, if v = a e ∨ v = b e then 1 else 0

/-- comb.count.handshake.proof, step 1. Edge labels distinguish parallel edges. -/
theorem ends (a b : E → V) (h : ∀ e, a e ≠ b e) :
    ∑ v, degree a b v = 2 * Fintype.card E := by
  unfold degree
  rw [sum_comm]
  have each (e : E) : (∑ v : V, if v = a e ∨ v = b e then 1 else 0) = 2 := by
    rw [← sum_filter]
    have pair : univ.filter (fun v => v = a e ∨ v = b e) = {a e, b e} := by
      ext
      simp
    rw [pair]
    simp [h e]
  simp [each, mul_comm]

/-- comb.count.handshake.proof, step 2. Reduce the incidence count modulo two. -/
theorem oddCount (a b : E → V) (h : ∀ e, a e ≠ b e) :
    Even #{v | Odd (degree a b v)} := by
  rw [← ZMod.natCast_eq_zero_iff_even]
  have total := congrArg (Nat.cast : ℕ → ZMod 2) (ends a b h)
  push_cast at total
  have residue (v : V) : (degree a b v : ZMod 2) =
      if Odd (degree a b v) then 1 else 0 := by
    split
    · exact ZMod.natCast_eq_one_iff_odd.mpr ‹_›
    · exact ZMod.natCast_eq_zero_iff_even.mpr (Nat.not_odd_iff_even.mp ‹¬ Odd _›)
  simp_rw [residue, ← sum_filter] at total
  simpa [show (2 : ZMod 2) = 0 by decide] using total
/-- comb.count.handshake.proof. Both conclusions for loopless multigraphs. -/
theorem handshake (a b : E → V) (h : ∀ e, a e ≠ b e) :
    ∑ v, degree a b v = 2 * Fintype.card E ∧ Even #{v | Odd (degree a b v)} :=
  ⟨ends a b h, oddCount a b h⟩

end Arche.Lessons.Counting.Handshake

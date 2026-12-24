import Mathlib
namespace Arche.Lessons.Dynamics.FalseCircle
open Function
abbrev C := AddCircle (1 : ℝ)
noncomputable def T (x : C) := x + ↑(1/3 : ℝ)

/-- top.dynamics.false-circle.witness -/
theorem counterexample : CompactSpace C ∧ ConnectedSpace C ∧ Continuous T ∧
    (∀ x, minimalPeriod T x = 3) ∧ ¬ ∃ x, T x = x := by
  have third : (↑(1/3 : ℝ) : C) ≠ 0 := by
    rw [Ne, AddCircle.coe_eq_zero_iff_of_mem_Ico (by constructor <;> norm_num)]
    norm_num
  have cube (x : C) : T (T (T x)) = x := by
    simp only [T, add_assoc, ← AddCircle.coe_add]
    norm_num
  have nofix (x : C) : T x ≠ x := fun h => third (add_left_cancel (h.trans (add_zero x).symm))
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact ⟨inferInstance, inferInstance, continuous_id.add continuous_const,
    fun x => minimalPeriod_eq_prime (show IsPeriodicPt T 3 x from cube x) (nofix x),
    fun ⟨x,h⟩ => nofix x h⟩

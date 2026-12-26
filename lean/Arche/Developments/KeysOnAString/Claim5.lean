import Arche.Lessons.Physics.Units
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.KeysOnAString.Claim5

open Matrix Module Arche.Lessons.Physics.Units

/-!
Certificate for the claim `m5` of `dev.phys.observers.one-constant.keys-on-a-string`, stated in the
section "What did we forget?" ("How many pure numbers can one make"). `rescale a l x` are the numbers
of the quantities `x`, with the rows `a` of a matrix as dimensions, after the change of units `l`, and
`power x c` is `x₁^c₁ ⋯ x_n^c_n`.
-/

/-- Claim `m5`. Let `A` be a real matrix with `n` rows `a₁, …, a_n` and `3` columns, `r` its rank, and `W` the span
of its columns in `ℝⁿ`. Then `W` has the dimension `r`; the number `x₁^c₁ ⋯ x_n^c_n` is unchanged
under all changes of units, for all positive `x`, if and only if `c` is orthogonal to `W`; and these
`c` form a subspace of the dimension `n - r`. -/
theorem certificate (n : ℕ) (a : Fin n → Fin 3 → ℝ) :
    let A : Matrix (Fin n) (Fin 3) ℝ := Matrix.of a
    let W : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ (Set.range A.col)
    let Pure : (Fin n → ℝ) → Prop := fun c =>
      ∀ x l, Positive x → Positive l → power (rescale a l x) c = power x c
    finrank ℝ W = A.rank ∧ (∀ c, Pure c ↔ ∀ w ∈ W, c ⬝ᵥ w = 0) ∧
      A.rank ≤ n ∧ ∃ K : Submodule ℝ (Fin n → ℝ), (∀ c, c ∈ K ↔ Pure c) ∧
        finrank ℝ K = n - A.rank := by
  intro A W Pure
  have hW : W = shifts a := (Matrix.range_mulVecLin A).symm
  have pure_iff (c : Fin n → ℝ) : Pure c ↔ c ∈ relations a := by
    have e (x l) (hx : Positive x) (hl : Positive l) :
        power (rescale a l x) c = power l (∑ i, c i • a i) * power x c := by
      rw [← power_power a c hl, ← power_mul (fun i => power_pos hl _) hx]; rfl
    constructor
    · intro h
      change ∑ i, c i • a i = 0
      have h1 := h (fun _ => 1) (fun j => Real.exp ((∑ i, c i • a i) j)) (fun _ => one_pos)
        (positive_exp _)
      rw [e _ _ (fun _ => one_pos) (positive_exp _), power_exp] at h1
      have h2 : power (fun _ : Fin n => (1 : ℝ)) c = 1 := by simp [power]
      rw [h2, mul_one, Real.exp_eq_one_iff] at h1
      exact dotProduct_self_eq_zero.1 h1
    · intro (h : ∑ i, c i • a i = 0) x l hx hl
      rw [e x l hx hl, h]
      simp [power]
  have hr : finrank ℝ (Submodule.span ℝ (Set.range a)) = A.rank :=
    (Matrix.finrank_span_range_row A).trans rfl
  have hd := finrank_relations a
  rw [hr] at hd
  refine ⟨by rw [hW, finrank_shifts, hr], fun c => ?_, by omega, relations a,
    fun c => (pure_iff c).symm, by omega⟩
  rw [pure_iff, mem_relations_iff, hW]

end Arche.Developments.KeysOnAString.Claim5

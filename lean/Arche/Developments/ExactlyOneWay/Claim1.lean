import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.ExactlyOneWay.Claim1

/-!
Certificate for the claim `m1` of `dev.mod.free.basis.exactly-one-way`, stated in the opening.
A family is a basis if it is linearly independent and spans the whole module.
-/

open Submodule

/-- One integer generates its multiples only. -/
theorem mem_multiples (n x : ℤ) : x ∈ span ℤ (Set.range ![n]) ↔ n ∣ x := by
  rw [Matrix.range_cons, Matrix.range_empty, Set.union_empty, mem_span_singleton]
  exact ⟨fun ⟨r, hr⟩ => ⟨r, by rw [← hr, smul_eq_mul, mul_comm]⟩,
    fun ⟨r, hr⟩ => ⟨r, by rw [hr, smul_eq_mul, mul_comm]⟩⟩

/-- An integer that does not divide `1` does not generate `ℤ`. -/
theorem not_generates {n : ℤ} (h : ¬ n ∣ 1) : span ℤ (Set.range ![n]) ≠ ⊤ := fun e =>
  h ((mem_multiples n 1).1 (e ▸ mem_top))

/-- The claim `m1`. -/
theorem certificate :
    -- the family `2, 3` generates `ℤ`, and neither member alone does
    span ℤ (Set.range ![(2 : ℤ), 3]) = ⊤ ∧
    span ℤ (Set.range ![(2 : ℤ)]) ≠ ⊤ ∧ span ℤ (Set.range ![(3 : ℤ)]) ≠ ⊤ ∧
    -- the coefficients `3, 0` and the coefficients `0, 2` both give `6`
    ((3 : ℤ) • (2 : ℤ) + (0 : ℤ) • (3 : ℤ) = 6 ∧ (0 : ℤ) • (2 : ℤ) + (2 : ℤ) • (3 : ℤ) = 6 ∧
      ((3 : ℤ), (0 : ℤ)) ≠ (0, 2)) ∧
    -- the family `2` is independent, and every family `2, x` is dependent
    LinearIndependent ℤ ![(2 : ℤ)] ∧ ∀ x : ℤ, ¬ LinearIndependent ℤ ![(2 : ℤ), x] := by
  refine ⟨eq_top_iff'.2 fun x => ?_, not_generates (by decide), not_generates (by decide),
    by decide, ?_, fun x h => ?_⟩
  · rw [Matrix.range_cons_cons_empty]
    exact mem_span_pair.2 ⟨-x, x, by simp only [smul_eq_mul]; ring⟩
  · refine Fintype.linearIndependent_iff.2 fun g hg i => ?_
    rw [Fin.sum_univ_one] at hg
    have h : g 0 * 2 = 0 := hg
    rw [Subsingleton.elim i 0]
    omega
  · have := (LinearIndependent.pair_iff.1 h x (-2) (by simp only [smul_eq_mul]; ring)).2
    omega

end Arche.Developments.ExactlyOneWay.Claim1

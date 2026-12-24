import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.Tactic

/-!
# Limits in a complete ring

The two properties (a) and (b) of `ring.completion.adic` for the module `R` over itself, read off
from Mathlib's `IsAdicComplete I R`, and the sum of a series whose terms lie in higher and higher
powers of the ideal.
-/

namespace Arche.Lessons.Completion.Limits

variable {R : Type*} [CommRing R] {I : Ideal R}

/-- Property (a): an element of all the powers is zero. -/
theorem eq_zero [IsAdicComplete I R] {x : R} (h : ∀ n, x ∈ I ^ n) : x = 0 := by
  refine IsHausdorff.haus (inferInstance : IsHausdorff I R) x fun n => ?_
  rw [SModEq.zero]
  simpa using h n

/-- Property (b): a sequence with `y (n+1) - y n ∈ I ^ n` has a limit. -/
theorem exists_limit [IsAdicComplete I R] (y : ℕ → R) (h : ∀ n, y (n + 1) - y n ∈ I ^ n) :
    ∃ L, ∀ n, L - y n ∈ I ^ n := by
  have key : ∀ m k, y (m + k) - y m ∈ I ^ m := by
    intro m k
    induction k with
    | zero => simp
    | succ k ih =>
      have := Ideal.add_mem _ (Ideal.pow_le_pow_right (Nat.le_add_right m k) (h (m + k))) ih
      simpa [add_assoc] using this
  obtain ⟨L, hL⟩ := IsPrecomplete.prec (inferInstance : IsPrecomplete I R) (f := y) (by
    intro m n hmn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    rw [SModEq.comm, SModEq.sub_mem]
    simpa using key m k)
  refine ⟨L, fun n => ?_⟩
  have := (hL n).symm
  rw [SModEq.sub_mem] at this
  simpa using this

/-- In a complete ring a series whose `n`-th term lies in `I ^ n` has a sum. -/
theorem exists_sum [IsAdicComplete I R] (z : ℕ → R) (hz : ∀ n, z n ∈ I ^ n) :
    ∃ L, ∀ n, L - ∑ k ∈ Finset.range n, z k ∈ I ^ n :=
  exists_limit (fun n => ∑ k ∈ Finset.range n, z k) fun n => by
    simpa [Finset.sum_range_succ] using hz n

/-- Conversely, (a) and (b) say that the ring is complete in the sense of Mathlib. -/
theorem isAdicComplete (ha : ∀ x : R, (∀ n, x ∈ I ^ n) → x = 0)
    (hb : ∀ y : ℕ → R, (∀ n, y (n + 1) - y n ∈ I ^ n) → ∃ L, ∀ n, L - y n ∈ I ^ n) :
    IsAdicComplete I R where
  haus' x hx := ha x fun n => by simpa [SModEq.zero] using hx n
  prec' y hy := by
    obtain ⟨L, hL⟩ := hb y fun n => by
      have := (hy (Nat.le_succ n)).symm
      rw [SModEq.sub_mem] at this
      simpa using this
    refine ⟨L, fun n => ?_⟩
    rw [SModEq.comm, SModEq.sub_mem]
    simpa using hL n

end Arche.Lessons.Completion.Limits

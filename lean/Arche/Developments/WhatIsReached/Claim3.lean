import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Data.Set.Finite.Lattice

set_option autoImplicit false

namespace Arche.Developments.WhatIsReached.Claim3

/-!
Certificate for the claim `m3` of `dev.lin.spaces.span.what-is-reached`: the span of the unit
sequences in the space of all sequences.
-/

/-- The unit sequence `e n`: it is 1 at the place `n` and 0 elsewhere. -/
def e (K : Type*) [Field K] (n : ℕ) : ℕ → K := fun k => if k = n then 1 else 0

/-- A sequence is a combination of the unit sequences exactly when only finitely many of its terms
are not 0. -/
theorem mem_span_iff {K : Type*} [Field K] (x : ℕ → K) :
    x ∈ Submodule.span K (Set.range (e K)) ↔ {n | x n ≠ 0}.Finite := by
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨n, rfl⟩ := hx
      refine (Set.finite_singleton n).subset fun k hk => ?_
      by_contra hne
      exact hk (by simpa [e] using hne)
    | zero => simp
    | add x y _ _ hx hy =>
      refine (hx.union hy).subset fun k hk => ?_
      by_contra hne
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hne
      exact hk (by simp [hne.1, hne.2])
    | smul r x _ hx =>
      refine hx.subset fun k hk hne => hk ?_
      simp [hne]
  · intro h
    have hx : x = ∑ n ∈ h.toFinset, x n • e K n := by
      ext k
      simp only [Finset.sum_apply, Pi.smul_apply, e, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      split_ifs with hk
      · rfl
      · simpa using hk
    rw [hx]
    exact Submodule.sum_mem _ fun n _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)

/-- The claim `m3`. -/
theorem certificate (K : Type*) [Field K] :
    -- the span consists of the sequences with only finitely many nonzero terms
    (∀ x : ℕ → K, x ∈ Submodule.span K (Set.range (e K)) ↔ {n | x n ≠ 0}.Finite) ∧
    -- the sequence `(1, 1, 1, ...)` is not in it
    (fun _ => 1 : ℕ → K) ∉ Submodule.span K (Set.range (e K)) := by
  refine ⟨mem_span_iff, fun h => ?_⟩
  have hf := (mem_span_iff _).1 h
  simp only [ne_eq, one_ne_zero, not_false_eq_true, Set.ofPred_true] at hf
  exact Set.infinite_univ hf

end Arche.Developments.WhatIsReached.Claim3

import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.Span.Basic

set_option autoImplicit false

namespace Arche.Developments.OneName.Claim6

/-!
Certificate for the claim `m6` of `dev.lin.bases.basis.one-name`: the sequences `e i` in the space
of all sequences. A sequence is a function on `0, 1, 2, ...`.
-/

/-- The sequence with 1 at the place `i` and 0 at all other places. -/
def e (K : Type*) [Field K] (i : ℕ) : ℕ → K := fun n => if n = i then 1 else 0

/-- The sequences that are 0 from some place on form a subspace. -/
def endsInZeros (K : Type*) [Field K] : Submodule K (ℕ → K) where
  carrier := {a | ∃ N, ∀ n, N ≤ n → a n = 0}
  zero_mem' := ⟨0, fun _ _ => rfl⟩
  add_mem' := by
    rintro a b ⟨N, hN⟩ ⟨M, hM⟩
    refine ⟨max N M, fun n hn => ?_⟩
    rw [Pi.add_apply, hN n (le_trans (le_max_left _ _) hn), hM n (le_trans (le_max_right _ _) hn),
      add_zero]
  smul_mem' := by
    rintro c a ⟨N, hN⟩
    exact ⟨N, fun n hn => by rw [Pi.smul_apply, hN n hn, smul_zero]⟩

/-- The span of the `e i` consists of the sequences that are 0 from some place on. -/
theorem span_e (K : Type*) [Field K] :
    Submodule.span K (Set.range (e K)) = endsInZeros K := by
  refine le_antisymm (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨i, rfl⟩
    exact ⟨i + 1, fun n hn => ite_eq_right (by omega)⟩
  · rintro a ⟨N, hN⟩
    have h : a = ∑ i ∈ Finset.range N, a i • e K i := by
      ext n
      by_cases hn : n < N
      · simp [e, Finset.sum_apply, hn]
      · simp [e, Finset.sum_apply, hn, hN n (not_lt.1 hn)]
    rw [h]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- The claim `m6`. -/
theorem certificate (K : Type*) [Field K] :
    -- the `e i` are independent
    LinearIndependent K (e K) ∧
    -- their span consists exactly of the sequences that are 0 from some place on
    (∀ a : ℕ → K, a ∈ Submodule.span K (Set.range (e K)) ↔ ∃ N, ∀ n, N ≤ n → a n = 0) ∧
    -- the constant sequence 1 is not in it
    (fun _ => 1 : ℕ → K) ∉ Submodule.span K (Set.range (e K)) := by
  refine ⟨?_, fun a => by rw [span_e]; rfl, ?_⟩
  · have h : e K = fun i => Pi.single i 1 := by
      ext i n
      simp [e, Pi.single_apply]
    rw [h]
    exact Pi.linearIndependent_single_one ℕ K
  · rw [span_e]
    rintro ⟨N, hN⟩
    exact one_ne_zero (hN N le_rfl)

end Arche.Developments.OneName.Claim6

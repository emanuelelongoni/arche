import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Algebra.Polynomial.Eval.SMul

set_option autoImplicit false

namespace Arche.Developments.EquationsOfASubspace.Claim4

open Module Polynomial

/-!
Certificate for the claim `m4` of `dev.lin.dual.annihilator.equations-of-a-subspace`, stated in
the section "Where finiteness is needed".
-/

/-- The span of the functionals "coefficient of `X ^ n`", for `n = 0, 1, 2, ...`. -/
noncomputable def coefficients (K : Type*) [Field K] : Submodule K (Dual K K[X]) :=
  Submodule.span K (Set.range fun n : ℕ => lcoeff K n)

/-- An element of the span looks at finitely many coefficients only: it is 0 at all high powers
of `X`. -/
theorem eventually_zero {K : Type*} [Field K] {f : Dual K K[X]} (hf : f ∈ coefficients K) :
    ∃ N : ℕ, ∀ n ≥ N, f (X ^ n) = 0 := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨k, rfl⟩ := hf
    refine ⟨k + 1, fun n hn => ?_⟩
    change (X ^ n : K[X]).coeff k = 0
    rw [coeff_X_pow, ite_eq_right (by omega)]
  | zero => exact ⟨0, fun n _ => rfl⟩
  | add f g _ _ hf hg =>
    obtain ⟨M, hM⟩ := hf
    obtain ⟨N, hN⟩ := hg
    refine ⟨max M N, fun n hn => ?_⟩
    rw [LinearMap.add_apply, hM n (le_trans (le_max_left _ _) hn),
      hN n (le_trans (le_max_right _ _) hn), add_zero]
  | smul c f _ hf =>
    obtain ⟨M, hM⟩ := hf
    exact ⟨M, fun n hn => by rw [LinearMap.smul_apply, hM n hn, smul_zero]⟩

/-- The claim `m4`, for every field `K`. -/
theorem certificate (K : Type*) [Field K] :
    -- the only common zero of `F` is 0
    (∀ p : K[X], (∀ f ∈ coefficients K, f p = 0) ↔ p = 0) ∧
    -- `p ↦ p(1)` is a functional, and it is not in `F`
    (∃ e : Dual K K[X], (∀ p, e p = p.eval 1) ∧ e ∉ coefficients K) ∧
    -- although `p(1) = 0` whenever all coefficients of `p` are 0
    (∀ p : K[X], (∀ n, p.coeff n = 0) → p.eval 1 = 0) := by
  refine ⟨fun p => ⟨fun h => ?_, ?_⟩, ⟨leval 1, fun p => rfl, fun h => ?_⟩, fun p h => ?_⟩
  · ext n
    exact h (lcoeff K n) (Submodule.subset_span ⟨n, rfl⟩)
  · rintro rfl f _
    exact map_zero f
  · obtain ⟨N, hN⟩ := eventually_zero h
    have h1 := hN N le_rfl
    rw [leval_apply, eval_pow, eval_X, one_pow] at h1
    exact one_ne_zero h1
  · have : p = 0 := by
      ext n
      exact h n
    rw [this, eval_zero]

end Arche.Developments.EquationsOfASubspace.Claim4

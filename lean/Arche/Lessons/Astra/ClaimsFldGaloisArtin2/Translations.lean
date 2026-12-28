import Mathlib

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsFldGaloisArtin2.Translations

noncomputable section

open RatFunc (X C)
open IntermediateField algebraAdjoinAdjoin

abbrev Aut (K : Type*) [Field K] := RatFunc K ≃ₐ[K] RatFunc K

variable {K : Type*} [Field K]

private theorem affine (a b : K) (ha : a ≠ 0) : ∃ σ : Aut K, σ X = C a * X + C b := by
  let := invertibleOfNonzero ha
  refine ⟨IsFractionRing.fieldEquivOfAlgEquiv K (RatFunc K) (RatFunc K)
    (Polynomial.algEquivCMulXAddC a b), ?_⟩
  rw [← RatFunc.algebraMap_X, IsFractionRing.fieldEquivOfAlgEquiv_algebraMap]
  simp

private theorem infinite_degree (K : Type*) [Field K] : ¬ FiniteDimensional K (RatFunc K) := by
  intro h
  exact Algebra.transcendental_iff_not_isAlgebraic.mp
    (inferInstance : Algebra.Transcendental K (RatFunc K))
    (Algebra.IsAlgebraic.of_finite K (RatFunc K))

private theorem periodic [CharZero K] (σ : Aut K) (hσ : σ X = X + 1)
    (f : RatFunc K) (hf : σ f = f) : ∃ c, f = C c := by
  have powX (n : ℕ) : (σ ^ n) X = X + (n : RatFunc K) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, AlgEquiv.mul_apply, hσ, map_add, map_one, ih]; push_cast; ring
  have powf (n : ℕ) : (σ ^ n) f = f := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, AlgEquiv.mul_apply, hf, ih]
  have hinj : Function.Injective (fun n : ℕ => (σ ^ n) X) := by
    intro m n h
    dsimp only at h
    rw [powX, powX] at h
    exact Nat.cast_injective (add_left_cancel h)
  apply f.minpolyX_eq_zero_iff.mp
  apply Polynomial.map_injective (algebraMap K⟮f⟯ (RatFunc K)) (RingHom.injective _)
  rw [Polynomial.map_zero, RatFunc.minpolyX_map]
  apply Polynomial.eq_zero_of_infinite_isRoot
  apply (Set.infinite_range_of_injective hinj).mono
  rintro _ ⟨n, rfl⟩
  simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, RatFunc.minpolyX, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map_algebraMap,
    Polynomial.aeval_algHom_apply, RatFunc.aeval_X_left_eq_algebraMap]
  change (σ ^ n) _ - f * (σ ^ n) _ = 0
  have he : algebraMap (Polynomial K) (RatFunc K) f.num =
      f * algebraMap (Polynomial K) (RatFunc K) f.denom :=
    (div_eq_iff (RatFunc.algebraMap_ne_zero f.denom_ne_zero)).mp (RatFunc.num_div_denom f)
  rw [he, map_mul, powf, sub_self]

theorem common :
    (∃ σ τ : Aut ℝ, σ X = -X ∧ τ X = 1 - X) ∧
    (∀ σ τ : Aut ℝ, σ X = -X → τ X = 1 - X →
      ∀ f : RatFunc ℝ, σ f = f → τ f = f → ∃ c, f = C c) ∧
    ¬ FiniteDimensional ℝ (RatFunc ℝ) := by
  refine ⟨?_, ?_, infinite_degree ℝ⟩
  · obtain ⟨σ, hσ⟩ := affine (-1 : ℝ) 0 (by norm_num)
    obtain ⟨τ, hτ⟩ := affine (-1 : ℝ) 1 (by norm_num)
    exact ⟨σ, τ, by simpa using hσ, by simpa [sub_eq_add_neg, add_comm] using hτ⟩
  · intro σ τ hσ hτ f hs ht
    apply periodic (σ * τ) _ f (by rw [AlgEquiv.mul_apply, ht, hs])
    rw [AlgEquiv.mul_apply, hτ, map_sub, map_one, hσ, sub_neg_eq_add, add_comm]

end
end Arche.Lessons.Astra.ClaimsFldGaloisArtin2.Translations


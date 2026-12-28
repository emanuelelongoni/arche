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

attribute [-instance] DivisionRing.toRatAlgebra

theorem benchTranslations :
    (∃ G : Subgroup (Aut ℚ),
      (∀ σ, σ ∈ G ↔ ∃ m : ℤ, σ X = X + (m : RatFunc ℚ)) ∧
      (∀ m : ℤ, ∃ σ ∈ G, σ X = X + (m : RatFunc ℚ)) ∧
      (∀ f : RatFunc ℚ, (∀ σ ∈ G, σ f = f) ↔ ∃ c, f = C c) ∧
      ∃ δ : Aut ℚ, δ X = 2 * X ∧ δ ∉ G) ∧ ¬ FiniteDimensional ℚ (RatFunc ℚ) := by
  let G : Subgroup (Aut ℚ) := {
    carrier := {σ | ∃ m : ℤ, σ X = X + (m : RatFunc ℚ)}
    one_mem' := ⟨0, by simp⟩
    mul_mem' := by
      rintro σ τ ⟨m, hm⟩ ⟨n, hn⟩
      exact ⟨m + n, by rw [AlgEquiv.mul_apply, hn, map_add, hm, map_intCast,
        Int.cast_add, add_assoc]⟩
    inv_mem' := by
      rintro σ ⟨m, hm⟩
      refine ⟨-m, σ.injective ?_⟩
      rw [map_add, hm, map_intCast, Int.cast_neg, ← AlgEquiv.mul_apply, mul_inv_cancel]
      simp }
  have allm (m : ℤ) : ∃ σ ∈ G, σ X = X + (m : RatFunc ℚ) := by
    obtain ⟨σ, hσ⟩ := affine (1 : ℚ) m one_ne_zero
    simp only [map_one, one_mul, map_intCast] at hσ
    exact ⟨σ, ⟨m, hσ⟩, hσ⟩
  refine ⟨⟨G, fun _ => Iff.rfl, allm, ?_, ?_⟩, infinite_degree ℚ⟩
  · intro f
    constructor
    · intro h
      obtain ⟨σ, hσ, he⟩ := allm 1
      exact periodic σ (by simpa using he) f (h σ hσ)
    · rintro ⟨c, rfl⟩ σ _
      exact σ.commutes c
  · obtain ⟨δ, hδ⟩ := affine (2 : ℚ) 0 (by norm_num)
    norm_num at hδ
    refine ⟨δ, hδ, ?_⟩
    rintro ⟨m, hm⟩
    have hx : (X : RatFunc ℚ) = algebraMap ℚ (RatFunc ℚ) (m : ℚ) := by
      rw [map_intCast]
      linear_combination hm - hδ
    apply RatFunc.transcendental_X (K := ℚ)
    rw [hx]
    exact isAlgebraic_algebraMap _

theorem benchEight (K : Type*) [Field K] [Fintype K] (hK : Fintype.card K = 8) :
    ∃ σ : K ≃+* K, (∀ x, σ x = x ^ 2) ∧
      ∃ F : Subfield K, (∀ x, x ∈ F ↔ id x = x ∧ σ x = x) ∧
        (∀ x, x ∈ F ↔ x = 0 ∨ x = 1) ∧ Module.finrank F K = 3 := by
  have : CharP K 2 := charP_of_card_eq_prime_pow (f := 3) hK
  let σ := frobeniusEquiv K 2
  let F := σ.toRingHom.eqLocusField (RingHom.id K)
  have fixed (x : K) : x ∈ F ↔ x = 0 ∨ x = 1 := by
    change x ^ 2 = x ↔ _
    rw [pow_two]
    exact IsIdempotentElem.iff_eq_zero_or_one
  refine ⟨σ, fun _ => rfl, F, fun x => ⟨fun h => ⟨rfl, h⟩, fun h => h.2⟩, fixed, ?_⟩
  have hF : Nat.card F = 2 := by
    have he : (F : Set K) = {0, 1} := Set.ext fixed
    change Nat.card ↥(F : Set K) = 2
    rw [he, Nat.card_coe_set_eq, Set.ncard_pair zero_ne_one]
  have hc := Module.natCard_eq_pow_finrank (K := F) (V := K)
  rw [hF, Nat.card_eq_fintype_card, hK] at hc
  exact Nat.pow_right_injective (a := 2) le_rfl hc.symm

theorem benchComplex :
    ∃ G : Subgroup (Equiv.Perm ℂ),
      (∀ σ, σ ∈ G ↔ (∀ z, σ z = z) ∨ ∀ z, σ z = -z) ∧
      (∀ σ ∈ G, ∀ z w, σ (z + w) = σ z + σ w) ∧
      ∀ z, (∀ σ ∈ G, σ z = z) ↔ z = 0 := by
  let N : Equiv.Perm ℂ := (AddEquiv.neg ℂ).toEquiv
  let G : Subgroup (Equiv.Perm ℂ) := {
    carrier := {σ | σ = 1 ∨ σ = N}
    one_mem' := Or.inl rfl
    mul_mem' := by
      rintro σ τ (rfl | rfl) (rfl | rfl)
      · exact Or.inl (one_mul _)
      · exact Or.inr (one_mul _)
      · exact Or.inr (mul_one _)
      · exact Or.inl (Equiv.ext fun z => neg_neg z)
    inv_mem' := by
      rintro σ (rfl | rfl)
      · exact Or.inl inv_one
      · exact Or.inr rfl }
  refine ⟨G, ?_, ?_, ?_⟩
  · intro σ
    constructor
    · rintro (rfl | rfl)
      · exact Or.inl fun _ => rfl
      · exact Or.inr fun _ => rfl
    · exact Or.imp (fun h => Equiv.ext h) (fun h => Equiv.ext h)
  · rintro σ (rfl | rfl) z w
    · rfl
    · exact neg_add z w
  · intro z
    constructor
    · intro h
      exact neg_eq_self.mp (h N (Or.inr rfl))
    · rintro rfl σ (rfl | rfl)
      · rfl
      · exact neg_zero

theorem bench : (type_of% benchTranslations) ∧ (type_of% @benchEight) ∧
    (type_of% benchComplex) :=
  ⟨benchTranslations, @benchEight, benchComplex⟩

end
end Arche.Lessons.Astra.ClaimsFldGaloisArtin2.Translations


import Mathlib

namespace Arche.Lessons.CommutativeRings.MinimalGenerators

open Submodule IsLocalRing
attribute [local instance] Ideal.Quotient.field
variable {R M ι : Type*} [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M]
  [Module.Finite R M]
local notation "k" => R ⧸ maximalIdeal R
local notation "U" => (maximalIdeal R • (⊤ : Submodule R M))

/-- x.ring.comm.minimal-generators.solution, reduction modulo the maximal ideal. -/
theorem reduction (s : Set M) : span R s = ⊤ ↔ span k ((U).mkQ '' s) = ⊤ := by
  conv_rhs => rw [← restrictScalars_eq_top_iff R]
  rw [restrictScalars_span R k Ideal.Quotient.mk_surjective,
    ← map_span, Submodule.map_mkQ_eq_top, sup_comm]
  refine ⟨fun h => by rw [h, top_sup_eq], fun h => ?_⟩
  exact eq_top_iff.mpr (le_of_le_smul_of_le_jacobson Module.Finite.fg_top
    (ringJacobson_eq_maximalIdeal R).ge h.ge)

/-- x.ring.comm.minimal-generators.solution, indexed families of arbitrary cardinality. -/
theorem size (x : ι → M) (gen : span R (Set.range x) = ⊤)
    (minimal : ∀ i, span R (x '' (Set.univ \ {i})) ≠ ⊤) :
    Finite ι ∧ Nat.card ι = Module.finrank k (M ⧸ U) := by
  classical
  let v := (U).mkQ ∘ x
  have full : span k (Set.range v) = ⊤ := by
    rw [Set.range_comp]
    exact (reduction (R := R) _).mp gen
  have independent : LinearIndependent k v := by
    apply linearIndependent_iff_notMem_span.mpr
    intro i hi
    apply minimal i
    apply (reduction (R := R) _).mpr
    rw [← Set.image_comp]
    apply eq_top_iff.mpr
    rw [← full]
    apply span_le.mpr
    rintro _ ⟨j, rfl⟩
    by_cases e : j = i
    · subst j
      exact hi
    exact subset_span ⟨j, by simp [e], rfl⟩
  let b := Module.Basis.mk independent full.ge
  have : Module.Finite k (M ⧸ U) := Module.Finite.of_restrictScalars_finite R _ _
  have := independent.finite
  let := Fintype.ofFinite ι
  exact ⟨inferInstance, by rw [Nat.card_eq_fintype_card, Module.finrank_eq_card_basis b]⟩

/-- x.ring.comm.minimal-generators.solution, the two irredundant systems over the integers. -/
theorem integers :
    Ideal.span ({1} : Set ℤ) = ⊤ ∧ Ideal.span (∅ : Set ℤ) ≠ ⊤ ∧
    Ideal.span ({2, 3} : Set ℤ) = ⊤ ∧ Ideal.span ({2} : Set ℤ) ≠ ⊤ ∧
    Ideal.span ({3} : Set ℤ) ≠ ⊤ := by
  refine ⟨by simp, by simp, ?_, ?_, ?_⟩
  · let J := Ideal.span ({2, 3} : Set ℤ)
    apply (Ideal.eq_top_iff_one _).mpr
    have h := J.sub_mem (show (3 : ℤ) ∈ J from Ideal.subset_span (by simp))
      (show (2 : ℤ) ∈ J from Ideal.subset_span (by simp))
    exact h
  · rw [Ne, Ideal.eq_top_iff_one, Ideal.mem_span_singleton]
    decide
  · rw [Ne, Ideal.eq_top_iff_one, Ideal.mem_span_singleton]
    decide

/-- x.ring.comm.minimal-generators.solution, local result and integer counterexample. -/
theorem solution (x : ι → M) :
    ((span R (Set.range x) = ⊤) ↔ span k ((U).mkQ '' Set.range x) = ⊤) ∧
    (span R (Set.range x) = ⊤ → (∀ i, span R (x '' (Set.univ \ {i})) ≠ ⊤) →
      Finite ι ∧ Nat.card ι = Module.finrank k (M ⧸ U)) ∧
    Ideal.span ({1} : Set ℤ) = ⊤ ∧ Ideal.span (∅ : Set ℤ) ≠ ⊤ ∧
    Ideal.span ({2, 3} : Set ℤ) = ⊤ ∧ Ideal.span ({2} : Set ℤ) ≠ ⊤ ∧
    Ideal.span ({3} : Set ℤ) ≠ ⊤ :=
  ⟨reduction _, size x, integers⟩

end Arche.Lessons.CommutativeRings.MinimalGenerators

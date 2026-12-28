import Arche.Lessons.Transcendental.SymmetricFunctions
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Factorization.PrimePow

noncomputable section
namespace Arche.Lessons.Astra.ClaimsFldGaloisArtin2.Variables

open IntermediateField Module
open Arche.Lessons.Transcendental.SymmetricFunctions hiding Rat
attribute [-instance] DivisionRing.toRatAlgebra

abbrev L (n : ℕ) := FractionRing (MvPolynomial (Fin n) ℚ)

/-- The action renames the indeterminates. Its invariant field consists precisely
of rational functions in the elementary symmetric polynomials. -/
theorem symmetric (n : ℕ) :
    (∀ σ i, act ℚ n σ (var ℚ n i) = var ℚ n (σ i)) ∧
    (∀ z : L n, (∀ σ, act ℚ n σ z = z) ↔ z ∈ adjoin ℚ (Set.range (symm ℚ n))) ∧
    finrank (adjoin ℚ (Set.range (symm ℚ n))) (L n) = n.factorial := by
  obtain ⟨hact, hfix, ⟨_, hdeg, _⟩, _⟩ :=
    Arche.Lessons.Transcendental.SymmetricFunctions.symmetric.{0,0} ℚ n
  exact ⟨hact, fun z => (hfix z).symm, hdeg⟩

/-- Cayley's permutations act on the variables. Taking their fixed field gives
all the automorphisms over it, and taking invariants again recovers the field. -/
theorem every_group (G : Type*) [Group G] [Finite G] :
    ∃ K : IntermediateField ℚ (L (Nat.card G)),
      FiniteDimensional K (L (Nat.card G)) ∧
      (∀ z : L (Nat.card G), z ∈ K ↔ ∀ σ : Gal(L (Nat.card G)/K), σ z = z) ∧
      Nonempty (G ≃* Gal(L (Nat.card G)/K)) := by
  obtain ⟨H, ⟨g⟩⟩ := (Arche.Lessons.Permutations.Cayley.left_multiplication G).2.2.2 _
    inferInstance rfl
  have inj := action_injective (var ℚ (Nat.card G)) (var_independent ℚ _) (act ℚ _)
    (symmetric _).1
  let r := H.equivMapOfInjective _ inj
  let J := H.map (act ℚ (Nat.card G))
  have : Finite J := Finite.of_equiv _ r.toEquiv
  obtain ⟨fd, _, _, e, he⟩ := artin (K := ℚ) (M := L (Nat.card G)) J
  refine ⟨fixedField J, fd, fun z => ⟨?_, ?_⟩, ⟨(g.trans r).trans e⟩⟩
  · intro hz σ
    obtain ⟨j, rfl⟩ := e.surjective σ
    rw [he]
    exact (mem_fixedField_iff J z).mp hz _ j.property
  · intro hz
    refine (mem_fixedField_iff J z).mpr fun j hj => ?_
    exact (he ⟨j, hj⟩ z).symm.trans (hz _)


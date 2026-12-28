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


/-- The p-th power map here need not be the *prime* Frobenius.
The cardinality itself forces p to be a power of the characteristic. -/
theorem finite_field (p n : ℕ) (hn : 1 ≤ n) (E : Type*) [Field E] [Finite E]
    (hc : Nat.card E = p ^ n) :
    ∃ σ : Gal(E/(⊥ : Subfield E)), (∀ x, σ x = x ^ p) ∧
      (∀ τ, τ ∈ Subgroup.zpowers σ ↔ ∃ k : ℕ, σ ^ k = τ) ∧
      Nat.card (Subgroup.zpowers σ) = n ∧
      Nat.card (fixedField (Subgroup.zpowers σ)) = p ∧
      finrank (fixedField (Subgroup.zpowers σ)) E = n := by
  classical
  let := Fintype.ofFinite E
  let K := (⊥ : Subfield E)
  let := Fintype.ofFinite K
  obtain ⟨q, hchar, m, hq, hm⟩ := FiniteField.card' E
  have : Fact q.Prime := ⟨hq⟩
  have hk : Fintype.card K = q := Subfield.fintypeCard_bot E q
  rw [Nat.card_eq_fintype_card] at hc
  obtain ⟨d, rfl⟩ := Nat.exists_base_eq_prime_pow_of_prime_pow_eq_base_pow hq
    (by omega : n ≠ 0) (hm.symm.trans hc)
  have hdim : finrank K E = d * n := by
    apply Nat.pow_right_injective hq.two_le
    have h := Module.card_eq_pow_finrank (K := K) (V := E)
    rw [hk] at h
    exact h.symm.trans (hc.trans (pow_mul _ _ _).symm)
  have hd : 0 < d := Nat.pos_of_mul_pos_right (hdim ▸ Module.finrank_pos (R := K) (M := E))
  let φ := FiniteField.frobeniusAlgEquivOfAlgebraic K E
  have ho : orderOf φ = d * n :=
    (FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic K E).trans hdim
  have hgroup : Nat.card (Subgroup.zpowers (φ ^ d)) = n := by
    rw [Nat.card_zpowers, orderOf_pow_of_dvd hd.ne' (by rw [ho]; exact dvd_mul_right _ _),
      ho, Nat.mul_div_cancel_left _ hd]
  have hdegree := (finrank_fixedField_eq_card _).trans hgroup
  refine ⟨φ ^ d, ?_, ?_, hgroup, ?_, hdegree⟩
  · intro x
    rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, hk]
  · intro τ
    exact mem_powers_iff_mem_zpowers.symm.trans (Submonoid.mem_powers_iff _ _)
  · apply Nat.pow_left_injective (by omega : n ≠ 0)
    have h := Module.natCard_eq_pow_finrank
      (K := fixedField (Subgroup.zpowers (φ ^ d))) (V := E)
    rw [hdegree, Nat.card_eq_fintype_card (α := E), hc] at h
    exact h.symm


/-- Both rows. The permutation-fixed field is given here as the fixed field
of the range of the action, independently of its generators. -/
theorem table (n : ℕ) (hn : 1 ≤ n) :
    (∀ (p : ℕ) (E : Type*) [Field E] [Finite E], Nat.card E = p ^ n →
      ∃ σ : Gal(E/(⊥ : Subfield E)), (∀ x, σ x = x ^ p) ∧
        (∀ τ, τ ∈ Subgroup.zpowers σ ↔ ∃ k : ℕ, σ ^ k = τ) ∧
        Nat.card (Subgroup.zpowers σ) = n ∧
        Nat.card (fixedField (Subgroup.zpowers σ)) = p ∧
        finrank (fixedField (Subgroup.zpowers σ)) E = n) ∧
    (∀ σ i, act ℚ n σ (var ℚ n i) = var ℚ n (σ i)) ∧
    finrank (fixedField (act ℚ n).range) (L n) = n.factorial := by
  obtain ⟨hact, hfix, hdeg⟩ := symmetric n
  have he : fixedField (act ℚ n).range = adjoin ℚ (Set.range (symm ℚ n)) := by
    ext z
    rw [mem_fixedField_iff, ← hfix]
    exact ⟨fun h σ => h _ ⟨σ, rfl⟩, fun h => by rintro _ ⟨σ, rfl⟩; exact h σ⟩
  refine ⟨fun p E _ _ => finite_field p n hn E, hact, ?_⟩
  rw [he]
  exact hdeg

end Arche.Lessons.Astra.ClaimsFldGaloisArtin2.Variables


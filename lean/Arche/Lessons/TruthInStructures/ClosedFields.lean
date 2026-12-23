/-
Copyright (c) 2023 Chris Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Hughes
-/
import Mathlib
-- Model decoding and the finite characteristic exclusions adapted from
-- Mathlib.ModelTheory.Algebra.Field.IsAlgClosed (Apache 2.0).
namespace Arche.Lessons.TruthInStructures.ClosedFields
open FirstOrder FirstOrder.Language FirstOrder.Ring FirstOrder.Field Cardinal Polynomial
universe u

private theorem basisSize (P : Type) [Field P] [Countable P]
    {K : Type u} [Field K] [Algebra P K] [IsAlgClosed K] (h : ℵ₀ < #K)
    {s : Set K} (hs : IsTranscendenceBasis P (fun x : s => (x : K))) : #s = #K := by
  have alg := hs.isAlgebraic_field
  have bound : #K ≤ max (max (lift.{u} #P) #s) ℵ₀ := by
    apply (Algebra.IsAlgebraic.cardinalMk_le_max (IntermediateField.adjoin P (Set.range (fun x : s => (x : K)))) K).trans
    rw [← Cardinal.mk_congr hs.1.aevalEquivField.toEquiv]
    rw [FractionRing.cardinalMk]
    exact max_le (by simpa using (MvPolynomial.cardinalMk_le_max_lift (σ := s) (R := P))) (le_max_right _ _)
  have small : lift.{u} #P ≤ ℵ₀ := by simp
  apply le_antisymm (mk_le_of_injective Subtype.val_injective)
  exact (le_max_iff.mp ((le_max_iff.mp bound).resolve_right h.not_ge)).resolve_left
    (not_le.mpr (small.trans_lt h))

private theorem matchBases (P : Type) [Field P] [Countable P]
    {K L : Type u} [Field K] [Field L] [IsAlgClosed K] [IsAlgClosed L]
    [Algebra P K] [Algebra P L] (h : ℵ₀ < #K) (e : #K = #L) : Nonempty (K ≃+* L) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis P K
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis P L
  have sizes : #s = #t := (basisSize P h hs).trans (e.trans (basisSize P (e ▸ h) ht).symm)
  obtain ⟨b⟩ := Cardinal.eq.mp sizes
  have clK := (isAlgClosure_iff (IntermediateField.adjoin P (Set.range (fun x : s => (x : K)))) K).mpr
    ⟨inferInstance, hs.isAlgebraic_field⟩
  have clL := (isAlgClosure_iff (IntermediateField.adjoin P (Set.range (fun x : t => (x : L)))) L).mpr
    ⟨inferInstance, ht.isAlgebraic_field⟩
  let rename := AlgEquiv.ofAlgHom (MvPolynomial.rename (R := P) b)
    (MvPolynomial.rename b.symm) (by ext; simp) (by ext; simp)
  let rational : FractionRing (MvPolynomial s P) ≃+* FractionRing (MvPolynomial t P) :=
    IsFractionRing.ringEquivOfRingEquiv rename.toRingEquiv
  let iso := hs.1.aevalEquivField.symm.toRingEquiv.trans
    (rational.trans ht.1.aevalEquivField.toRingEquiv)
  exact ⟨IsAlgClosure.equivOfEquiv K L iso⟩

/-- logic.models.closed-fields.proof (a), by matching bases over the prime field. -/
theorem classify (p : ℕ) {K L : Type u} [Field K] [Field L] [IsAlgClosed K] [IsAlgClosed L]
    [CharP K p] [CharP L p] (h : ℵ₀ < #K) (e : #K = #L) : Nonempty (K ≃+* L) := by
  rcases CharP.char_is_prime_or_zero K p with hp | rfl
  · have : Fact p.Prime := ⟨hp⟩
    let : Algebra (ZMod p) K := ZMod.algebra _ _
    let : Algebra (ZMod p) L := ZMod.algebra _ _
    exact matchBases (ZMod p) h e
  · have : CharZero K := CharP.charP_to_charZero K
    have : CharZero L := CharP.charP_to_charZero L
    exact matchBases ℚ h e

private theorem fresh (K : Type*) [Field K] [IsAlgClosed K] : Infinite K := by
  classical
  apply Infinite.of_not_fintype
  intro h
  let f : K[X] := 1 + ∏ a : K, (X - C a)
  have pos : 0 < f.natDegree := by
    unfold f
    rw [natDegree_one_add, natDegree_prod_of_monic (h := fun a _ => monic_X_sub_C a)]
    simp [Fintype.card_pos]
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root f (ne_of_gt (natDegree_pos_iff_degree_pos.mp pos))
  change f.eval x = 0 at hx
  have zero : ∏ a : K, (x - a) = 0 := Finset.prod_eq_zero (Finset.mem_univ x) (sub_self x)
  simp [f, eval_prod, zero] at hx

private theorem categorical {p : ℕ} (κ : Cardinal) (hκ : ℵ₀ < κ) :
    Categorical κ (Theory.ACF p) := by
  rintro ⟨M⟩ ⟨N⟩ hM hN
  let _ := fieldOfModelACF p M
  have := modelField_of_modelACF p M
  let _ := compatibleRingOfModelField M
  have := isAlgClosed_of_model_ACF p M
  have := charP_of_model_fieldOfChar p M
  let _ := fieldOfModelACF p N
  have := modelField_of_modelACF p N
  let _ := compatibleRingOfModelField N
  have := isAlgClosed_of_model_ACF p N
  have := charP_of_model_fieldOfChar p N
  constructor
  refine languageEquivEquivRingEquiv.symm ?_
  apply Classical.choice
  exact classify p (by rw [hM]; exact hκ) (hM.trans hN.symm)

/-- logic.models.closed-fields.proof (b), Vaught at the successor of aleph zero. -/
theorem complete {p : ℕ} (hp : p.Prime ∨ p = 0) :
    (Theory.ACF p).IsComplete := by
  apply Categorical.isComplete.{0, 0, 0} (Order.succ ℵ₀) _
    (categorical _ (Order.lt_succ _))
    (Order.le_succ ℵ₀)
  · simp only [card_ring, lift_id']
    exact le_trans (le_of_lt (lt_aleph0_of_finite _)) (Order.le_succ _)
  · exact ACF_isSatisfiable hp
  · rintro ⟨M⟩
    let _ := fieldOfModelACF p M
    have := modelField_of_modelACF p M
    let _ := compatibleRingOfModelField M
    have := isAlgClosed_of_model_ACF p M
    exact fresh M

set_option backward.isDefEq.respectTransparency.types false in
private theorem exceptions
    (φ : Language.ring.Sentence) (h : Theory.ACF 0 ⊨ᵇ φ) :
    Set.Finite { p : Nat.Primes | ¬ Theory.ACF p ⊨ᵇ φ } := by
  rw [Theory.models_iff_finset_models] at h
  rcases h with ⟨T0, hT0, h⟩
  have f : ∀ ψ ∈ Theory.ACF 0,
      { s : Finset Nat.Primes // ∀ q : Nat.Primes, q ∉ s → Theory.ACF q ⊨ᵇ ψ } := by
    intro ψ hψ
    rw [Theory.ACF, Theory.fieldOfChar, Set.union_right_comm, Set.mem_union, ite_eq_left rfl,
      Set.mem_image] at hψ
    apply Classical.choice
    rcases hψ with h | ⟨p, hp, rfl⟩
    · refine ⟨⟨∅, ?_⟩⟩
      intro q _
      exact Theory.models_sentence_of_mem
        (by rw [Theory.ACF, Theory.fieldOfChar, Set.union_right_comm];
            exact Set.mem_union_left _ h)
    · refine ⟨⟨{⟨p, hp⟩}, ?_⟩⟩
      rintro ⟨q, _⟩ hq ⟨K⟩ _ _
      have hqp : q ≠ p := by simpa [← Nat.Primes.coe_nat_inj] using hq
      let _ := fieldOfModelACF q K
      have := modelField_of_modelACF q K
      let _ := compatibleRingOfModelField K
      have := charP_of_model_fieldOfChar q K
      simp only [eqZero, Term.equal, BoundedFormula.realize_not, BoundedFormula.realize_bdEqual,
        Term.realize_relabel, Sum.elim_comp_inl, realize_termOfFreeCommRing, map_natCast,
        realize_zero, ← CharP.charP_iff_prime_eq_zero hp]
      intro _
      exact hqp <| CharP.eq K this inferInstance
  let s : Finset Nat.Primes := T0.attach.biUnion (fun φ => f φ.val (hT0 φ.property))
  have hs : ∀ (p : Nat.Primes) ψ, ψ ∈ T0 → p ∉ s → Theory.ACF p ⊨ᵇ ψ := by
    intro p ψ hψ hpψ
    simp only [s, Finset.mem_biUnion, Finset.mem_attach, true_and,
      Subtype.exists, not_exists] at hpψ
    exact (f ψ (hT0 hψ)).property p (hpψ _ hψ)
  refine Set.Finite.subset (Finset.finite_toSet s)
    ((Set.compl_subset_comm (s := {p : Nat.Primes | Theory.ACF ↑p ⊨ᵇ φ})).2 ?_)
  intro p hp
  exact Theory.models_of_models_theory (fun ψ hψ => hs p ψ hψ hp) h

open scoped FirstOrder
/-- logic.models.closed-fields.proof (c), compactness for the sentence and its negation. -/
theorem transfer (φ : Language.ring.Sentence) :
    let _ := compatibleRingOfRing ℂ
    (ℂ ⊨ φ ↔ Set.Infinite {p : Nat.Primes | Theory.ACF p ⊨ᵇ φ}) ∧
    (ℂ ⊨ φ → Set.Finite {p : Nat.Primes | ¬ Theory.ACF p ⊨ᵇ φ}) := by
  let _ := compatibleRingOfRing ℂ
  have c := complete (p := 0) (Or.inr rfl)
  dsimp only
  rw [c.realize_sentence_iff φ ℂ]
  refine ⟨⟨fun h => Set.infinite_of_finite_compl (exceptions φ h), not_imp_not.mp ?_⟩,
    exceptions φ⟩
  simpa [c.models_not_iff, fun p : Nat.Primes => (complete (Or.inl p.property)).models_not_iff]
    using exceptions φ.not

/-- logic.models.closed-fields.proof, all three conclusions. -/
theorem certificate :
    (∀ (p : ℕ) (K L : Type u) [Field K] [Field L] [IsAlgClosed K] [IsAlgClosed L]
      [CharP K p] [CharP L p], ℵ₀ < #K → #K = #L → Nonempty (K ≃+* L)) ∧
    (∀ p : ℕ, p.Prime ∨ p = 0 → (Theory.ACF p).IsComplete) ∧
    (∀ φ : Language.ring.Sentence, let _ := compatibleRingOfRing ℂ
      (ℂ ⊨ φ ↔ Set.Infinite {p : Nat.Primes | Theory.ACF p ⊨ᵇ φ}) ∧
      (ℂ ⊨ φ → Set.Finite {p : Nat.Primes | ¬ Theory.ACF p ⊨ᵇ φ})) :=
  ⟨fun p _ _ _ _ _ _ _ _ => classify p, fun _ => complete, transfer⟩

end Arche.Lessons.TruthInStructures.ClosedFields

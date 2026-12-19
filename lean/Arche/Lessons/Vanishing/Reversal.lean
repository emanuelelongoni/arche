import Mathlib

set_option autoImplicit false

namespace Arche.Lessons.Vanishing.Reversal

open MvPolynomial

variable {K : Type*} [Field K] {n : ℕ}

/-- geo.vanish.galois.proof for geo.vanish.galois. Test each pair in either order. -/
theorem equivalence (S : Set (Fin n → K)) (J : Ideal (MvPolynomial (Fin n) K)) :
    S ⊆ zeroLocus K J ↔ J ≤ vanishingIdeal K S := by
  have points : S ⊆ zeroLocus K J → J ≤ vanishingIdeal K S := by
    intro h f hf
    apply mem_vanishingIdeal_iff.mpr
    intro a ha
    have common : a ∈ zeroLocus K J := h ha
    have value : MvPolynomial.aeval a f = 0 := mem_zeroLocus_iff.mp common f hf
    exact value
  have polynomials : J ≤ vanishingIdeal K S → S ⊆ zeroLocus K J := by
    intro h a ha
    apply mem_zeroLocus_iff.mpr
    intro f hf
    have vanishes : f ∈ vanishingIdeal K S := h hf
    have value : MvPolynomial.aeval a f = 0 := mem_vanishingIdeal_iff.mp vanishes a ha
    exact value
  exact ⟨points, polynomials⟩

/-- geo.vanish.galois.proof. Boundary cases for every dimension, including zero. -/
theorem extremes (S : Set (Fin n → K)) (J : Ideal (MvPolynomial (Fin n) K)) :
    (∅ ⊆ zeroLocus K J ∧ J ≤ vanishingIdeal K (∅ : Set (Fin n → K))) ∧
    (S ⊆ zeroLocus K (⊥ : Ideal (MvPolynomial (Fin n) K)) ∧ ⊥ ≤ vanishingIdeal K S) ∧
    (S ⊆ zeroLocus K (⊤ : Ideal (MvPolynomial (Fin n) K)) ↔ S = ∅) ∧
    (⊤ ≤ vanishingIdeal K S ↔ S = ∅) := by
  have noPoints (L : Ideal (MvPolynomial (Fin n) K)) : ∅ ⊆ zeroLocus K L :=
    Set.empty_subset _
  have zero : S ⊆ zeroLocus K (⊥ : Ideal (MvPolynomial (Fin n) K)) := by
    intro a _
    apply mem_zeroLocus_iff.mpr
    intro f hf
    rw [Ideal.mem_bot.mp hf]
    exact map_zero (MvPolynomial.aeval a)
  have whole : S ⊆ zeroLocus K (⊤ : Ideal (MvPolynomial (Fin n) K)) ↔ S = ∅ := by
    constructor
    · intro h
      apply Set.eq_empty_of_forall_notMem
      intro a ha
      have value : MvPolynomial.aeval a (1 : MvPolynomial (Fin n) K) = 0 :=
        mem_zeroLocus_iff.mp (h ha) 1 (by trivial)
      rw [map_one] at value
      exact one_ne_zero value
    · intro h
      subst S
      exact noPoints ⊤
  exact ⟨⟨noPoints J, (equivalence ∅ J).mp (noPoints J)⟩,
    ⟨zero, (equivalence S ⊥).mp zero⟩, whole, (equivalence S ⊤).symm.trans whole⟩

/-- geo.vanish.reversal.proof for geo.vanish.reversal. Derive both bounds, then reverse. -/
theorem reversal (S T : Set (Fin n → K)) (J L : Ideal (MvPolynomial (Fin n) K)) :
    S ⊆ zeroLocus K (vanishingIdeal K S) ∧
    J ≤ vanishingIdeal K (zeroLocus K J) ∧
    (S ⊆ T → vanishingIdeal K T ≤ vanishingIdeal K S) ∧
    (J ≤ L → zeroLocus K L ⊆ zeroLocus K J) := by
  have returnPoints (A : Set (Fin n → K)) : A ⊆ zeroLocus K (vanishingIdeal K A) :=
    (equivalence A (vanishingIdeal K A)).mpr le_rfl
  have returnIdeals (B : Ideal (MvPolynomial (Fin n) K)) :
      B ≤ vanishingIdeal K (zeroLocus K B) :=
    (equivalence (zeroLocus K B) B).mp (Set.Subset.refl _)
  have ideals : S ⊆ T → vanishingIdeal K T ≤ vanishingIdeal K S := by
    intro hST
    exact (equivalence S (vanishingIdeal K T)).mp (hST.trans (returnPoints T))
  have points : J ≤ L → zeroLocus K L ⊆ zeroLocus K J := by
    intro hJL
    exact (equivalence (zeroLocus K L) J).mpr (hJL.trans (returnIdeals L))
  exact ⟨returnPoints S, returnIdeals J, ideals, points⟩

end Arche.Lessons.Vanishing.Reversal

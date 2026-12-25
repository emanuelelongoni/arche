import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Polynomial.Basic

set_option autoImplicit false

namespace Arche.Developments.DeckOfCards.Claim4

open Polynomial Module

/-!
Certificate for the claim `m4` of `dev.lin.invariant.blocks.deck-of-cards`, the proof from memory
"Eigenvalues of the two parts". `T.restrict h` is the operator on `U`, and `U.mapQ U T h` is the
induced operator on `V ⧸ U`.
-/

/-- An operator has the eigenvalue `μ` exactly if some `v ≠ 0` has `T v = μ v`. -/
theorem hasEigenvalue_iff_exists {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (T : End K V) (μ : K) : T.HasEigenvalue μ ↔ ∃ v : V, v ≠ 0 ∧ T v = μ • v := by
  constructor
  · intro h
    obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    exact ⟨v, hv.2, hv.apply_eq_smul⟩
  · rintro ⟨v, h0, hv⟩
    exact End.hasEigenvalue_of_hasEigenvector ⟨End.mem_eigenspace_iff.2 hv, h0⟩

/-- In finite dimension `μ` is an eigenvalue exactly if `T - μ` is not surjective. -/
theorem hasEigenvalue_iff_not_surjective {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (T : End K V) (μ : K) :
    T.HasEigenvalue μ ↔ ¬ Function.Surjective (T - μ • (1 : End K V)) := by
  rw [← LinearMap.injective_iff_surjective, injective_iff_map_eq_zero, hasEigenvalue_iff_exists]
  push Not
  refine exists_congr fun v => ?_
  rw [and_comm]
  simp [sub_eq_zero]

/-- Multiplication by `t` on the polynomials. -/
noncomputable def mulT (K : Type*) [Field K] : End K K[X] := LinearMap.mulLeft K X

/-- The subspace of the multiples of `t`. -/
noncomputable def multiples (K : Type*) [Field K] : Submodule K K[X] := LinearMap.range (mulT K)

theorem mulT_mem {K : Type*} [Field K] : ∀ f ∈ multiples K, mulT K f ∈ multiples K :=
  fun f _ => ⟨f, rfl⟩

/-- The claim `m4`: each eigenvalue of `T` is one of `T` on `U` or of the operator on `V ⧸ U`;
the converse holds in finite dimension; and for `T(f) = t f` on the polynomials and `U` the
multiples of `t`, `0` is an eigenvalue on `V ⧸ U` and not of `T`. -/
theorem certificate (K : Type*) [Field K] :
    (∀ (V : Type*) [AddCommGroup V] [Module K V] (T : End K V) (U : Submodule K V)
      (h : ∀ u ∈ U, T u ∈ U) (μ : K),
      (T.HasEigenvalue μ →
        End.HasEigenvalue (T.restrict h) μ ∨ End.HasEigenvalue (U.mapQ U T h) μ) ∧
      (FiniteDimensional K V →
        End.HasEigenvalue (T.restrict h) μ ∨ End.HasEigenvalue (U.mapQ U T h) μ →
          T.HasEigenvalue μ)) ∧
    (∀ f : K[X], mulT K f = X * f) ∧
    (∀ f : K[X], f ∈ multiples K ↔ ∃ g, f = X * g) ∧
    End.HasEigenvalue ((multiples K).mapQ (multiples K) (mulT K) mulT_mem) 0 ∧
    ¬ (mulT K).HasEigenvalue 0 := by
  refine ⟨fun V _ _ T U h μ => ⟨fun hT => ?_, fun hfin hor => ?_⟩, fun _ => rfl, fun f => ?_,
    ?_, ?_⟩
  · obtain ⟨v, h0, hv⟩ := (hasEigenvalue_iff_exists T μ).1 hT
    by_cases hU : v ∈ U
    · left
      exact (hasEigenvalue_iff_exists _ μ).2
        ⟨⟨v, hU⟩, fun h' => h0 (congrArg Subtype.val h'), Subtype.ext hv⟩
    · right
      refine (hasEigenvalue_iff_exists _ μ).2 ⟨U.mkQ v, ?_, ?_⟩
      · simpa using hU
      · change U.mkQ (T v) = _
        rw [hv, map_smul]
  · rcases hor with hor | hor
    · obtain ⟨v, h0, hv⟩ := (hasEigenvalue_iff_exists _ μ).1 hor
      exact (hasEigenvalue_iff_exists T μ).2
        ⟨v, fun h' => h0 (Subtype.ext h'), congrArg Subtype.val hv⟩
    · rw [hasEigenvalue_iff_not_surjective] at hor ⊢
      refine fun hs => hor fun c => ?_
      obtain ⟨v, rfl⟩ := U.mkQ_surjective c
      obtain ⟨w, rfl⟩ := hs v
      exact ⟨U.mkQ w, rfl⟩
  · exact ⟨fun ⟨g, hg⟩ => ⟨g, hg.symm⟩, fun ⟨g, hg⟩ => ⟨g, hg.symm⟩⟩
  · refine (hasEigenvalue_iff_exists _ 0).2 ⟨(multiples K).mkQ 1, ?_, ?_⟩
    · rw [Submodule.mkQ_apply, Ne, Submodule.Quotient.mk_eq_zero]
      rintro ⟨g, hg⟩
      have := congrArg (fun f : K[X] => f.coeff 0) hg
      simp [mulT] at this
    · rw [zero_smul]
      change (multiples K).mkQ (mulT K 1) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨1, rfl⟩
  · rw [hasEigenvalue_iff_exists]
    rintro ⟨f, h0, hf⟩
    rw [zero_smul] at hf
    exact (mul_ne_zero X_ne_zero h0) hf

end Arche.Developments.DeckOfCards.Claim4

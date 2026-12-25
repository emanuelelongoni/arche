import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Logic.Equiv.Fintype

set_option autoImplicit false

namespace Arche.Developments.TwentySevenTerms.Claim6

open Equiv

/-!
Certificate for the claim `m6` of `dev.lin.det.unique.twenty-seven-terms`, stated in the problem
"People, tasks and zeros".

The entry in row `i` and column `j` is `A i j`. The set `I` holds the `r` rows and the set `J` holds
the `s` columns, so `r = I.card` and `s = J.card`.
-/

/-- If `r + s > n`, a permutation takes some column of `J` to a row of `I`. -/
theorem exists_meet {n : ℕ} (I J : Finset (Fin n)) (h : n < I.card + J.card)
    (p : Perm (Fin n)) : ∃ j ∈ J, p j ∈ I := by
  by_contra! none
  have := Finset.card_le_card_of_injOn (t := Iᶜ) p
    (fun j hj => Finset.mem_coe.2 (Finset.mem_compl.2 (none j hj))) p.injective.injOn
  rw [Finset.card_compl, Fintype.card_fin] at this
  have := I.card_le_univ
  rw [Fintype.card_fin] at this
  omega

/-- The rows outside `I` first and then those in `I`; the columns of `J` first and then the others.
However the rows and columns are numbered within the four sets, only a sign can change. -/
theorem blocks {R : Type*} [CommRing R] {n r s : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (I J : Finset (Fin n)) (zero : ∀ i ∈ I, ∀ j ∈ J, A i j = 0)
    (rowOut : Fin s ≃ {i // i ∉ I}) (colIn : Fin s ≃ {j // j ∈ J})
    (rowIn : Fin r ≃ {i // i ∈ I}) (colOut : Fin r ≃ {j // j ∉ J}) :
    ∃ ε : ℤˣ, A.det = ((ε : ℤ) : R) *
      ((Matrix.of fun a b => A (rowOut a) (colIn b)).det *
        (Matrix.of fun a b => A (rowIn a) (colOut b)).det) := by
  let ρ : Fin s ⊕ Fin r ≃ Fin n :=
    ((sumCongr rowOut rowIn).trans (sumComm _ _)).trans (sumCompl (· ∈ I))
  let κ : Fin s ⊕ Fin r ≃ Fin n := (sumCongr colIn colOut).trans (sumCompl (· ∈ J))
  have form : A.submatrix ρ κ = Matrix.fromBlocks
      (Matrix.of fun a b => A (rowOut a) (colIn b)) (Matrix.of fun a b => A (rowOut a) (colOut b))
      0 (Matrix.of fun a b => A (rowIn a) (colOut b)) := by
    ext (a | a) (b | b)
    · rfl
    · rfl
    · exact zero _ (rowIn a).2 _ (colIn b).2
    · rfl
  have turn : A.submatrix ρ κ = (A.submatrix κ κ).submatrix (ρ.trans κ.symm) id := by
    ext a b
    simp
  have value := congrArg Matrix.det form
  rw [turn, Matrix.det_permute, Matrix.det_submatrix_equiv_self,
    Matrix.det_fromBlocks_zero₂₁] at value
  refine ⟨Perm.sign (ρ.trans κ.symm), ?_⟩
  rw [← value, ← mul_assoc, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
  simp

/-- The claim `m6`. -/
theorem certificate {n : ℕ} :
    (∀ (R : Type*) [CommRing R] (A : Matrix (Fin n) (Fin n) R) (I J : Finset (Fin n)),
      (∀ i ∈ I, ∀ j ∈ J, A i j = 0) →
      -- `r + s > n`: every term is 0, and so is the determinant
      (n < I.card + J.card → (∀ p : Perm (Fin n), ∏ j, A (p j) j = 0) ∧ A.det = 0) ∧
      -- `r + s = n`: the four sets have the sizes of two square matrices ...
      (I.card + J.card = n →
        (Nonempty (Fin J.card ≃ {i // i ∉ I}) ∧ Nonempty (Fin J.card ≃ {j // j ∈ J}) ∧
          Nonempty (Fin I.card ≃ {i // i ∈ I}) ∧ Nonempty (Fin I.card ≃ {j // j ∉ J})) ∧
        -- ... and however one numbers them, the determinant is a product up to the sign
        ∀ (rowOut : Fin J.card ≃ {i // i ∉ I}) (colIn : Fin J.card ≃ {j // j ∈ J})
          (rowIn : Fin I.card ≃ {i // i ∈ I}) (colOut : Fin I.card ≃ {j // j ∉ J}),
          ∃ ε : ℤˣ, A.det = ((ε : ℤ) : R) *
            ((Matrix.of fun a b => A (rowOut a) (colIn b)).det *
              (Matrix.of fun a b => A (rowIn a) (colOut b)).det))) ∧
    -- people and tasks: `can i j` says that person `i` can do task `j`
    (∀ can : Fin n → Fin n → Prop,
      (∃ I : Finset (Fin n), {j | ∃ i ∈ I, can i j}.ncard < I.card) →
      ¬ ∃ p : Fin n → Fin n, Function.Bijective p ∧ ∀ i, can i (p i)) := by
  refine ⟨fun R _ A I J zero => ⟨fun h => ?_, fun h => ⟨?_, fun e₁ e₂ e₃ e₄ =>
    blocks A I J zero e₁ e₂ e₃ e₄⟩⟩, ?_⟩
  · have terms (p : Perm (Fin n)) : ∏ j, A (p j) j = 0 := by
      obtain ⟨j, hj, hp⟩ := exists_meet I J h p
      exact Finset.prod_eq_zero (Finset.mem_univ j) (zero _ hp _ hj)
    refine ⟨terms, ?_⟩
    rw [Matrix.det_apply']
    exact Finset.sum_eq_zero fun p _ => by rw [terms, mul_zero]
  · refine ⟨⟨(Fintype.equivFinOfCardEq ?_).symm⟩, ⟨(Fintype.equivFinOfCardEq ?_).symm⟩,
      ⟨(Fintype.equivFinOfCardEq ?_).symm⟩, ⟨(Fintype.equivFinOfCardEq ?_).symm⟩⟩
    · rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]; omega
    · exact Fintype.card_coe J
    · exact Fintype.card_coe I
    · rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]; omega
  · rintro can ⟨I, few⟩ ⟨p, hp, hcan⟩
    have := Set.ncard_le_ncard_of_injOn (s := (I : Set (Fin n))) (t := {j | ∃ i ∈ I, can i j}) p
      (fun i hi => ⟨i, hi, hcan i⟩) hp.1.injOn (Set.toFinite _)
    rw [Set.ncard_coe_finset] at this
    omega

end Arche.Developments.TwentySevenTerms.Claim6

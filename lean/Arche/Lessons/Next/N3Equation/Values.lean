import Arche.Lessons.Next.N3Equation.Symmetric
import Mathlib.RingTheory.Polynomial.Vieta

/-! Values of symmetric polynomials at the roots of a polynomial lie in the ring of its
coefficients. -/

namespace Arche.Lessons.Next.N3Equation.Values

open Polynomial hiding aeval
open MvPolynomial (esymm rename aeval IsSymmetric)

variable {A : Type*} [CommRing A] {n : ℕ}

/-- Multiply out: the coefficient of `∏ (X - αᵢ)` at `X^(n-k)` is `(-1)^k s_k(α)`. -/
lemma coeff_prod {B : Type*} [CommRing B] [Algebra B A] (α : Fin n → A) {k : ℕ} (hk : k ≤ n) :
    (∏ i, (X - C (α i))).coeff (n - k) = (-1) ^ k * aeval α (esymm (Fin n) B k) := by
  have h := Multiset.prod_X_sub_C_coeff (Finset.univ.val.map α) (k := n - k) (by simp)
  rw [Multiset.map_map] at h
  simp only [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin,
    Nat.sub_sub_self hk] at h
  rw [MvPolynomial.aeval_esymm_eq_multiset_esymm]
  exact h

variable {S : Type*} [CommRing S] (R : Subring S)

/-- Step 1. Part (a). -/
lemma partA (f : R[X]) (α : Fin n → S) (hα : f.map R.subtype = ∏ i, (X - C (α i)))
    (P : MvPolynomial (Fin n) R) (hP : P.IsSymmetric) : aeval α P ∈ R := by
  -- the elementary symmetric values lie in `R`
  have elem (k : Fin n) : aeval α (esymm (Fin n) R (k + 1)) ∈ R := by
    have h := coeff_prod (B := R) α (k := k + 1) k.2
    rw [← hα, coeff_map] at h
    have e : aeval α (esymm (Fin n) R (k + 1)) =
        (-1) ^ (k.val + 1) * R.subtype (f.coeff (n - (k + 1))) := by
      rw [h, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    rw [e]
    exact R.mul_mem (R.pow_mem (R.neg_mem R.one_mem) _) (f.coeff _).2
  -- `P` is a polynomial `Q` in them
  obtain ⟨Q, hQ, -⟩ := (Symmetric.main R n).1 P hP
  let v : Fin n → R := fun k => ⟨_, elem k⟩
  have : aeval α P = algebraMap R S (aeval v Q) := by
    rw [hQ, ← AlgHom.comp_apply, MvPolynomial.comp_aeval, ← MvPolynomial.aeval_algebraMap_apply]
    rfl
  rw [this]
  exact (aeval v Q).2

/-- Step 2. A coefficient of `∏ (y - Pⱼ)` is symmetric: up to sign it is an elementary symmetric
polynomial of the `Pⱼ`, and a permutation of the variables only changes their order. -/
lemma coeff_symmetric {B : Type*} [CommRing B] {k : ℕ} (P : Fin k → MvPolynomial (Fin n) B)
    (hP : ∀ σ : Equiv.Perm (Fin n), ∃ τ : Equiv.Perm (Fin k), ∀ j, rename σ (P j) = P (τ j))
    (m : ℕ) : ((∏ j, (X - C (P j))).coeff m).IsSymmetric := by
  by_cases hm : m ≤ k
  · have h := coeff_prod (B := B) P (k := k - m) (Nat.sub_le _ _)
    rw [Nat.sub_sub_self hm] at h
    rw [h]
    intro σ
    obtain ⟨τ, hτ⟩ := hP σ
    rw [map_mul, map_pow, map_neg, map_one]
    congr 1
    calc rename σ (aeval P (esymm (Fin k) B (k - m)))
        = aeval (P ∘ τ) (esymm (Fin k) B (k - m)) := by
          rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
          exact congrArg (fun g => aeval g (esymm (Fin k) B (k - m))) (funext hτ)
      _ = aeval P (rename τ (esymm (Fin k) B (k - m))) := (MvPolynomial.aeval_rename _ _ _).symm
      _ = _ := by rw [MvPolynomial.esymm_isSymmetric (Fin k) B (k - m) τ]
  · rw [coeff_eq_zero_of_natDegree_lt]
    · exact MvPolynomial.IsSymmetric.zero
    · refine (natDegree_prod_le _ _).trans_lt (lt_of_le_of_lt
        (Finset.sum_le_card_nsmul _ _ 1 fun j _ => natDegree_X_sub_C_le _) ?_)
      simpa using hm

/-- Certifies `fld.equation.values.proof`. `R` is a subring of the commutative ring `S`, and the
polynomial `f` over `R` with the leading coefficient `1` is `(X - α₁) ⋯ (X - αₙ)` over `S`. -/
theorem main {S : Type*} [CommRing S] (R : Subring S) {n : ℕ} (f : R[X]) (_hf : f.Monic)
    (α : Fin n → S) (hα : f.map R.subtype = ∏ i, (X - C (α i))) :
    -- (a)
    (∀ P : MvPolynomial (Fin n) R, P.IsSymmetric → aeval α P ∈ R) ∧
    -- (b)
    ∀ (k : ℕ) (P : Fin k → MvPolynomial (Fin n) R),
      (∀ σ : Equiv.Perm (Fin n), ∃ τ : Equiv.Perm (Fin k), ∀ j, rename σ (P j) = P (τ j)) →
      ∀ m, (∏ j, (X - C (aeval α (P j)))).coeff m ∈ R := by
  refine ⟨partA R f α hα, fun k P hP m => ?_⟩
  have h : (∏ j, (X - C (aeval α (P j)))) =
      (∏ j, (X - C (P j))).map (aeval α : MvPolynomial (Fin n) R →ₐ[R] S).toRingHom := by
    rw [Polynomial.map_prod]
    simp
  rw [h, coeff_map]
  exact partA R f α hα _ (coeff_symmetric P hP m)

end Arche.Lessons.Next.N3Equation.Values

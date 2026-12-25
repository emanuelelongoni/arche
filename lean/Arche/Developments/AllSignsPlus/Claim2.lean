import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace Arche.Developments.AllSignsPlus.Claim2

open Matrix

/-!
Certificate for the claim `m2` of `dev.lin.det.permanent.all-signs-plus`, stated in the section
"What the signs were good for".
-/

/-- The permanent is additive in each column. -/
theorem permanent_updateCol_add {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (M : Matrix ι ι R) (j : ι) (u v : ι → R) :
    (M.updateCol j (u + v)).permanent =
      (M.updateCol j u).permanent + (M.updateCol j v).permanent := by
  have key : ∀ (w : ι → R) (σ : Equiv.Perm ι), ∏ i, M.updateCol j w (σ i) i =
      w (σ j) * ∏ i ∈ Finset.univ.erase j, M (σ i) i := by
    intro w σ
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), updateCol_self]
    congr 1
    exact Finset.prod_congr rfl fun i hi => updateCol_ne (Finset.ne_of_mem_erase hi)
  simp only [permanent, key, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- The permanent of a matrix of size 2. -/
theorem permanent_two (a b c d : ℤ) : (!![a, b; c, d]).permanent = a * d + b * c := by
  have h : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  rw [permanent, h, Finset.sum_pair (by decide)]
  simp [Fin.prod_univ_two]
  ring

/-- The permanent and the determinant of a matrix of integers have an even difference. -/
theorem even_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℤ) :
    Even M.permanent ↔ Even M.det := by
  rw [← Int.even_sub, permanent, det_apply', ← Finset.sum_sub_distrib]
  refine Finset.even_sum _ fun σ _ => ?_
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · simp [h]
  · simp [h]

/-- The claim `m2`. -/
theorem certificate :
    -- over every commutative ring: linear in each column, unchanged when two columns are exchanged
    (∀ (R : Type*) [CommRing R] (n : ℕ) (M : Matrix (Fin n) (Fin n) R),
      (∀ (j : Fin n) (c d : R) (u v : Fin n → R),
        (M.updateCol j (c • u + d • v)).permanent =
          c * (M.updateCol j u).permanent + d * (M.updateCol j v).permanent) ∧
      (∀ j k : Fin n, (M.submatrix id (Equiv.swap j k)).permanent = M.permanent)) ∧
    -- two equal columns, and the permanent is not 0
    (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℤ).permanent = 2 ∧
    -- add the first column to the second: once the permanent stays 1
    ((!![1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ).permanent = 1 ∧
      ((!![1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ).updateCol 1 fun i =>
        (!![1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) i 1 +
          (!![1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) i 0).permanent = 1) ∧
    -- and once it changes from 1 to 3
    ((!![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) ℤ).permanent = 1 ∧
      ((!![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) ℤ).updateCol 1 fun i =>
        (!![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) ℤ) i 1 +
          (!![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) ℤ) i 0).permanent = 3) ∧
    -- for integers: both even or both odd
    (∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℤ),
      (Even M.permanent ∧ Even M.det) ∨ (Odd M.permanent ∧ Odd M.det)) := by
  refine ⟨fun R _ n M => ⟨fun j c d u v => ?_, fun j k => permanent_permute_rows _ M⟩, ?_,
    ⟨?_, ?_⟩, ⟨?_, ?_⟩, fun n M => ?_⟩
  · rw [permanent_updateCol_add, permanent_updateCol_smul, permanent_updateCol_smul]
  · rw [permanent_two]; norm_num
  · rw [permanent_two]; norm_num
  · unfold permanent; decide
  · rw [permanent_two]; norm_num
  · unfold permanent; decide
  · have h := even_iff M
    rcases Int.even_or_odd M.permanent with h1 | h1
    · exact Or.inl ⟨h1, h.1 h1⟩
    · refine Or.inr ⟨h1, ?_⟩
      rw [← Int.not_even_iff_odd] at h1 ⊢
      exact fun h2 => h1 (h.2 h2)

end Arche.Developments.AllSignsPlus.Claim2

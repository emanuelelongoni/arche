import Arche.Lessons.Mechanics.Eigenvalues
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Tactic

/-!
A second proof that symplectic matrices have determinant one: in the product of all complex
eigenvalues the pairs `λ`, `1/λ` cancel, and `-1` occurs an even number of times.
-/

open Matrix hiding J J_transpose
open Polynomial

namespace Arche.Lessons.Mechanics.DeterminantEigenvalues

open Shared Eigenvalues

variable {n : ℕ}

/-- geo.mechanics.symplectic-determinant.proof-by-eigenvalues. -/
theorem symplecticDeterminant {A : Matrix (Ix n) (Ix n) ℝ} (h : Symplectic A) : A.det = 1 := by
  classical
  obtain ⟨pairs, -, even, -⟩ := eigenvalues h
  let p := A.charpoly.map (algebraMap ℝ ℂ)
  have ne : p ≠ 0 := (A.charpoly_monic.map _).ne_zero
  -- the determinant is the product of the eigenvalues with their multiplicities
  have product : (A.det : ℂ) = ∏ l ∈ p.roots.toFinset, l ^ mult A l := by
    have e : (A.det : ℂ) = (A.map (algebraMap ℝ ℂ)).det := (RingHom.map_det (algebraMap ℝ ℂ) A)
    rw [e, det_eq_prod_roots_charpoly, charpoly_map, Finset.prod_multiset_count]
    exact Finset.prod_congr rfl fun l _ => by rw [count_roots, mult]
  -- no eigenvalue is zero
  have nonzero : ∀ l ∈ p.roots.toFinset, l ≠ 0 := by
    rintro l hl rfl
    have z : (A.det : ℂ) = 0 := by
      rw [product]
      refine Finset.prod_eq_zero hl (zero_pow ?_)
      have := (mem_roots ne).mp (Multiset.mem_toFinset.mp hl)
      exact ((rootMultiplicity_pos ne).mpr this).ne'
    have s := h.det_mul_det
    rw [Complex.ofReal_eq_zero.mp z] at s
    norm_num at s
  have mem : ∀ l, l ∈ p.roots.toFinset ↔ 0 < mult A l := by
    intro l
    rw [Multiset.mem_toFinset, mem_roots ne, mult, rootMultiplicity_pos ne]
  have one : ∏ l ∈ p.roots.toFinset, l ^ mult A l = 1 := by
    refine Finset.prod_involution (fun l _ => l⁻¹) ?_ ?_ ?_ ?_
    · -- together `λ` and `1/λ` contribute one
      intro l hl
      have hl0 := nonzero l hl
      have e := (pairs l hl0).1
      rw [one_div] at e
      rw [← e, ← mul_pow, mul_inv_cancel₀ hl0, one_pow]
    · -- only `1` and `-1` are their own inverses, and they contribute one
      intro l hl hne e
      apply hne
      have sq : l * l = 1 := by
        nth_rw 1 [← e]
        exact inv_mul_cancel₀ (nonzero l hl)
      rcases mul_self_eq_one_iff.mp sq with rfl | rfl
      · exact one_pow _
      · exact even.neg_one_pow
    · intro l hl
      have e := (pairs l (nonzero l hl)).1
      rw [one_div] at e
      rw [mem, ← e]
      exact (mem l).mp hl
    · exact fun l _ => inv_inv l
  exact_mod_cast product.trans one

end Arche.Lessons.Mechanics.DeterminantEigenvalues

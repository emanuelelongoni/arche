import Arche.Lessons.First.W7Symmetry.BaseChange

set_option autoImplicit false

namespace Arche.Developments.OneCoordinateEach.Claim4

/-!
Certificate for the claim `m4` of `dev.fld.symmetry.tensor.one-coordinate-each`, stated in the
section "The same equation, with more coefficients".

`b²` is the element `c` of `K`, and `gen K b` is `b` as an element of the field `K(b)`.
-/

open Polynomial IntermediateField TensorProduct
open IntermediateField.AdjoinSimple (gen)
open Arche.Lessons.First.W7Symmetry

/-- In characteristic 2 the square of a difference is the difference of the squares. -/
theorem sq_sub {R : Type*} [CommRing R] [CharP R 2] (x y : R) : (x - y) ^ 2 = x ^ 2 - y ^ 2 :=
  sub_pow_char x y

/-- The claim `m4`. -/
theorem certificate (K L : Type*) [Field K] [CharP K 2] [Field L] [Algebra K L] (b : L) (c : K)
    (hb : b ^ 2 = algebraMap K L c) (hc : ¬ ∃ k : K, k ^ 2 = c) :
    -- `X² - b² = (X - b)²`
    (X ^ 2 - C (b ^ 2) : L[X]) = (X - C b) ^ 2 ∧
    ∀ z : K⟮b⟯ ⊗[K] K⟮b⟯, z = gen K b ⊗ₜ 1 - 1 ⊗ₜ gen K b →
      z ≠ 0 ∧ z ^ 2 = (gen K b ^ 2) ⊗ₜ 1 - 1 ⊗ₜ (gen K b ^ 2) ∧ z ^ 2 = 0 := by
  have hg : gen K b ^ 2 = algebraMap K K⟮b⟯ c := Subtype.ext hb
  constructor
  · have : CharP L 2 := charP_of_injective_algebraMap (algebraMap K L).injective 2
    have : CharP L[X] 2 := inferInstance
    rw [sub_pow_char, C_pow]
  rintro z rfl
  have : CharP (K⟮b⟯ ⊗[K] K⟮b⟯) 2 :=
    charP_of_injective_algebraMap (algebraMap K (K⟮b⟯ ⊗[K] K⟮b⟯)).injective 2
  have sq : (gen K b ⊗ₜ 1 - 1 ⊗ₜ gen K b : K⟮b⟯ ⊗[K] K⟮b⟯) ^ 2 =
      (gen K b ^ 2) ⊗ₜ 1 - 1 ⊗ₜ (gen K b ^ 2) := by
    refine (sq_sub (R := K⟮b⟯ ⊗[K] K⟮b⟯) _ _).trans ?_
    rw [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, one_pow]
  refine ⟨fun h => ?_, sq, ?_⟩
  · have halg : IsAlgebraic K (gen K b) :=
      ⟨X ^ 2 - C c, (monic_X_pow_sub_C c two_ne_zero).ne_zero, by simp [hg]⟩
    -- `X - b` would be a multiple of the minimal polynomial, so `b` would lie in `K`
    have h0 : BaseChange.value K K⟮b⟯ (gen K b) (X - C (gen K b)) = 0 := by
      rw [BaseChange.value, map_sub, aeval_X, aeval_C]
      exact (neg_sub _ _).symm.trans (neg_eq_zero.mpr h)
    have h1 := natDegree_le_of_dvd
      ((BaseChange.value_eq_zero halg (BaseChange.gen_top K b) _).1 h0) (X_sub_C_ne_zero _)
    rw [natDegree_X_sub_C, natDegree_map] at h1
    have h2 := minpoly.natDegree_pos halg.isIntegral
    obtain ⟨k, hk⟩ := minpoly.natDegree_eq_one_iff.1 (le_antisymm h1 h2)
    exact hc ⟨k, (algebraMap K K⟮b⟯).injective (by rw [map_pow, hk, hg])⟩
  · rw [sq, hg, Algebra.algebraMap_eq_smul_one, smul_tmul, sub_self]

end Arche.Developments.OneCoordinateEach.Claim4

import Mathlib

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevFldSymmetryTensorOneCoordinateEach1.Cyclic

open Polynomial IntermediateField
open IntermediateField.AdjoinSimple (gen)

variable {F : Type*} [Field F] {a : F}

/-- A monic polynomial vanishing at the generator and splitting over the simple
extension exhibits it as a splitting field. -/
theorem of_splits {K : Type*} [Field K] [CharZero K] [Algebra K F]
    {f : K[X]} (hm : f.Monic) (ha : aeval a f = 0)
    (hs : (f.map (algebraMap K K⟮a⟯)).Splits) : IsGalois K K⟮a⟯ := by
  have hi : IsIntegral K a := ⟨f, hm, ha⟩
  have : IsSplittingField K K⟮a⟯ f := by
    refine ⟨hs, ?_⟩
    rw [eq_top_iff, ← (adjoin.powerBasis hi).adjoin_gen_eq_top, adjoin.powerBasis_gen]
    apply Algebra.adjoin_mono
    rw [Set.singleton_subset_iff, mem_rootSet]
    refine ⟨hm.ne_zero, ?_⟩
    exact K⟮a⟯.val.injective (by
      change K⟮a⟯.val (aeval (gen K a) f) = K⟮a⟯.val 0
      rw [← aeval_algHom_apply K⟮a⟯.val, map_zero]
      exact ha)
  have := Normal.of_isSplittingField (F := K) (E := K⟮a⟯) f
  exact ⟨⟩

variable [Algebra ℚ F]

theorem quadratic (ha : a ^ 2 = 2) : IsGalois ℚ ℚ⟮a⟯ := by
  convert of_splits (a := a) (K := ℚ) (f := X ^ 2 - 2) (by monicity!) (by simp [ha, map_ofNat]) ?_ using 1
  · exact Subsingleton.elim _ _
  let s := gen ℚ a
  have h : s ^ 2 = 2 := Subtype.ext ha
  have hC : (C s : ℚ⟮a⟯[X]) ^ 2 = 2 := by rw [← map_pow, h, map_ofNat]
  have e : (X ^ 2 - 2 : ℚ⟮a⟯[X]) = (X - C s) * (X - C (-s)) := by
    rw [map_neg]
    linear_combination hC
  rw [Polynomial.map_sub, Polynomial.map_pow, map_X, Polynomial.map_ofNat, e]
  exact (Splits.X_sub_C _).mul (Splits.X_sub_C _)

theorem cubic (ha : a ^ 3 - 3 * a + 1 = 0) : IsGalois ℚ ℚ⟮a⟯ := by
  convert of_splits (a := a) (K := ℚ) (f := X ^ 3 - 3 * X + 1) (by monicity!) (by simpa [map_ofNat] using ha) ?_ using 1
  · exact Subsingleton.elim _ _
  let s := gen ℚ a
  have h : s ^ 3 - 3 * s + 1 = 0 := Subtype.ext ha
  have hC : (C s : ℚ⟮a⟯[X]) ^ 3 - 3 * C s + 1 = 0 := by
    simpa [map_ofNat] using congrArg (C : ℚ⟮a⟯ →+* ℚ⟮a⟯[X]) h
  have e : (X ^ 3 - 3 * X + 1 : ℚ⟮a⟯[X]) =
      (X - C s) * (X - C (s ^ 2 - 2)) * (X - C (-s - (s ^ 2 - 2))) := by
    simp only [map_sub, map_pow, map_ofNat, map_neg]
    linear_combination (1 + (X - C s) * (C s + 1)) * hC
  rw [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    map_X, Polynomial.map_ofNat, Polynomial.map_one, e]
  exact ((Splits.X_sub_C _).mul (Splits.X_sub_C _)).mul (Splits.X_sub_C _)

end Arche.Lessons.Astra.ClaimsDevFldSymmetryTensorOneCoordinateEach1.Cyclic

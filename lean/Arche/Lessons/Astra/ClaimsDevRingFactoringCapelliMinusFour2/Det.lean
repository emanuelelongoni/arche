import Arche.Lessons.Next.N1Factoring.Capelli
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Basic.Real.Basic

namespace Arche.Lessons.Astra.ClaimsDevRingFactoringCapelliMinusFour2.Det

open Polynomial IntermediateField
open Arche.Lessons.Next.N1Factoring.Capelli (prime_exponent det_root)

private theorem minpoly_cube (β : ℝ) (hβ : β ^ 3 = 5) :
    IsIntegral ℚ β ∧ minpoly ℚ β = X ^ 3 - C 5 := by
  have hi : Irreducible (X ^ 3 - C 5 : ℚ[X]) := by
    apply prime_exponent Nat.prime_three
    rintro ⟨x, hx⟩
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    have h5 : padicValRat 5 (5 : ℚ) = 1 := by
      simpa using padicValRat.self (p := 5) (by norm_num)
    have h := congrArg (padicValRat 5) hx
    rw [h5, padicValRat.pow] at h
    omega
  have hm : (X ^ 3 - C 5 : ℚ[X]).Monic := monic_X_pow_sub_C _ (by decide)
  have he : aeval β (X ^ 3 - C 5 : ℚ[X]) = 0 := by simp [hβ]
  exact ⟨⟨_, hm, he⟩, (minpoly.eq_of_irreducible_of_monic hi he hm).symm⟩

theorem determinant (β : ℝ) (hβ : β ^ 3 = 5) :
    let x := AdjoinSimple.gen ℚ β
    (∃ b : Module.Basis (Fin 3) ℚ ℚ⟮β⟯, ∀ i, b i = x ^ (i : ℕ)) ∧
    LinearMap.det (LinearMap.mulLeft ℚ x) = 5 ∧
    LinearMap.det (LinearMap.mulLeft ℚ (x ^ 2)) = 25 ∧
    LinearMap.det (LinearMap.mulLeft ℚ (2 : ℚ⟮β⟯)) = 8 := by
  intro x
  obtain ⟨hi, hm⟩ := minpoly_cube β hβ
  let pb := adjoin.powerBasis hi
  have hd : pb.dim = 3 := by
    change (minpoly ℚ β).natDegree = 3
    rw [hm, natDegree_X_pow_sub_C]
  let b := pb.basis.reindex (finCongr hd)
  have hb (i : Fin 3) : b i = x ^ (i : ℕ) := by
    unfold b
    rw [Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
    rfl
  have hx : x ^ 3 = algebraMap ℚ ℚ⟮β⟯ 5 := by
    rw [map_ofNat]
    exact Subtype.ext (by change β ^ 3 = (5 : ℝ); exact hβ)
  have h : LinearMap.det (LinearMap.mulLeft ℚ x) = 5 := by
    rw [det_root (m := 2) b hb hx]
    norm_num
  refine ⟨⟨b, hb⟩, h, ?_, ?_⟩
  · rw [← LinearMap.pow_mulLeft, map_pow, h]
    norm_num
  · have e : LinearMap.mulLeft ℚ (2 : ℚ⟮β⟯) = (2 : ℚ) • LinearMap.id := by
      ext z
      simp [Algebra.smul_def]
    rw [e, LinearMap.det_smul, LinearMap.det_id, Module.finrank_eq_card_basis b, Fintype.card_fin]
    norm_num

end Arche.Lessons.Astra.ClaimsDevRingFactoringCapelliMinusFour2.Det

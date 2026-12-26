import Mathlib
import TauCeti.LinearAlgebra.Charpoly.Permutation

namespace Arche.Lessons.Astra.ClaimsDevLinCanonicalJordanOneTinyEntry1.Shuffle

open Polynomial Matrix Equiv

lemma multiplicities {d : ℕ} {z : ℂ} (hz : IsPrimitiveRoot z d)
    (s : Multiset ℕ) (hs : ∀ m ∈ s, 0 < m) :
    (s.map fun m => (X ^ m - 1 : ℂ[X])).prod ≠ 0 ∧
    rootMultiplicity z (s.map fun m => (X ^ m - 1 : ℂ[X])).prod =
      (s.filter fun m => d ∣ m).card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons m s ih =>
    have hm := hs m (by simp)
    have hp : (X ^ m - 1 : ℂ[X]) ≠ 0 := by simpa using X_pow_sub_C_ne_zero hm (1 : ℂ)
    have root : IsRoot (X ^ m - 1 : ℂ[X]) z ↔ d ∣ m := by
      simp [IsRoot, sub_eq_zero, hz.pow_eq_one_iff_dvd]
    obtain ⟨ne, eq⟩ := ih (fun i hi => hs i (by simp [hi]))
    rw [Multiset.map_cons, Multiset.prod_cons]
    refine ⟨mul_ne_zero hp ne, ?_⟩
    rw [rootMultiplicity_mul (mul_ne_zero hp ne), eq]
    by_cases hd : d ∣ m
    · have pos := (rootMultiplicity_pos hp).mpr (root.mpr hd)
      have bound := rootMultiplicity_le_one_of_separable
        (X_pow_sub_one_separable_iff.mpr (show (m : ℂ) ≠ 0 by exact_mod_cast hm.ne')) z
      rw [le_antisymm bound pos]
      simp [hd, add_comm]
    · rw [rootMultiplicity_eq_zero (mt root.mp hd)]
      simp [hd]

variable {α : Type*} [Fintype α] [DecidableEq α]

noncomputable abbrev P (σ : Perm α) := permMatrixHom (R := ℂ) σ

lemma similar (σ τ : Perm α) (h : IsConj (P σ) (P τ)) :
    σ.fullCycleType = τ.fullCycleType := by
  obtain ⟨u, hu⟩ := h
  have eq : (P σ).charpoly = (P τ).charpoly := by
    calc
      _ = (u.val * P σ * (u⁻¹).val).charpoly := by
        rw [charpoly_mul_comm, ← mul_assoc, u.inv_mul, one_mul]
      _ = _ := by rw [hu.eq, mul_assoc, u.mul_inv, mul_one]
  apply (Perm.charpoly_lmapDomain_eq_iff (R := ℂ) σ τ).mp
  simpa only [P, Perm.charpoly_lmapDomain, charpoly_permMatrixHom] using eq

set_option maxHeartbeats 600000 in
theorem m5 (σ : Perm α) :
    (P σ).charpoly = (σ.fullCycleType.map fun m => X ^ m - 1).prod ∧
    (∀ d : ℕ, 0 < d →
      rootMultiplicity (Complex.exp (2 * Real.pi * Complex.I / d)) (P σ).charpoly =
        (σ.fullCycleType.filter fun m => d ∣ m).card) ∧
    (∀ τ : Perm α, IsConj (P σ) (P τ) → σ.fullCycleType = τ.fullCycleType) ∧
    (∀ τ : Perm α, IsConj (P σ) (P τ) ↔ IsConj σ τ) := by
  refine ⟨charpoly_permMatrixHom σ, ?_, similar σ, ?_⟩
  · intro d hd
    rw [P, charpoly_permMatrixHom]
    exact (multiplicities (Complex.isPrimitiveRoot_exp d hd.ne') _
      (fun _ h => Perm.pos_of_mem_fullCycleType h)).2
  · intro τ
    refine ⟨fun h => Perm.isConj_of_cycleType_eq ?_, fun h =>
      (permMatrixHom (n := α) (R := ℂ)).map_isConj h⟩
    rw [← Perm.filter_fullCycleType_eq_cycleType, ← Perm.filter_fullCycleType_eq_cycleType,
      similar σ τ h]

end Arche.Lessons.Astra.ClaimsDevLinCanonicalJordanOneTinyEntry1.Shuffle

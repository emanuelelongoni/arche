import Mathlib
import Arche.Lessons.Characters.CentralCharacter
import Arche.Lessons.Characters.Shared

noncomputable section
namespace Arche.Lessons.Characters.DegreeDivides
open Representation Finset Module
open scoped Classical
open Shared (cl rep rep_eq deg_ne)
open CentralCharacter (integralω)

variable {G V : Type*} [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) [IsIrreducible ρ]

include ρ in
/-- grp.chars.degree-divides.proof. Group the orthogonality sum by classes. -/
theorem degreeDivides : finrank ℂ V ∣ Nat.card G := by
  have hcard : (Nat.card G : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  let : Invertible (Nat.card G : ℂ) := invertibleOfNonzero hcard
  have ho := char_orthonormal ρ ρ
  rw [ite_eq_left ⟨Representation.Equiv.refl ρ⟩, inv_mul_eq_one₀ hcard] at ho
  have hi : IsIntegral ℤ ((Nat.card G : ℂ) / ρ.character 1) := by
    rw [ho, ← sum_fiberwise univ ConjClasses.mk, sum_div]
    refine IsIntegral.sum _ fun C _ => ?_
    have e (x : G) (hx : x ∈ cl C) :
        ρ.character x * ρ.character x⁻¹ = ρ.character (rep C) * ρ.character (rep C)⁻¹ := by
      obtain ⟨g,hg⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp
        ((mem_filter.mp hx).2.trans (rep_eq C).symm))
      rw [← hg, mul_inv_rev, mul_inv_rev, inv_inv, ← mul_assoc, char_conj, char_conj]
    unfold cl at e
    rw [sum_congr rfl e, sum_const, nsmul_eq_mul, ← mul_assoc, mul_div_right_comm]
    exact (integralω ρ C).mul (ρ.isIntegral_character _)
  have hn := deg_ne ρ
  rw [char_one] at hn hi
  have hq : IsIntegral ℤ ((Nat.card G : ℚ) / finrank ℂ V) :=
    (isIntegral_algebraMap_iff (B := ℂ)).mp (by simpa using hi)
  obtain ⟨m,hm⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hq
  rw [eq_div_iff (by exact_mod_cast hn)] at hm
  change (m : ℚ) * _ = _ at hm
  have hd : (finrank ℂ V : ℤ) ∣ Nat.card G := ⟨m, by
    rw [mul_comm]; exact_mod_cast hm.symm⟩
  exact_mod_cast hd

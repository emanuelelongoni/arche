import Mathlib

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsGrpActionsOrbitCounting1.TwoElements
noncomputable section

open MulAction
open scoped Classical

/-- Both matrix proofs require a coefficient u with |G|u = 1 to form P.
The share and single-orbit calculations below take place in ℚ. -/
theorem certificate (G X : Type*) [Group G] [Fintype G] [Fintype X] [MulAction G X]
    (size : Fintype.card G = 2) :
    (Fintype.card G : ZMod 2) = 0 ∧
    (¬ ∃ u : ZMod 2, (Fintype.card G : ZMod 2) * u = 1) ∧
    (∃ u : ℚ, (Fintype.card G : ℚ) * u = 1) ∧
    (∀ x : X, (Nat.card (orbit G x) : ℚ) ≠ 0 ∧
      (∑ y : orbit G x, 1 / (Nat.card (orbit G (y:X)) : ℚ)) = 1 ∧
      (∑ y : orbit G x, (Nat.card (stabilizer G (y:X)) : ℚ)) = 2) ∧
    (∑ g : G, (Nat.card (fixedBy X g) : ℚ)) / 2 =
      (Nat.card (orbitRel.Quotient G X) : ℚ) := by
  have zero : (Fintype.card G : ZMod 2) = 0 := by rw [size]; decide
  refine ⟨zero, by simp [zero], ⟨1/2, by rw [size]; norm_num⟩, ?_, ?_⟩
  · intro x
    have : Nonempty (orbit G x) := ⟨⟨x, mem_orbit_self x⟩⟩
    have pos : 0 < Nat.card (orbit G x) := Nat.card_pos
    have nz : (Nat.card (orbit G x) : ℚ) ≠ 0 := by positivity
    have o (y : orbit G x) : orbit G (y:X) = orbit G x := orbit_eq_iff.mpr y.property
    have s (y : orbit G x) : (Nat.card (stabilizer G (y:X)) : ℚ) =
        2 / (Nat.card (orbit G x) : ℚ) := by
      apply (eq_div_iff nz).mpr
      rw [mul_comm]
      have h := card_orbit_mul_card_stabilizer_eq_card_group G (y:X)
      rw [size, o y] at h
      simp only [Nat.card_eq_fintype_card]
      exact_mod_cast h
    refine ⟨nz, ?_, ?_⟩
    · simp_rw [o]
      rw [Finset.sum_const,Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
      field_simp
    simp_rw [s]
    rw [Finset.sum_const,Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
    field_simp
  · apply (div_eq_iff (by norm_num : (2:ℚ) ≠ 0)).mpr
    have h := sum_card_fixedBy_eq_card_orbits_mul_card_group G X
    rw [size] at h
    simp only [orbitRel.Quotient,Nat.card_eq_fintype_card]
    exact_mod_cast h

end
end Arche.Lessons.Astra.ClaimsGrpActionsOrbitCounting1.TwoElements

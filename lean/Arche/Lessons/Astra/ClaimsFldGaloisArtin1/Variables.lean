import Arche.Lessons.Transcendental.SymmetricFunctions

namespace Arche.Lessons.Astra.ClaimsFldGaloisArtin1.Variables

open Arche.Lessons.Transcendental.SymmetricFunctions IntermediateField Module

noncomputable section

abbrev L := Arche.Lessons.Transcendental.SymmetricFunctions.Rat ℚ 3
abbrev S := Equiv.Perm (Fin 3)
abbrev move := act ℚ 3

section
attribute [local -instance] DivisionRing.toRatAlgebra
def fixed (H : Subgroup S) := fixedField (H.map move)

lemma deg (H : Subgroup S) : finrank (fixed H) L = Nat.card H := by
  have hinj : Function.Injective move :=
    action_injective (var ℚ 3) (var_independent ℚ 3) move (symmetric ℚ 3).1
  let e := H.equivMapOfInjective move hinj
  have : Finite (H.map move) := Finite.of_equiv H e.toEquiv
  exact (artin (H.map move)).2.1.trans (Nat.card_congr e.toEquiv).symm

lemma mem (H : Subgroup S) (z : L) :
    z ∈ fixed H ↔ ∀ σ ∈ H, move σ z = z := by
  constructor
  · intro hz σ hσ
    exact hz ⟨_, σ, hσ, rfl⟩
  · rintro h ⟨_, σ, hσ, rfl⟩
    exact h σ hσ

theorem certificate :
    (∀ σ i, move σ (var ℚ 3 i) = var ℚ 3 (σ i)) ∧
    (∀ z : L, z ∈ fixed (Subgroup.zpowers (finRotate 3)) ↔ move (finRotate 3) z = z) ∧
    finrank (fixed (Subgroup.zpowers (finRotate 3))) L = 3 ∧
    (∀ z : L, z ∈ fixed ⊤ ↔ ∀ i j : Fin 3, i ≠ j → move (Equiv.swap i j) z = z) ∧
    finrank (fixed ⊤) L = 6 := by
  refine ⟨(symmetric ℚ 3).1, fun z => ?_, ?_, fun z => ?_, ?_⟩
  · rw [mem]
    refine ⟨fun h => h _ (Subgroup.mem_zpowers _), fun hz σ hσ => ?_⟩
    obtain ⟨n, rfl⟩ := mem_powers_iff_mem_zpowers.mpr hσ
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, map_mul, AlgEquiv.mul_apply, hz]
      exact ih (Subgroup.npow_mem_zpowers _ _)
/^end Arche/i end

  · rw [deg, Nat.card_zpowers]
    apply orderOf_eq_prime
    · ext i
      fin_cases i <;> rfl
    · intro h
      have h0 := DFunLike.congr_fun h 0
      exact absurd h0 (by decide)
  · rw [mem]
    refine ⟨fun h i j _ => h _ (Subgroup.mem_top _), fun h σ _ => ?_⟩
    induction σ using Equiv.Perm.swap_induction_on with
    | one => simp
    | swap_mul σ i j hij ih =>
      rw [map_mul, AlgEquiv.mul_apply, ih, h i j hij]
  · rw [deg, Subgroup.card_top, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    decide

end

end Arche.Lessons.Astra.ClaimsFldGaloisArtin1.Variables

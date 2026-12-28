import Arche.Lessons.Transcendental.SymmetricFunctions

namespace Arche.Lessons.Astra.ClaimsFldGaloisArtin1.Variables

open Arche.Lessons.Transcendental.SymmetricFunctions IntermediateField Module

noncomputable section

variable (K : Type) [Field K]

abbrev L := Arche.Lessons.Transcendental.SymmetricFunctions.Rat K 3
abbrev S := Equiv.Perm (Fin 3)
abbrev move := act K 3

def fixed (H : Subgroup S) : IntermediateField K (L K) := fixedField (H.map (move K))

lemma deg (H : Subgroup S) : finrank (fixed K H) (L K) = Nat.card H := by
  have hinj : Function.Injective (move K) :=
    action_injective (var K 3) (var_independent K 3) (move K) (symmetric.{0,0} K 3).1
  let e := H.equivMapOfInjective (move K) hinj
  have : Finite (H.map (move K)) := Finite.of_equiv H e.toEquiv
  exact (artin (H.map (move K))).2.1.trans (Nat.card_congr e.toEquiv).symm

lemma mem (H : Subgroup S) (z : (L K)) :
    z ∈ fixed K H ↔ ∀ σ ∈ H, (move K) σ z = z := by
  constructor
  · intro hz σ hσ
    exact hz ⟨_, σ, hσ, rfl⟩
  · rintro h ⟨_, σ, hσ, rfl⟩
    exact h σ hσ

def Statement : Prop :=
    (∀ σ i, (move K) σ (var K 3 i) = var K 3 (σ i)) ∧
    (∀ z : (L K), z ∈ fixed K (Subgroup.zpowers (finRotate 3)) ↔ (move K) (finRotate 3) z = z) ∧
    finrank (fixed K (Subgroup.zpowers (finRotate 3))) (L K) = 3 ∧
    (∀ z : (L K), z ∈ fixed K ⊤ ↔ ∀ i j : Fin 3, i ≠ j → (move K) (Equiv.swap i j) z = z) ∧
    finrank (fixed K ⊤) (L K) = 6

theorem degrees : Statement K := by
  unfold Statement
  refine ⟨(symmetric.{0,0} K 3).1, fun z => ?_, ?_, fun z => ?_, ?_⟩
  · rw [mem K]
    refine ⟨fun h => h _ (Subgroup.mem_zpowers _), fun hz σ hσ => ?_⟩
    obtain ⟨n, rfl⟩ := mem_powers_iff_mem_zpowers.mpr hσ
    clear hσ
    change move K (finRotate 3 ^ n) z = z
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, map_mul, AlgEquiv.mul_apply, hz]
      exact ih
  · rw [deg, Nat.card_zpowers]
    apply orderOf_eq_prime
    · ext i
      fin_cases i <;> rfl
    · intro h
      have h0 := congrArg (fun σ : S => σ 0) h
      exact absurd h0 (by decide)
  · rw [mem K]
    refine ⟨fun h i j _ => h _ (Subgroup.mem_top _), fun h σ htop => ?_⟩
    clear htop
    induction σ using Equiv.Perm.swap_induction_on with
    | one => simp
    | swap_mul σ i j hij ih =>
      rw [map_mul, AlgEquiv.mul_apply, ih, h i j hij]
  · rw [deg, Subgroup.card_top, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    decide

theorem certificate : Statement ℚ := degrees ℚ

end

end Arche.Lessons.Astra.ClaimsFldGaloisArtin1.Variables

import Mathlib.GroupTheory.Perm.Cycle.Type

namespace Arche.Lessons.Astra.ClaimsGrpPermutationsSign1.Products
open Equiv Equiv.Perm

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem odd_power_is_e (σ : Perm α) (n : ℕ) (odd : Odd n) (h : σ^n = 1) : sign σ = 1 := by
  rcases Int.units_eq_one_or (sign σ) with he|he
  · exact he
  have e := congrArg sign h
  rw [map_pow,he,odd.neg_one_pow,map_one] at e
  exact absurd e (by decide)

theorem half_of_them (H : Subgroup (Perm (Fin 6))) (hc : Nat.card H = 24)
    (ho : ∃ h : H, sign h.val = -1) :
    Nat.card {x : H // sign x.val = 1} = 12 ∧ Nat.card {x : H // sign x.val = -1} = 12 := by
  classical
  obtain ⟨h,hh⟩ := ho
  let e := Equiv.mulLeft h
  have swap (x : H) : sign x.val = 1 ↔ ¬ sign (e x).val = 1 := by
    change _ ↔ ¬ sign (h.val * x.val) = 1
    rw [map_mul,hh]
    rcases Int.units_eq_one_or (sign x.val) with a|a <;> rw [a] <;> decide
  let bij : {x : H // sign x.val = 1} ≃ {x : H // ¬ sign x.val = 1} := e.subtypeEquiv swap
  have eq := Fintype.card_congr bij
  rw [Fintype.card_subtype_compl] at eq
  have neg : (fun x : H => sign x.val = -1) = (fun x : H => ¬ sign x.val = 1) := by
    funext x
    apply propext
    rcases Int.units_eq_one_or (sign x.val) with a|a <;> rw [a] <;> decide
  rw [Nat.card_eq_fintype_card] at hc
  rw [neg, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl]
  omega

def cycles (σ : Perm α) : ℕ :=
  σ.cycleType.card + (Fintype.card α - σ.cycleType.sum)

theorem even_number_of_cycles :
    (sign (1 : Perm (Fin 3)) = 1 ∧ cycles (1 : Perm (Fin 3)) = 3 ∧ ¬ Even (3 : ℕ)) ∧
    (∀ σ : Perm α, sign σ = 1 → Even (Fintype.card α - cycles σ)) := by
  refine ⟨⟨map_one _,by simp [cycles],by decide⟩,fun σ h => ?_⟩
  rw [sign_of_cycleType, neg_one_pow_eq_one_iff_even (by decide : (-1 : ℤˣ) ≠ 1)] at h
  unfold cycles
  have := σ.sum_cycleType_le
  rw [even_iff_two_dvd] at *
  omega

end Arche.Lessons.Astra.ClaimsGrpPermutationsSign1.Products

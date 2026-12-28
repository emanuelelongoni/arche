import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevGeoAffineAverageAskEverybody1.Coordinates
open Finset
abbrev S := Equiv.Perm (Fin 3)
variable {F : Type*} [Field F]
abbrev V (F : Type*) := Fin 3 → F

def perm (σ : S) (v : V F) : V F := fun i => v (σ⁻¹ i)

def proj (v : V F) : V F := ![v 0,v 1,-v 0-v 1]

noncomputable def avg (v : V F) : V F :=
  (Fintype.card S : F)⁻¹ • ∑ σ : S, perm σ (proj (perm σ⁻¹ v))

private theorem count (i : Fin 3) : (univ.filter (fun σ : S => σ 2 = i)).card = 2 := by
  fin_cases i <;> decide +kernel

theorem certificate (h : (6 : F) ≠ 0) :
    (∀ v : V F, ∑ i, proj v i = 0) ∧
    (∀ v : V F, (∑ i, v i) = 0 → proj v = v) ∧
    (∀ v : V F, avg v = v - (∑ i, v i) • (fun _ => 1/3 : V F)) ∧
    (∀ v : V F, avg v = 0 ↔ ∃ t : F, ∀ i, v i = t) := by
  have three : (3 : F) ≠ 0 := by
    intro e
    exact h (by linear_combination 2 * e)
  have terms (σ : S) (v : V F) (i : Fin 3) :
      perm σ (proj (perm σ⁻¹ v)) i = v i - if σ 2 = i then ∑ j, v j else 0 := by
    obtain ⟨j,rfl⟩ := σ.surjective i
    have e : (∑ j, v (σ j)) = ∑ j, v j := Equiv.sum_comp σ v
    rw [← e]
    fin_cases j <;> simp [perm,proj, Fin.sum_univ_three]
    ring
  have form (v : V F) : avg v = v - (∑ i, v i) • (fun _ => 1/3 : V F) := by
    funext i
    have card : Fintype.card S = 6 := by decide +kernel
    simp only [avg, V, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, terms, sum_sub_distrib,
      ← sum_filter, sum_const, count, card_univ, card, nsmul_eq_mul, Pi.sub_apply]
    push_cast
    field_simp
    ring
  refine ⟨?_, ?_, form, ?_⟩
  · intro v
    simp [proj, Fin.sum_univ_three]
  · intro v hv
    rw [Fin.sum_univ_three] at hv
    funext i
    fin_cases i <;> simp [proj]
    linear_combination -hv
  · intro v
    rw [form, sub_eq_zero]
    constructor
    · intro e
      exact ⟨(∑ i, v i)*(1/3), fun i => congrFun e i⟩
    · rintro ⟨t, ht⟩
      funext i
      simp [ht]
      field_simp

end Arche.Lessons.Astra.ClaimsDevGeoAffineAverageAskEverybody1.Coordinates

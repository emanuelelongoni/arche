import Mathlib

namespace Arche.Lessons.Astra.ClaimsRotations1.Faces
noncomputable section

open Finset
variable {V E F X : Type} [Fintype V] [Fintype E] [Fintype F] [DecidableEq V] [DecidableEq F]

def degree [DecidableEq X] (atEnd : E × Bool → X) (x : X) := #{d | atEnd d = x}

lemma twice [Fintype X] [DecidableEq X] (f : E × Bool → X) :
    ∑ x, (degree f x : ℚ) = 2 * Fintype.card E := by
  have e := card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := f)
    (fun _ _ => mem_univ _)
  rw [card_univ,Fintype.card_prod,Fintype.card_bool,mul_comm] at e
  unfold degree
  exact_mod_cast e.symm

theorem certificate (ends : E × Bool → V) (sides : E × Bool → F)
    (trivalent : ∀ v, degree ends v = 3) :
    let χ := (Fintype.card V : ℚ) - Fintype.card E + Fintype.card F
    (∑ f, (1 - (degree sides f : ℚ)/6)) = χ ∧
    (χ = 2 → (∀ f, degree sides f = 5 ∨ degree sides f = 6) →
      #{f | degree sides f = 5} = 12) ∧
    ∀ g : ℕ, 2 ≤ g → χ = 2 - 2*g → (∀ f, degree sides f = 6 ∨ degree sides f = 7) →
      #{f | degree sides f = 7} = 12*(g-1) := by
  intro χ
  have budget : (∑ f, (1 - (degree sides f : ℚ)/6)) = χ := by
    have h := twice ends
    simp [trivalent] at h
    rw [sum_sub_distrib,← sum_div,twice,sum_const,card_univ,nsmul_eq_mul]
    unfold χ
    linarith
  refine ⟨budget,?_,?_⟩
  · intro sphere polys
    have e : (#{f | degree sides f = 5} : ℚ) = 6 * χ := by
      rw [← budget,mul_sum,← sum_boole]
      apply sum_congr rfl
      intro f _
      rcases polys f with h|h <;> norm_num [h]
    rw [sphere] at e
    norm_num at e
    exact_mod_cast e
  · intro g hg surf polys
    have e : (#{f | degree sides f = 7} : ℚ) = -6 * χ := by
      rw [← budget,mul_sum,← sum_boole]
      apply sum_congr rfl
      intro f _
      rcases polys f with h|h <;> norm_num [h]
    have n : (#{f | degree sides f = 7} : ℚ) = ↑(12*(g-1) : ℕ) := by
      rw [e,surf,Nat.cast_mul,Nat.cast_sub (by omega)]
      push_cast; ring
    exact_mod_cast n
end
end Arche.Lessons.Astra.ClaimsRotations1.Faces

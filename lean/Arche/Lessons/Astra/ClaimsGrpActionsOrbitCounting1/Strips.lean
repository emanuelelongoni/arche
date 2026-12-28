import Mathlib

namespace Arche.Lessons.Astra.ClaimsGrpActionsOrbitCounting1.Strips
noncomputable section
open Finset
abbrev Strip := Fin 3 × Fin 3 × Fin 3 × Fin 3
def rev (s : Strip) : Strip := (s.2.2.2,s.2.2.1,s.2.1,s.1)
def code (s : Strip) : ℕ := 27*s.1.val + 9*s.2.1.val + 3*s.2.2.1.val + s.2.2.2.val
def rep (s : Strip) := if code s ≤ code (rev s) then s else rev s

lemma swap (s : Strip) : rep (rev s) = rep s := by
  have h : ∀ t, code t = code (rev t) → t = rev t := by decide
  unfold rep
  rw [show rev (rev s) = s from rfl]
  split_ifs with a b
  · exact (h s (by omega)).symm
  · rfl
  · rfl
  omega

def same : Setoid Strip := Setoid.ker rep

theorem certificate :
    (∀ s t, same.r s t ↔ s = t ∨ s = rev t) ∧
    Fintype.card Strip = 81 ∧ #{s : Strip | rev s = s} = 9 ∧
    Nat.card (Quotient same) = 45 := by
  have rel (s t : Strip) : same.r s t ↔ s = t ∨ s = rev t := by
    change rep s = rep t ↔ _
    constructor
    · unfold rep
      split_ifs <;> intro e
      · exact Or.inl e
      · exact Or.inr e
      · exact Or.inr (congrArg rev e)
      · exact Or.inl (congrArg rev e)
    rintro (rfl|rfl)
    · rfl
    exact swap _
  refine ⟨rel,by decide,by decide,?_⟩
  have e := Quotient.quotientKerEquivRange rep
  rw [show same = Setoid.ker rep from rfl, Nat.card_congr e]
  have hr : Set.range rep = ↑((univ : Finset Strip).image rep) := by simp
  rw [hr,Nat.card_eq_fintype_card,Fintype.card_coe]
  decide
end
end Arche.Lessons.Astra.ClaimsGrpActionsOrbitCounting1.Strips

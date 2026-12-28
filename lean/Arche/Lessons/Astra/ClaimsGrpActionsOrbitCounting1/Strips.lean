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

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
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
  let f : Quotient same → ↥((univ : Finset Strip).image rep) :=
    Quotient.lift (fun s => ⟨rep s,mem_image_of_mem _ (mem_univ _)⟩)
      (fun _ _ h => Subtype.ext h)
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨s⟩ ⟨t⟩ h
      exact Quotient.sound (show rep s = rep t from congrArg Subtype.val h)
    · rintro ⟨s,hs⟩
      obtain ⟨t,_,rfl⟩ := mem_image.mp hs
      exact ⟨⟦t⟧,rfl⟩
  rw [Nat.card_congr (Equiv.ofBijective f hf),Nat.card_eq_fintype_card,Fintype.card_coe]
  decide
end
end Arche.Lessons.Astra.ClaimsGrpActionsOrbitCounting1.Strips

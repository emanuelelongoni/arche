import Arche.Lessons.Astra.FreeVonDyck1.Shared
import Arche.Lessons.GroupProofs.FreePresentations1.ConjugateProducts

namespace Arche.Lessons.Astra.FreeVonDyck1.Words
open Arche.Lessons.GroupProofs FreePresentations2.Shared FreePresentations1.Shared
open Shared
variable {X H : Type*} [Group H]

theorem certificate (R : Set (Word X)) (φ : X → H) : VonDyck R φ := by
  apply finish
  constructor
  · rintro ⟨f,h⟩ r hr
    rw [← evaluation h,bar_relator hr,map_one]
  intro rel
  have ins {u v : Word X} (s : Ins R u v) : val φ u = val φ v := by
    cases s with
    | pair p q y =>
      have e : val φ [y,(y.1,!y.2)] = 1 := by
        rcases y with ⟨x,b⟩; cases b <;> simp [val]
      rw [val_append,val_append φ (p ++ _),val_append,e,mul_one]
    | rel p q r hr => simp only [val_append,rel r hr,mul_one]
    | relInv p q r hr => simp only [val_append,val_invRev,rel r hr,inv_one,mul_one]
  have invariant {u v : Word X} (s : Moves R u v) : val φ u = val φ v := by
    induction s with
    | refl => rfl
    | tail _ h ih => exact ih.trans (h.elim ins (fun e => (ins e).symm))
  have well {u v : Word X} (h : bar R u = bar R v) : val φ u = val φ v := by
    have chain : Moves R (u ++ FreeGroup.invRev v) [] := by
      apply ((FreePresentations1.ConjugateProducts.equivalent R _).out 1 3).mp
      simp only [bar,val_append,val_invRev] at h ⊢
      rw [h,mul_inv_cancel]
    simpa only [val_append,val_invRev,val_nil,mul_inv_eq_one] using invariant chain
  choose rep repEq using bar_surjective R
  let F (g : Pres R) := val φ (rep g)
  have read (w : Word X) : F (bar R w) = val φ w := well (repEq _)
  have unit : F 1 = 1 := read []
  have mul (g h : Pres R) : F (g*h) = F g * F h := by
    obtain ⟨u,rfl⟩ := bar_surjective R g
    obtain ⟨v,rfl⟩ := bar_surjective R h
    rw [show bar R u * bar R v = bar R (u ++ v) from (val_append _ _ _).symm,
      read, read, read,val_append]
  refine ⟨⟨⟨F,unit⟩,mul⟩,?_⟩
  intro x
  change F (gen R x) = φ x
  simpa [bar,val] using read [(x,true)]

end Arche.Lessons.Astra.FreeVonDyck1.Words

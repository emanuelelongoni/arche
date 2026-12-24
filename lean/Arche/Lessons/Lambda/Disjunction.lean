import Mathlib
import Arche.Lessons.Lambda.Kripke

namespace Arche.Lessons.Lambda.Disjunction
open Kripke F
variable {U W : Type} [PartialOrder U] [PartialOrder W]

lemma transfer (V : Val U) (Z : Val W) (f : U → W)
 (atom : ∀ i w, Z.v i (f w) ↔ V.v i w) (mono : Monotone f)
 (back : ∀ w z, f w ≤ z → ∃ u, w ≤ u ∧ z = f u)
 (a : F) (w : U) : forces Z a (f w) ↔ forces V a w := by
 induction a generalizing w with
 | p => exact atom _ _
 | bot => rfl
 | conj _ _ i j | disj _ _ i j => simp [forces,i,j]
 | imp x y i j =>
   constructor
   · exact fun h u l t => (j u).mp (h _ (mono l) ((i u).mpr t))
   · intro h z l t
     obtain ⟨u,e,rfl⟩ := back w z l
     exact (j u).mpr (h u e ((i u).mp t))

def restrict (V : Val U) (u : U) : Val (Set.Ici u) :=
 ⟨fun i x => V.v i x.val,fun i _ _ l => V.mono i l⟩
lemma cone (V : Val U) (u : U) (a : F) :
 forces (restrict V u) a ⟨u,le_rfl⟩ ↔ forces V a u := by
 exact (transfer (restrict V u) V Subtype.val (fun _ _ => Iff.rfl)
   (fun _ _ l => l) (fun w z l => ⟨⟨z,le_trans w.property l⟩,l,rfl⟩) a ⟨u,le_rfl⟩).symm

def join (V : Val U) (Z : Val W) : Val (WithBot (U ⊕ W)) where
 v i := WithBot.recBotCoe False (Sum.elim (V.v i) (Z.v i))
 mono := by
   intro i x y l
   induction x using WithBot.recBotCoe with
   | bot => exact False.elim
   | coe x =>
     induction y using WithBot.recBotCoe with
     | bot => exact False.elim (WithBot.not_coe_le_bot _ l)
     | coe y =>
       have e := WithBot.coe_le_coe.mp l
       cases x <;> cases y
       · exact V.mono i (Sum.inl_le_inl_iff.mp e)
       · exact False.elim (Sum.not_inl_le_inr e)
       · exact False.elim (Sum.not_inr_le_inl e)
       · exact Z.mono i (Sum.inr_le_inr_iff.mp e)

lemma branches (V : Val U) (Z : Val W) (a b) (u : U) (w : W) :
 (forces (join V Z) a ↑(Sum.inl u : U ⊕ W) ↔ forces V a u) ∧
 (forces (join V Z) b ↑(Sum.inr w : U ⊕ W) ↔ forces Z b w) := by
 constructor
 · refine transfer V (join V Z) (fun x => ↑(Sum.inl x : U ⊕ W)) (fun _ _ => Iff.rfl)
     (fun _ _ l => WithBot.coe_le_coe.mpr (Sum.inl_le_inl_iff.mpr l)) ?_ a u
   intro x y l
   induction y using WithBot.recBotCoe with
   | bot => exact False.elim (WithBot.not_coe_le_bot _ l)
   | coe y =>
     cases y with
     | inl z => exact ⟨z,Sum.inl_le_inl_iff.mp (WithBot.coe_le_coe.mp l),rfl⟩
     | inr => exact False.elim (Sum.not_inl_le_inr (WithBot.coe_le_coe.mp l))
 · refine transfer Z (join V Z) (fun x => ↑(Sum.inr x : U ⊕ W)) (fun _ _ => Iff.rfl)
     (fun _ _ l => WithBot.coe_le_coe.mpr (Sum.inr_le_inr_iff.mpr l)) ?_ b w
   intro x y l
   induction y using WithBot.recBotCoe with
   | bot => exact False.elim (WithBot.not_coe_le_bot _ l)
   | coe y =>
     cases y with
     | inr z => exact ⟨z,Sum.inr_le_inr_iff.mp (WithBot.coe_le_coe.mp l),rfl⟩
     | inl => exact False.elim (Sum.not_inr_le_inl (WithBot.coe_le_coe.mp l))

/-- logic.lambda.disjunction.proof by adjoining a fresh common bottom. -/
theorem disjunction (a b) (d : D ∅ (disj a b)) : D ∅ a ∨ D ∅ b := by
 by_contra! h
 obtain ⟨ha,hb⟩ := h
 rw [kripke] at ha hb
 push Not at ha hb
 obtain ⟨X,o,f,V,u,n⟩ := ha
 obtain ⟨Y,r,g,Z,w,m⟩ := hb
 let L := restrict V u
 let R := restrict Z w
 have e := branches L R a b ⟨u,le_rfl⟩ ⟨w,le_rfl⟩
 rcases (kripke _).mp d _ (join L R) ⊥ with l|t
 · exact n ((cone V u a).mp (e.1.mp (persist _ bot_le l)))
 · exact m ((cone Z w b).mp (e.2.mp (persist _ bot_le t)))
end Arche.Lessons.Lambda.Disjunction

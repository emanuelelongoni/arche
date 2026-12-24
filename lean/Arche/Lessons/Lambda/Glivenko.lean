import Mathlib
import Arche.Lessons.Lambda.Kripke

namespace Arche.Lessons.Lambda.Glivenko
open Kripke F

def holds (v : ℕ → Prop) : F → Prop
 | p n => v n
 | bot => False
 | conj a b => holds v a ∧ holds v b
 | disj a b => holds v a ∨ holds v b
 | imp a b => holds v a → holds v b

lemma topTruth {W : Type} [PartialOrder W] (V : Val W) (w : W)
 (maxw : ∀ u, w ≤ u → u = w) (x) :
 forces V x w ↔ holds (fun i => V.v i w) x := by
 induction x with
 | p | bot => rfl
 | conj _ _ i j | disj _ _ i j => simp [forces,holds,i,j]
 | imp a b i j =>
   rw [forces,holds,← i,← j]
   constructor
   · exact fun h => h w le_rfl
   · intro h u l
     rwa [maxw u l]

/-- logic.lambda.glivenko.proof by maximal extensions and singleton models. -/
theorem glivenko (x) : (∀ v, holds v x) ↔ D ∅ (neg (neg x)) := by
 constructor
 · intro h
   apply (kripke _).mpr
   intro W _ _ V w v _ n
   obtain ⟨u,l,m⟩ := (Set.Ici v).toFinite.exists_maximal ⟨v,le_rfl⟩
   have high : ∀ z, u ≤ z → z = u :=
     fun z e => le_antisymm (m (le_trans l e) e) e
   exact n u l ((topTruth V u high x).mpr (h _))
 · intro d v
   let V : Val Unit := ⟨fun i _ => v i,fun _ _ _ _ => id⟩
   have h := (topTruth V () (by simp) _).mp ((kripke _).mp d Unit V ())
   change ¬¬ holds v x at h
   exact not_not.mp h
end Arche.Lessons.Lambda.Glivenko

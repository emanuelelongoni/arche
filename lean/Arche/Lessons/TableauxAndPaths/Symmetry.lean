import Mathlib
import Arche.Lessons.TableauxAndPaths.Tableaux

namespace Arche.Lessons.TableauxAndPaths.Symmetry
open Arche.Lessons.TableauxAndPaths.Tableaux YoungDiagram Finset
variable {n : ℕ}

def swap (p : Pairs n) : Pairs n := ⟨p.1,p.2.2,p.2.1⟩

lemma reflectCell {a b c d : Y} {m : ℕ} (h : Cell a b c d m) : Cell a c b d m := by
  cases h with
  | join ne lo hi => exact .join ne.symm (lo.trans (inf_comm _ _)) (hi.trans (sup_comm _ _))
  | idle => exact .idle _
  | mark h => exact .mark h
  | bump h g => exact .bump h g

lemma reflect (w : Perm n) : pair w⁻¹ = swap (pair w) := by
  obtain ⟨F,h,r,t⟩ := diagram w
  refine pairUnique (diagram _) ⟨fun i j => F j i,⟨h.2.1,h.1,?_⟩,t,r⟩
  intro i hi j hj
  change Cell _ _ _ _ (marks w.symm i j)
  rw [Tableaux.transpose w hi hj]
  exact reflectCell (h.2.2 j hj i hi)

abbrev Single (n : ℕ) := Σ a : Shape n, Tab a
abbrev InvPerm (n : ℕ) := {w : Perm n // w ^ 2 = 1}
def diag (t : Single n) : Pairs n := ⟨t.1,t.2,t.2⟩
def firstTab (p : Pairs n) : Single n := ⟨p.1,p.2.1⟩

lemma fixed (w : Perm n) : w ^ 2 = 1 ↔ pair w = swap (pair w) := by
  rw [← reflect,oneToOne.eq_iff,pow_two]
  exact mul_eq_one_iff_eq_inv

lemma diagonal (w : InvPerm n) : diag (firstTab (pair w.val)) = pair w.val := by
  have e := (fixed w.val).mp w.property
  generalize pair w.val = p at *
  rcases p with ⟨a,x,y⟩
  have xy : x = y := by simpa [swap,firstTab] using congrArg firstTab e
  subst y
  rfl

noncomputable def singles (n : ℕ) : InvPerm n ≃ Single n where
  toFun w := firstTab (pair w.val)
  invFun t := ⟨(correspondence n).symm (diag t),by
    apply (fixed _).mpr
    change correspondence n _ = swap (correspondence n _)
    rw [Equiv.apply_symm_apply]
    rfl⟩
  left_inv w := by
    apply Subtype.ext
    apply (correspondence n).injective
    simp only [Equiv.apply_symm_apply]
    exact diagonal w
  right_inv t := by
    change firstTab (correspondence n ((correspondence n).symm (diag t))) = t
    rw [Equiv.apply_symm_apply]
    rfl

/-- comb.tableaux.symmetry.proof. Reflection interchanges both chains.
The diagonal pairs are counted once per standard tableau. -/
theorem symmetry (n : ℕ) :
    (∀ w : Perm n, pair w⁻¹ = swap (pair w)) ∧
    Fintype.card (InvPerm n) = ∑ a : Shape n, f a := by
  refine ⟨reflect,?_⟩
  rw [Fintype.card_congr (singles n)]
  unfold Single
  rw [Fintype.card_sigma]
  rfl

end Arche.Lessons.TableauxAndPaths.Symmetry

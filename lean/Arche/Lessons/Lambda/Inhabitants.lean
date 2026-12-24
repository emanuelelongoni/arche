import Mathlib
import Arche.Lessons.Lambda.CurryHoward

namespace Arche.Lessons.Lambda.Inhabitants
open Terms Terms.T SimpleTypes SimpleTypes.Ty
open CurryHoward
variable {i j : ℕ} {t : T}
lemma basicShort (i) : short [base i] := by
 intro k A B e
 cases (one e).2
lemma pairShort (i) : short [base i,base i] := by
 intro k A B e
 have h := two e
 simp at h

lemma projections (i) (t) :
 NF [] t (arr (base i) (arr (base i) (base i))) ↔
 t = lam (lam (v 1)) ∨ t = lam (lam (v 0)) := by
 constructor
 · intro h
   obtain ⟨_,rfl,m⟩ := start h
   cases shape (basicShort i) m with
   | bare e => cases (one e).2
   | abstraction n =>
     cases shape (pairShort i) n with
     | applied e _ => have h' := two e; simp at h'
     | bare e =>
       rcases two e with ⟨rfl,_⟩|⟨rfl,_⟩ <;> simp
 · rintro (rfl|rfl) <;> exact ⟨.abs (.abs (.var rfl)),lamN (lamN (varN _))⟩

abbrev fn (i j) := arr (base i) (base j)
lemma fnShort (i j) : short [fn i j] := by
 intro k A B e
 have h := (one e).2
 simp [fn] at h
 exact ⟨j,h.2.symm⟩

def iter : ℕ → T
 | 0 => v 0
 | n+1 => ap (v 1) (iter n)

lemma iterNF (i n) : NF [base i,fn i i] (iter n) (base i) := by
 induction n with
 | zero => exact ⟨.var rfl,varN _⟩
 | succ n ih =>
   refine ⟨.app (.var (A := fn i i) rfl) ih.1,?_⟩
   rw [iter]
   intro z e
   cases e with
   | left l => exact varN _ l
   | right r => exact ih.2 r

lemma onlyIter (i) (t) (d : NF [base i,fn i i] t (base i)) : ∃ n, t = iter n := by
 have s : short [base i,fn i i] := by
   intro k A B e
   have h := two e
   simp [fn] at h
   exact ⟨i,h.2.2.symm⟩
 induction t with
 | lam => cases shape s d
 | v =>
   cases shape s d with
   | bare e =>
     have h := two e
     simp [fn] at h
     subst_vars
     exact ⟨0,rfl⟩
 | ap _ _ _ ih =>
   cases shape s d with
   | applied e n =>
     have h := two e
     simp [fn] at h
     obtain ⟨rfl,rfl⟩ := h
     obtain ⟨k,rfl⟩ := ih n
     exact ⟨k+1,rfl⟩

lemma numerals (i t) : NF [] t (arr (fn i i) (fn i i)) ↔
 (∃ n, t = lam (lam (iter n))) ∨ t = lam (v 0) := by
 constructor
 · intro h
   obtain ⟨_,rfl,m⟩ := start h
   cases shape (fnShort i i) m with
   | bare e => rw [(one e).1]; exact Or.inr rfl
   | abstraction n =>
     obtain ⟨k,rfl⟩ := onlyIter i _ n
     exact Or.inl ⟨k,rfl⟩
 · rintro (⟨k,rfl⟩|rfl)
   · exact ⟨.abs (.abs (iterNF i k).1),lamN (lamN (iterNF i k).2)⟩
   · exact ⟨.abs (.var rfl),lamN (varN _)⟩

lemma impossible (ne : i ≠ j) : ¬ Has [] t (arr (fn i j) (base i)) := by
 intro d
 obtain ⟨_,h⟩ := normalize (erase d)
 obtain ⟨_,_,m⟩ := start h
 cases shape (fnShort i j) m with
 | bare e => cases (one e).2
 | applied e _ =>
   have h' := (one e).2
   simp [fn,Ne.symm ne] at h'

/-- x.logic.lambda.inhabitants.solution, complete lists modulo bound names. -/
theorem inhabitants (ne : i ≠ j) :
 (∀ x, NF [] x (arr (base i) (arr (base i) (base i))) ↔
   x = lam (lam (v 1)) ∨ x = lam (lam (v 0))) ∧
 (∀ x, NF [] x (arr (fn i i) (fn i i)) ↔
   (∃ n, x = lam (lam (iter n))) ∨ x = lam (v 0)) ∧
 (∀ x, ¬ Has [] x (arr (fn i j) (base i))) :=
 ⟨projections i,numerals i,fun _ => impossible ne⟩
end Arche.Lessons.Lambda.Inhabitants

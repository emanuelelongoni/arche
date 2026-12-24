import Mathlib
import Arche.Lessons.Lambda.Normalisation

namespace Arche.Lessons.Lambda.CurryHoward
open Terms Terms.T SimpleTypes SimpleTypes.Ty

inductive ND : List Ty → Ty → Prop
 | hyp {g : List Ty} {i : ℕ} {a} : g[i]? = some a → ND g a
 | elim {g a b} : ND g (arr a b) → ND g a → ND g b
 | intro {g a b} : ND (a :: g) b → ND g (arr a b)

variable {g : List Ty} {a b : Ty} {t : T}
lemma erase (h : Has g t a) : ND g a := by
 induction h with
 | var m => exact .hyp m
 | app _ _ i j => exact .elim i j
 | abs _ i => exact .intro i

lemma decorate (h : ND g a) : ∃ t, Has g t a := by
 induction h with
 | hyp m => exact ⟨_,.var m⟩
 | elim _ _ i j =>
   obtain ⟨_,x⟩ := i
   obtain ⟨_,y⟩ := j
   exact ⟨_,.app x y⟩
 | intro _ i =>
   obtain ⟨_,x⟩ := i
   exact ⟨_,.abs x⟩

abbrev NF (G : List Ty) (x : T) (A : Ty) := Has G x A ∧ Normal x
lemma normalize (h : ND g a) : ∃ t, NF g t a := by
 obtain ⟨x,d⟩ := decorate h
 obtain ⟨y,⟨r,n⟩,uniq⟩ := (Normalisation.normalisation d).2
 refine ⟨y,?_,n⟩
 clear n uniq
 induction r with
 | refl => exact d
 | tail _ e i => exact preservation i e

-- All contexts in the inversions have at most one argument per head.
def short (G : List Ty) := ∀ (i : ℕ) A B, G[i]? = some (arr A B) → ∃ j, B = base j
inductive Shape (G : List Ty) : T → Ty → Prop
 | abstraction {x A B} : NF (A :: G) x B → Shape G (lam x) (arr A B)
 | bare {i : ℕ} {A} : G[i]? = some A → Shape G (v i) A
 | applied {i : ℕ} {A j x} : G[i]? = some (arr A (base j)) → NF G x A →
     Shape G (ap (v i) x) (base j)

lemma shape (s : short g) (h : NF g t a) : Shape g t a := by
 obtain ⟨d,n⟩ := h
 induction d with
 | var m => exact .bare m
 | abs h _ => exact .abstraction ⟨h,fun _ e => n (.abs e)⟩
 | app _ h i _ =>
   cases i s (fun _ e => n (.left e)) with
   | abstraction => exact (n (.beta ..)).elim
   | bare m =>
     obtain ⟨j,rfl⟩ := s _ _ _ m
     exact .applied m ⟨h,fun _ e => n (.right e)⟩

lemma emptyShape (h : NF [] t a) : Shape [] t a := shape (by simp [short]) h
lemma start (h : NF [] t (arr a b)) : ∃ u, t = lam u ∧ NF [a] u b := by
 cases emptyShape h with
 | abstraction e => exact ⟨_,rfl,e⟩
 | bare e => simp at e

lemma noBasic (i) : ¬ ND [] (base i) := by
 intro d
 obtain ⟨_,h⟩ := normalize d
 cases emptyShape h with
 | bare e | applied e _ => simp at e

lemma one {i : ℕ} {A B : Ty} (h : [A][i]? = some B) : i = 0 ∧ A = B := by
 cases i <;> simp_all
lemma two {i : ℕ} {A B C : Ty} (h : [A,B][i]? = some C) :
 (i = 0 ∧ A = C) ∨ (i = 1 ∧ B = C) := by
 cases i with
 | zero => simp_all
 | succ i =>
   obtain ⟨rfl,rfl⟩ := one (i := i) (A := B) h
   simp

abbrev headTy (i j) := arr (arr (base i) (base j)) (base i)
lemma noPeirce (i j : ℕ) (ne : i ≠ j) : ¬ ND [] (arr (headTy i j) (base i)) := by
 intro d
 obtain ⟨_,h⟩ := normalize d
 obtain ⟨_,_,m⟩ := start h
 have s : short [headTy i j] := by
   intro k A B e
   have q := (one e).2
   simp [headTy] at q
   exact ⟨i,q.2.symm⟩
 cases shape s m with
 | bare e => cases (one e).2
 | applied e n =>
   have q := (one e).2
   simp [headTy] at q
   subst_vars
   cases shape s n with
   | bare r => cases (one r).2
   | abstraction p =>
     have z : short [base i,headTy i j] := by
       intro k A B r
       have l := two r
       simp [headTy] at l
       exact ⟨i,l.2.2.symm⟩
     cases shape z p with
     | bare r | applied r _ =>
       have l := two r
       simp [headTy,ne] at l

/-- logic.lambda.curry-howard.proof, the correspondence, normal deductions,
absence of closed atoms and the classical Peirce formula. -/
theorem curryHoward :
 (∀ G A, ND G A ↔ ∃ x, Has G x A) ∧
 (∀ G A, ND G A → ∃ x, NF G x A) ∧
 (∀ i, ¬ ND [] (base i)) ∧
 (∀ i j, i ≠ j → ¬ ND [] (arr (headTy i j) (base i))) ∧
 (∀ P Q : Prop, ((P → Q) → P) → P) := by
 refine ⟨fun _ _ => ⟨decorate,fun ⟨_,d⟩ => erase d⟩,fun _ _ => normalize,noBasic,noPeirce,?_⟩
 intro P Q h
 by_cases p : P
 · exact p
 · exact h (fun k => (p k).elim)
end Arche.Lessons.Lambda.CurryHoward

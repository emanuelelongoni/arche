import Mathlib
import Arche.Lessons.TableauxAndPaths.Tableaux

namespace Arche.Lessons.TableauxAndPaths.Longest
open Arche.Lessons.TableauxAndPaths.Tableaux YoungDiagram Finset
variable {n : ℕ}

abbrev width (a : Y) := a.rowLen 0

lemma firstRow {a b c d : Y} {m : ℕ} (h : Cell a b c d m) :
    width d = if m = 1 then width a + 1 else max (width b) (width c) := by
  cases h with
  | join ne lo hi =>
    rw [hi]
    simp only [Nat.zero_ne_one,↓reduceIte]
    apply lenEq
    intro l
    simp [width,← mem_iff_lt_rowLen,mem_sup,lt_max_iff]
  | bump t r => simp [width,(addFacts r).2.2]
  | mark t => simp [width,(addFacts t).2.2]
  | idle => simp

/-- Store the sequence with its last index at the head. Each recursive
bound enforces strict increase in both coordinates when read forwards. -/
def Fits (w : Perm n) : ℕ → ℕ → List (Fin n) → Prop
  | _,_,[] => True
  | i,j,k::l => k.val < i ∧ (w k).val < j ∧ Fits w k.val (w k).val l

variable {w : Perm n} {i j : ℕ}
lemma enlarge {l : List (Fin n)} {u v : ℕ} (h : Fits w i j l) (a : i ≤ u) (b : j ≤ v) :
    Fits w u v l := by
  cases l with
  | nil => trivial
  | cons k l => exact ⟨h.1.trans_le a,h.2.1.trans_le b,h.2.2⟩

def Best (w : Perm n) (i j k : ℕ) :=
  (∃ l, Fits w i j l ∧ l.length = k) ∧ ∀ l, Fits w i j l → l.length ≤ k

lemma empty (w : Perm n) (h : i = 0 ∨ j = 0) : Best w i j 0 := by
  refine ⟨⟨[],trivial,rfl⟩,?_⟩
  rintro (_|⟨k,l⟩) g
  · exact le_rfl
  · obtain ⟨a,b,_⟩ := g
    omega

lemma noMark (hi : i < n) (e : marks w i j ≠ 1) {u v : ℕ}
    (a : Best w (i+1) j u) (b : Best w i (j+1) v) :
    Best w (i+1) (j+1) (max u v) := by
  constructor
  · rcases le_total u v with h|h
    · obtain ⟨l,g,q⟩ := b.1
      exact ⟨l,enlarge g (by omega) le_rfl,q.trans (max_eq_right h).symm⟩
    obtain ⟨l,g,q⟩ := a.1
    exact ⟨l,enlarge g le_rfl (by omega),q.trans (max_eq_left h).symm⟩
  rintro (_|⟨k,l⟩) g
  · exact Nat.zero_le _
  obtain ⟨x,y,t⟩ := g
  by_cases r : k.val < i
  · exact (b.2 (k::l) ⟨r,y,t⟩).trans (le_max_right _ _)
  have eq : k = ⟨i,hi⟩ := Fin.ext (by simp; omega)
  have ne : (w k).val ≠ j := by rw [eq]; exact mt (markOne w hi).mpr e
  exact (a.2 (k::l) ⟨x,by omega,t⟩).trans (le_max_left _ _)

lemma withMark (hi : i < n) (e : marks w i j = 1) {u : ℕ} (a : Best w i j u) :
    Best w (i+1) (j+1) (u+1) := by
  let k : Fin n := ⟨i,hi⟩
  have eq : (w k).val = j := (markOne w hi).mp e
  constructor
  · obtain ⟨l,g,q⟩ := a.1
    exact ⟨k::l,⟨Nat.lt_succ_self _,by omega,by rw [eq]; exact g⟩,by simp [q]⟩
  rintro (_|⟨p,l⟩) g
  · exact Nat.zero_le _
  obtain ⟨x,y,t⟩ := g
  by_cases h : p = k
  · subst p
    rw [eq] at t
    exact Nat.succ_le_succ (a.2 l t)
  have r : p.val ≠ i := fun z => h (Fin.ext z)
  have s : (w p).val ≠ j := fun z => h (w.injective (Fin.ext (z.trans eq.symm)))
  exact (a.2 (p::l) ⟨by omega,by omega,t⟩).trans (Nat.le_succ _)

lemma rectangles {F : Grid} (h : Valid n (marks w) F) :
    ∀ i ≤ n, ∀ j ≤ n, Best w i j (width (F i j)) := by
  apply gridInd (fun i j => Best w i j (width (F i j)))
  · intro i hi
    rw [h.1 i hi]
    simpa [width,rowLen_eq_card,row] using empty w (i := i) (j := 0) (.inr rfl)
  · intro j hj
    rw [h.2.1 j hj]
    simpa [width,rowLen_eq_card,row] using empty w (i := 0) (j := j) (.inl rfl)
  intro i hi j hj a b c
  rw [firstRow (h.2.2 i hi j hj)]
  split
  · exact withMark hi (by assumption) a
  · exact noMark hi (by assumption) b c

/-- comb.tableaux.longest.proof. The first row length is attained and bounds
every strictly increasing sequence of permutation marks. -/
theorem longest (w : Perm n) : Best w n n (width (pair w).1.val) := by
  obtain ⟨F,h,r,_⟩ := diagram w
  have result := rectangles h n le_rfl n le_rfl
  rw [r n le_rfl,(pair w).2.1.property.2 n le_rfl] at result
  exact result

end Arche.Lessons.TableauxAndPaths.Longest

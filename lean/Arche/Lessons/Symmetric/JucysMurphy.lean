import Mathlib
import Arche.Lessons.Symmetric.Submodule
import Arche.Lessons.TableauxAndPaths.Tableaux

namespace Arche.Lessons.Symmetric.JucysMurphy
open Arche.Lessons.TableauxAndPaths.Tableaux Finset
noncomputable section

def content (p : ℕ × ℕ) : ℤ := (p.2 : ℤ) - p.1
def total (a : Y) := ∑ p ∈ a.cells, content p

lemma pairDifference (a : Y) :
    (∑ p ∈ a.cells, (p.2 : ℤ)) - (∑ p ∈ a.cells, (p.1 : ℤ)) = total a := by
  simp [total, content, sum_sub_distrib]

lemma difference {a b : Y} {i : ℕ} (h : AddRow a b i) :
    total b - total a = content (i,a.rowLen i) := by
  have fresh : (i,a.rowLen i) ∉ a.cells := by
    simp [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen]
  unfold AddRow at h
  unfold total
  rw [h, sum_insert fresh, add_sub_cancel_right]

lemma distinct {a : Y} {i j : ℕ} (h : i < j) :
    content (j,a.rowLen j) < content (i,a.rowLen i) := by
  have := a.rowLen_anti i j h.le
  simp only [content]
  omega

lemma recover {a b d : Y} (hb : Inc 1 a b) (hd : Inc 1 a d)
    (e : total b - total a = total d - total a) : b = d := by
  obtain ⟨i,hi⟩ := strictRow hb.1 (by
    rintro rfl
    have := hb.2
    omega)
  obtain ⟨j,hj⟩ := strictRow hd.1 (by
    rintro rfl
    have := hd.2
    omega)
  rw [difference hi, difference hj] at e
  rcases lt_trichotomy i j with l|rfl|l
  · exact False.elim ((distinct (a := a) l).ne e.symm)
  · exact nextUnique hi hj
  · exact False.elim ((distinct (a := a) l).ne e)

variable {n : ℕ}
abbrev Standard (n : ℕ) := Σ a : Shape n, Tab a

def sequence (t : Standard n) (k : Fin n) :=
  total (t.2.val (k.val+1)) - total (t.2.val k.val)

/-- grp.symmetric.jucys-murphy.proof, step 3. Successive box contents
recover the entire chain, including the final shape. -/
theorem separates : Function.Injective (sequence (n := n)) := by
  rintro ⟨a,t⟩ ⟨b,u⟩ e
  have stages : ∀ i ≤ n, t.val i = u.val i := by
    intro i
    induction i with
    | zero => exact fun _ => t.property.1.1.trans u.property.1.1.symm
    | succ i ih =>
      intro hi
      have prev := ih (by omega)
      have step := t.property.1.2 i hi
      have eq : total (t.val (i+1)) - total (t.val i) =
          total (u.val (i+1)) - total (u.val i) := congrFun e ⟨i,hi⟩
      rw [prev] at step eq
      exact recover step (u.property.1.2 i hi) eq
  have last : a = b := Subtype.ext ((t.property.2 n le_rfl).symm.trans
    ((stages n le_rfl).trans (u.property.2 n le_rfl)))
  subst b
  have same : t = u := by
    apply Subtype.ext
    funext i
    rcases le_total i n with h|h
    · exact stages i h
    · exact (t.property.2 i h).trans (u.property.2 i h).symm
  rw [same]

open Arche.Lessons.Symmetric.Submodule Equiv
variable (K : Type) [Field K]

lemma uniqueTerm (t : Numbering n) (p q : G n) (hp : p ∈ C t) (hq : q ∈ C t)
    (e : relabel p t.row = relabel q t.row) : p = q := by
  apply inv_injective
  apply Equiv.ext
  intro x
  exact t.unique _ _ (congrFun e x)
    ((colMem.mp (invCol hp) x).trans (colMem.mp (invCol hq) x).symm)

lemma term (t : Numbering n) (p : G n) (hp : p ∈ C t) :
    alt K t t.row (relabel p t.row) = ε K p := by
  rw [alt,Finset.sum_apply',sum_eq_single_of_mem p hp,Finsupp.single_eq_same]
  intro q hq ne
  exact Finsupp.single_eq_of_ne fun e => ne (uniqueTerm t p q hp hq e).symm

lemma missing (t : Numbering n) (i j : Fin n) (hr : t.row i ≠ t.row j)
    (hc : t.col i ≠ t.col j) (p : G n) (hp : p ∈ C t) :
    relabel (swap i j) t.row ≠ relabel p t.row := by
  intro eq
  have row : t.row (swap i j (p i)) = t.row i := by
    simpa [relabel] using congrFun eq (p i)
  have col := colMem.mp hp i
  have nj : p i ≠ j := fun e => hc (col.symm.trans (congrArg t.col e))
  by_cases ni : p i = i
  · rw [ni,swap_apply_left] at row
    exact hr row.symm
  rw [swap_apply_of_ne_of_ne ni nj] at row
  exact ni (t.unique _ _ row col)

/-- grp.symmetric.jucys-murphy.proof, step 1. The coefficient at the
transposed tabloid is +1 in a row, -1 in a column and zero otherwise. -/
theorem coefficient (t : Numbering n) (i j : Fin n) (ne : i ≠ j) :
    alt K t t.row (relabel (swap i j) t.row) =
      if t.row i = t.row j then 1 else if t.col i = t.col j then -1 else 0 := by
  by_cases hr : t.row i = t.row j
  · have eq : relabel (swap i j) t.row = relabel 1 t.row := by
      funext x
      simpa [relabel] using swapFix t.row hr x
    rw [eq,term K t 1 (colMem.mpr fun _ => rfl)]
    simp [hr,ε]
  rw [ite_eq_right hr]
  by_cases hc : t.col i = t.col j
  · rw [term K t _ (colMem.mpr (swapFix t.col hc))]
    simp [hc,ε,Equiv.Perm.sign_swap ne]
  rw [ite_eq_right hc,alt,Finset.sum_apply']
  exact sum_eq_zero fun p hp => Finsupp.single_eq_of_ne (missing t i j hr hc p hp)

end
end Arche.Lessons.Symmetric.JucysMurphy

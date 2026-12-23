import Mathlib
import Arche.Lessons.Graphs.Basic

import Arche.Lessons.Graphs.MatrixTree
open Arche.Lessons.Graphs.MatrixTree
open Matrix Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Arche.Lessons.Graphs.CayleyDeterminant

def minor (n : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) ℤ :=
  of fun i j => (if i = j then (n:ℤ)+2 else 0) - 1

/-- comb.graphs.cayley.proof-by-a-determinant. Both row operations on the complete graph minor. -/
theorem evaluate (n : ℕ) : (minor n).det = (n+2:ℤ)^n := by
  let A := minor n
  let B := A.updateRow 0 (fun _ => 1)
  have col : (∑ k, (1:ℤ) • A k) = fun _ => (1:ℤ) := by
    funext j
    rw [Finset.sum_apply]
    simp [A,minor,sum_sub_distrib]
  have hb : B.det = A.det := by
    have h := det_updateRow_sum A 0 (fun _ => (1:ℤ))
    rw [col,one_smul] at h
    exact h
  let C : Matrix (Fin (n+1)) (Fin (n+1)) ℤ :=
    of fun i j => if i = 0 then 1 else if i = j then (n:ℤ)+2 else 0
  have hc : C.det = B.det := by
    apply det_eq_of_forall_row_eq_smul_add_const (fun i => if i = 0 then 0 else 1) 0 (by simp)
    intro i j
    by_cases h : i = 0
    · simp [C,B,h]
    · simp [C,B,h,A,minor]
  have tri : C.IsUpperTriangular := by
    intro i j h
    change j < i at h
    simp [C, ne_of_gt h, ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) h)]
  rw [← show B.det = (minor n).det from hb, ← hc, det_of_isUpperTriangular tri,
    Fin.prod_univ_succ]
  simp [C]


lemma ones {V : Type} [Fintype V] :
    trees (fun _ : Sym2 V => (1:ℤ)) =
      (Nat.card {G : SimpleGraph V // G.IsTree} : ℤ) := by
  simp [trees,Nat.card_eq_fintype_card]

/-- comb.graphs.cayley.proof-by-a-determinant. Specialise the weighted formula at one. -/
theorem cayley (n : ℕ) :
    Nat.card {G : SimpleGraph (Fin (n+2)) // G.IsTree} = (n+2)^n := by
  have hr : Rows 0 (Fin.succ : Fin (n+1) → Fin (n+2)) :=
    ⟨Fin.succ_injective _,Fin.succ_ne_zero,fun v h => ⟨v.pred h,Fin.succ_pred _ _⟩⟩
  have h := matrixTree (fun _ => (1:ℤ)) 0 _ hr (Fintype.card_fin _)
  have he : (lap (fun _ : Sym2 (Fin (n+2)) => (1:ℤ))).submatrix Fin.succ Fin.succ =
      minor n := by
    ext i j
    by_cases e : i = j
    · subst j
      simp [lap,minor]
      rw [← add_sum_erase _ _ (mem_univ i.succ)]
      simp only [ite_true, zero_add]
      rw [sum_congr rfl (g := fun _ => (1:ℤ)) (fun j hj => ite_eq_right (ne_of_mem_erase hj).symm)]
      simp [card_erase_of_mem]
      ring
    · simp [lap,minor,e]
  rw [he,evaluate] at h
  rw [ones] at h
  apply Nat.cast_injective (R := ℤ)
  rw [Int.natCast_pow,Int.natCast_add]
  exact h.symm

end Arche.Lessons.Graphs.CayleyDeterminant

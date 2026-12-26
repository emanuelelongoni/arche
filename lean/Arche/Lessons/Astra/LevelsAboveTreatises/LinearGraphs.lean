import Mathlib

namespace Arche.Lessons.Astra.LevelsAboveTreatises.LinearGraphs

open Matrix 
noncomputable section

abbrev V := Fin 5

def graph (c : V → Fin 3) : SimpleGraph V :=
  SimpleGraph.fromRel (fun i j => c i = 0 ∧ c j = 1)

instance (c : V → Fin 3) : DecidableRel (graph c).Adj :=
  fun i j => inferInstanceAs (Decidable (i ≠ j ∧
    ((c i = 0 ∧ c j = 1) ∨ (c j = 0 ∧ c i = 1))))

def A (c : V → Fin 3) : Matrix V (Fin 2) ℂ :=
  Matrix.of fun i j => if (c i).val = j.val then 1 else 0

def B (c : V → Fin 3) : Matrix (Fin 2) V ℂ :=
  Matrix.of fun i j => if (c j).val + i.val = 1 then 1 else 0

lemma factor (c : V → Fin 3) : (graph c).adjMatrix ℂ = A c * B c := by
  ext i j
  have adj : (graph c).Adj i j ↔ (c i = 0 ∧ c j = 1) ∨ (c j = 0 ∧ c i = 1) := by
    rw [graph, SimpleGraph.fromRel_adj]
    grind
  simp only [SimpleGraph.adjMatrix_apply, adj]
  simp [A,B, Matrix.mul_apply, Fin.sum_univ_succ]
  generalize c i = u
  generalize c j = v
  fin_cases u <;> fin_cases v <;> norm_num

def starColors : V → Fin 3 := ![0,1,1,1,1]
def squareColors : V → Fin 3 := ![0,0,1,1,2]

theorem different : ¬ Nonempty (graph starColors ≃g graph squareColors) := by
  rintro ⟨e⟩
  have h : ∀ i, ∃ j, (graph starColors).Adj i j := by decide
  obtain ⟨j,hj⟩ := h (e.symm 4)
  have he := e.map_rel_iff.mpr hj
  rw [e.apply_symm_apply] at he
  exact (show ∀ k, ¬ (graph squareColors).Adj 4 k by decide) (e j) he

theorem same :
    ((graph starColors).adjMatrix ℂ).charpoly = ((graph squareColors).adjMatrix ℂ).charpoly := by
  have s : B starColors * A starColors = !![(0:ℂ),4;1,0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [B,A,starColors,Matrix.mul_apply,Fin.sum_univ_succ]
  have q : B squareColors * A squareColors = !![(0:ℂ),2;2,0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [B,A,squareColors,Matrix.mul_apply,Fin.sum_univ_succ]
  have le : Fintype.card (Fin 2) ≤ Fintype.card V := by decide
  rw [factor, factor, charpoly_mul_comm_of_le _ _ le, charpoly_mul_comm_of_le _ _ le, s, q]
  simp [charpoly,charmatrix,det_fin_two]
  rw [← map_pow]
  norm_num

end
end Arche.Lessons.Astra.LevelsAboveTreatises.LinearGraphs

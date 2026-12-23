import Mathlib
import Arche.Lessons.GraphSpectra.CancellingCycles
open Matrix Polynomial Finset
namespace Arche.Lessons.GraphSpectra.TreeEigenvalues
variable {n : ℕ}
abbrev I (n : ℕ) := Fin (n+1)
noncomputable def pencil (L : Matrix (I n) (I n) ℝ) : Matrix (I n) (I n) ℝ[X] :=
  Matrix.of fun i j => C (L i j) + X * C (if i = j then 1 else 0)

noncomputable def row (L : Matrix (I n) (I n) ℝ) (i : I n) :=
  Matrix.of fun x y => if x = i then (if x = y then (1:ℝ) else 0) else L x y

lemma minor (L : Matrix (I n) (I n) ℝ) (i : I n) :
    (row L i).det = (L.submatrix i.succAbove i.succAbove).det := by
  rw [det_succ_row _ i, sum_eq_single i]
  · have h : (row L i).submatrix i.succAbove i.succAbove =
        L.submatrix i.succAbove i.succAbove := by
      ext x y
      simp [row, Fin.succAbove_ne]
    rw [h, pow_add, ← mul_pow]
    simp [row]
  · intro j _ hj
    simp [row, Ne.symm hj]
  · simp

lemma linearTerms (L : Matrix (I n) (I n) ℝ) :
    eval 0 (derivative (pencil L).det) = ∑ i, (row L i).det := by
  conv_lhs => rw [← det_transpose, det_apply']
  simp_rw [map_sum, derivative_mul, derivative_intCast, zero_mul, zero_add,
    derivative_prod_finset, Finset.mul_sum]
  rw [sum_comm, eval_finsetSum]
  apply sum_congr rfl
  intro i _
  conv_rhs => rw [← det_transpose, det_apply']
  simp only [eval_finsetSum]
  apply sum_congr rfl
  intro σ _
  rw [← Finset.prod_erase_mul _ _ (mem_univ i)]
  simp only [transpose_apply, pencil, of_apply, derivative_add, derivative_C,
    derivative_mul, derivative_X, eval_mul, eval_intCast, eval_prod, eval_add,
    eval_C, eval_X, zero_mul, mul_zero, add_zero, zero_add, one_mul]
  congr 2
  · apply prod_congr rfl
    intro j hj
    simp [row, (mem_erase.mp hj).1]
  · simp [row]

/-- comb.spectra.tree-eigenvalues.proof, with the spectral factorisation and
the common cofactor supplied by the spectral and matrix-tree theorems. -/
theorem count (L : Matrix (I n) (I n) ℝ) (μ : Fin n → ℝ) (τ : ℝ)
    (spec : (pencil L).det = X * ∏ j, (X + C (μ j)))
    (mt : ∀ i : I n, (L.submatrix i.succAbove i.succAbove).det = τ) :
    τ = (∏ j, μ j) / ((n:ℝ)+1) := by
  have spectral : eval 0 (derivative (pencil L).det) = ∏ j, μ j := by
    rw [spec, derivative_mul]
    simp [eval_prod]
  have rows := linearTerms L
  simp_rw [minor, mt] at rows
  rw [spectral] at rows
  apply (eq_div_iff (by positivity : (n:ℝ)+1 ≠ 0)).2
  simpa [I, mul_comm] using rows.symm

open SimpleGraph

lemma factor (L : Matrix (I n) (I n) ℝ) (h : L.IsHermitian) :
    (pencil L).det = ∏ j, (X + C (h.eigenvalues j)) := by
  let φ : ℝ[X] →+* ℝ[X] := (aeval (-X : ℝ[X])).toRingHom
  have x : φ X = -X := by simp [φ]
  have c (r : ℝ) : φ (C r) = C r := by simp [φ]
  have m : pencil L = -(φ.mapMatrix (charmatrix L)) := by
    ext i j
    by_cases e : i = j
    · subst j; simp [pencil,charmatrix_apply_eq,x,c,add_comm]
    · simp [pencil,e,c]
  rw [m,det_neg,← RingHom.map_det,← charpoly,h.charpoly_eq,map_prod]
  rw [← card_univ,← prod_const,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  simp [x,c,add_comm]

/-- comb.spectra.tree-eigenvalues.proof. Remove any one occurrence of the
zero eigenvalue. The remaining factors include all further zeros. -/
theorem treeEigenvalues (G : SimpleGraph (I n)) [DecidableRel G.Adj]
    (i : I n) (zero : (G.isHermitian_lapMatrix ℝ).eigenvalues i = 0) :
    (Nat.card {T : {H : SimpleGraph (I n) // H.IsTree} // T.val ≤ G} : ℝ) =
    (∏ j : Fin n, (G.isHermitian_lapMatrix ℝ).eigenvalues (i.succAbove j)) / ((n:ℝ)+1) := by
  apply count (G.lapMatrix ℝ) _ _
  · rw [factor _ (G.isHermitian_lapMatrix ℝ),Fin.prod_univ_succAbove _ i,zero]
    simp
  · exact CancellingCycles.graphCount G

end Arche.Lessons.GraphSpectra.TreeEigenvalues

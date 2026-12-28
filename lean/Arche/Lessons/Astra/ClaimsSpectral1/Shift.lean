import Mathlib
namespace Arche.Lessons.Astra.ClaimsSpectral1.Shift
open MeasureTheory Set Real Filter Topology
noncomputable section

/-- The eigenvector equation in coordinates, dimension n+1. -/
theorem touch (n : ℕ) (ε z : ℂ) :
    (∃ v : Fin (n+1) → ℂ, v ≠ 0 ∧
      (∀ i : Fin n, v i.succ = z * v i.castSucc) ∧ ε * v 0 = z * v (Fin.last n)) ↔
      z^(n+1) = ε := by
  constructor
  · rintro ⟨v,hv,hstep,hlast⟩
    have eq (i : Fin (n+1)) : v i = z^i.val * v 0 := by
      induction i using Fin.induction with
      | zero => simp
      | succ i ih => rw [hstep, ih, Fin.val_succ, Fin.val_castSucc, pow_succ]; ring
    have nz : v 0 ≠ 0 := by
      intro h
      apply hv
      funext i
      rw [eq i,h,mul_zero]; rfl
    rw [eq (Fin.last n), Fin.val_last, ← mul_assoc, ← pow_succ'] at hlast
    exact mul_right_cancel₀ nz hlast.symm
  · intro h
    refine ⟨fun i => z^i.val,fun e => ?_,fun i => ?_,?_⟩
    · simpa using congrFun e 0
    · exact pow_succ' z i.val
    · simp [← pow_succ',h]

open Matrix SimpleGraph
open Unitary
theorem walks {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) :
    (∑ v, (Fintype.card {p : G.Walk v v | p.length = k} : ℝ)) =
      ∑ i, (G.isHermitian_adjMatrix ℝ).eigenvalues i ^ k := by
  have e : (∑ v, (Fintype.card {p : G.Walk v v | p.length = k} : ℝ)) =
      trace (G.adjMatrix ℝ ^ k) := by
    simp [Matrix.trace, G.adjMatrix_pow_apply_eq_card_walk]
  rw [e]
  conv_lhs => rw [(G.isHermitian_adjMatrix ℝ).spectral_theorem, ← map_pow,
    conjStarAlgAut_apply, Matrix.trace_mul_cycle]
  simp [diagonal_pow, trace_diagonal]

end
end Arche.Lessons.Astra.ClaimsSpectral1.Shift

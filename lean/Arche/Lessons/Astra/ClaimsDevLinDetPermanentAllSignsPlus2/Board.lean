import Arche.Lessons.Astra.ClaimsDevLinDetPermanentAllSignsPlus2.Tilings

namespace Arche.Lessons.Astra.ClaimsDevLinDetPermanentAllSignsPlus2.Board

open Tilings Matrix

/-- Coordinates are (column, row). -/
noncomputable def K : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun b w =>
  if Adj (black b) (white w) then
    if (black b).2 = (white w).2 then 1 else Complex.I
  else 0

/-- The two lists exhaust the board by colour. A matching pairs every
black square to a distinct white neighbour and hence covers the board. -/
theorem certificate :
    Function.Injective black ∧ Function.Injective white ∧
    (∀ p : Fin 3 × Fin 3, (∃ i, black i = p) ↔
      p ≠ (1, 1) ∧ (p.1.val + p.2.val) % 2 = 0) ∧
    (∀ p : Fin 3 × Fin 3, (∃ i, white i = p) ↔
      p ≠ (1, 1) ∧ (p.1.val + p.2.val) % 2 = 1) ∧
    Fintype.card {σ : Equiv.Perm (Fin 4) // Matching σ} = 2 ∧ K.det = 0 := by
  refine ⟨Tilings.board.1, Tilings.board.2.1, by decide, by decide, two, ?_⟩
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨![1, -Complex.I, 1, -Complex.I], ?_, ?_⟩
  · intro h
    simpa using congrFun h 0
  · funext i
    fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_succ, K, black, white,
      Adj, Nat.dist, Matrix.cons_val]

end Arche.Lessons.Astra.ClaimsDevLinDetPermanentAllSignsPlus2.Board

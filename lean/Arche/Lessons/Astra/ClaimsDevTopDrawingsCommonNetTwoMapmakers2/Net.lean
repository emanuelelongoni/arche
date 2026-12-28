import Arche.Lessons.Astra.ClaimsDevTopDrawingsCommonNetTwoMapmakers2.Cuts
import Arche.Lessons.Singular.CellChains
namespace Arche.Lessons.Astra.ClaimsDevTopDrawingsCommonNetTwoMapmakers2.Net
noncomputable section
open Arche.Lessons.Cells.Complex (CW)
open Arche.Lessons.Singular.CellChains (partD)
open Cuts

/-- Label each cut edge by the original edge and its starting point
(the initial end, or the crossing immediately preceding that piece). -/
theorem certificate {M : Type} [TopologicalSpace M] (A B C : CW.{0,0} M)
    [∀ n, Finite (A.Cell n)] [∀ n, Finite (B.Cell n)] [∀ n, Finite (C.Cell n)]
    (ha : ∀ n, 3 ≤ n → IsEmpty (A.Cell n))
    (hc : ∀ n, 3 ≤ n → IsEmpty (C.Cell n))
    (va : Nat.card (A.Cell 0) = 4) (ea : Nat.card (A.Cell 1) = 6)
    (fa : Nat.card (A.Cell 2) = 4)
    (vb : Nat.card (B.Cell 0) = 8) (eb : Nat.card (B.Cell 1) = 12)
    {X : Type} [Finite X] (hx : Nat.card X = 10)
    (a : X → A.Cell 1) (b : X → B.Cell 1)
    (vertices : C.Cell 0 ≃ ((A.Cell 0 ⊕ B.Cell 0) ⊕ X))
    (edges : C.Cell 1 ≃ (Pieces a ⊕ Pieces b)) :
    Nat.card (C.Cell 0) = 22 ∧ Nat.card (C.Cell 1) = 38 ∧ Nat.card (C.Cell 2) = 18 := by
  have v := Nat.card_congr vertices
  have e := Nat.card_congr edges
  rw [Nat.card_sum, Nat.card_sum, va, vb, hx] at v
  rw [Nat.card_sum, count, count, ea, eb, hx] at e
  have h := (partD (F := ℚ) A 3 ha).2.trans (partD (F := ℚ) C 3 hc).2.symm
  norm_num [Finset.sum_range_succ, va, ea, fa, v, e] at h
  exact ⟨v,e,by omega⟩
end
end Arche.Lessons.Astra.ClaimsDevTopDrawingsCommonNetTwoMapmakers2.Net

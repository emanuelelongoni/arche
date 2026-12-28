import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevTopDrawingsCommonNetTwoMapmakers2.Cuts
open MeasureTheory Set Real Filter Topology
noncomputable section

def Pieces {X E : Type} (f : X → E) := Σ e : E, Option {x // f x = e}

theorem count {X E : Type} [Finite X] [Finite E] (f : X → E) :
    Nat.card (Pieces f) = Nat.card E + Nat.card X := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite E
  classical
  have h := Fintype.card_congr (Equiv.sigmaFiberEquiv f)
  rw [Fintype.card_sigma] at h
  simp [Pieces, Nat.card_eq_fintype_card, Fintype.card_sigma, Finset.sum_add_distrib, h, add_comm]
instance {X E : Type} [Finite X] [Finite E] (f : X → E) : Finite (Pieces f) := by
  unfold Pieces
  infer_instance

end
end Arche.Lessons.Astra.ClaimsDevTopDrawingsCommonNetTwoMapmakers2.Cuts

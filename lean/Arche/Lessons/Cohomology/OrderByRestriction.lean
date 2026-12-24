import Mathlib
import Arche.Lessons.Cohomology.Complex

import Arche.Lessons.Cohomology.Order
import Arche.Lessons.Cohomology.Corestriction

namespace Arche.Lessons.Cohomology.OrderByRestriction
open Arche.Lessons.Cohomology.Complex Fin
noncomputable section
variable {G A : Type*} [Group G] [AddCommGroup A] [DistribMulAction G A] {n : ℕ}

open Arche.Lessons.Cohomology.Order Arche.Lessons.Cohomology.Corestriction
open Arche.Lessons.Cohomology.Shapiro
open scoped Classical
variable [Fintype G]

/-- grp.cohomology.order.proof-by-restriction -/
theorem byRestriction : killed G A n := by
  intro F h z
  let H : Subgroup G := ⊥
  have index : Fintype.card (G ⧸ H) = Fintype.card G := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact Subgroup.index_bot
  -- In D for the trivial subgroup restriction just forgets equivariance.
  obtain ⟨J,b⟩ := trivial F z
  have t : equivH H J := by
    intro a v
    have e : a = 1 := Subtype.ext (show a.val = 1 from a.property)
    simp [e, Function.comp_def]
  have j := acts H t
  have q : d (cor H J) = Fintype.card G • F := by
    rw [(corestriction (A := A) (n := n+1) H).2.2.1, b,
      (corestriction (A := A) (n := n+2) H).2.2.2 F h, index]
  exact ⟨⟨_,j,q⟩, divide F _ j q⟩


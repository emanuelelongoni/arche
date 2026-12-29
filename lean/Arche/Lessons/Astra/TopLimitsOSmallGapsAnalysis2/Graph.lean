import Arche.Lessons.Astra.TopLimitsOSmallGapsAnalysis2.Counts
import Arche.Lessons.Astra.CombWalksOSmallGapsAnalysis1.OddPartner

namespace Arche.Lessons.Astra.TopLimitsOSmallGapsAnalysis2.Graph
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.TopLimitsOSmallGapsAnalysis2.Shared
open scoped Classical
open Arche.Lessons.Astra.TopLimitsOSmallGapsAnalysis2.Counts
open Arche.Lessons.Astra.CombWalksOSmallGapsAnalysis1.OddPartner

/-! A label is an ordered pair, oriented from the lower to the higher
vertex only for counting. The walk can traverse it in either direction. -/

variable {V : Type} [Fintype V] (R : V → V → Prop)

abbrev Label := {e : V × V // R e.1 e.2}
def tail (e : Label R) := e.val.1
def head (e : Label R) := e.val.2

lemma leftCount (v : V) :
    num (fun e : Label R => v = tail R e) = num (fun w => R v w) := by
  apply Fintype.card_congr
  exact {
    toFun := fun e => ⟨e.val.val.2, (congrArg (fun u => R u e.val.val.2) e.2).mpr e.val.2⟩
    invFun := fun w => ⟨⟨(v,w.val),w.2⟩,rfl⟩
    left_inv := fun e => Subtype.ext (Subtype.ext (Prod.ext e.2 rfl))
    right_inv := fun _ => rfl }

lemma rightCount (v : V) :
    num (fun e : Label R => v = head R e) = num (fun w => R w v) := by
  apply Fintype.card_congr
  exact {
    toFun := fun e => ⟨e.val.val.1, (congrArg (fun u => R e.val.val.1 u) e.2).mpr e.val.2⟩
    invFun := fun w => ⟨⟨(w.val,v),w.2⟩,rfl⟩
    left_inv := fun e => Subtype.ext (Subtype.ext (Prod.ext rfl e.2))
    right_inv := fun _ => rfl }

theorem degree_eq (ne : ∀ e : Label R, tail R e ≠ head R e) (v : V) :
    degreeOf (tail R) (head R) v = num (fun w => R v w) + num (fun w => R w v) := by
  rw [← leftCount, ← rightCount, ← num_split (h := fun e h k => ne e (h.symm.trans k)), num_sum]
  change (∑ e : Label R, if v = tail R e ∨ v = head R e then 1 else 0) = _
  apply Finset.sum_congr rfl
  intro e _
  split_ifs <;> rfl

/-- Apply the cited odd-partner theorem to this labelled graph. -/
theorem reach (ne : ∀ e : Label R, tail R e ≠ head R e) (s t : V)
    (odd : ∀ v, Odd (num (fun w => R v w) + num (fun w => R w v)) ↔ v = s ∨ v = t) :
    Nonempty ((adjacency (tail R) (head R) ne).Walk s t) := by
  have eq (v : V) : Odd (degreeOf (tail R) (head R) v) ↔ v = s ∨ v = t := by
    rw [degree_eq R ne, odd]
  obtain ⟨v,hv,h,⟨p⟩⟩ := oddPartner _ _ ne s ((eq s).mpr (.inl rfl))
  have vt := ((eq v).mp h).resolve_left hv
  subst v
  exact ⟨p.val⟩

omit [Fintype V] in
lemma orientation (ne : ∀ e : Label R, tail R e ≠ head R e) {v w : V}
    (h : (adjacency (tail R) (head R) ne).Adj v w) : R v w ∨ R w v := by
  rcases h with ⟨e, ⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact .inl e.2
  · exact .inr e.2
end
end Arche.Lessons.Astra.TopLimitsOSmallGapsAnalysis2.Graph

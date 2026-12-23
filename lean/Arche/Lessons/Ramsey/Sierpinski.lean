import Mathlib

namespace Arche.Lessons.Ramsey.Sierpinski

open Set
open scoped Classical

noncomputable def colour (x y : ℝ) : Bool :=
  decide (WellOrderingRel (min x y) (max x y))

lemma red {x y : ℝ} (h : x < y) : colour x y = true ↔ WellOrderingRel x y := by
  simp [colour,min_eq_left h.le,max_eq_right h.le]

lemma blue {x y : ℝ} (h : x < y) (hc : colour x y = false) : WellOrderingRel y x := by
  rcases trichotomous_of WellOrderingRel x y with a|a|a
  · rw [(red h).mpr a] at hc
    contradiction
  · exact (h.ne a).elim
  exact a

/-- Use the coordinate x for red, -x for blue. -/
lemma gaps (Y : Set ℝ) (u : ℝ → ℝ) (inj : Function.Injective u)
    (ord : ∀ x ∈ Y, ∀ y ∈ Y, u x < u y → WellOrderingRel x y) :
    Y.Countable := by
  have wf : WellFounded (WellOrderingRel (α := ℝ)) := WellOrderingRel.isWellOrder.wf
  let above (x : ℝ) := {y ∈ Y | u x < u y}
  have successor (x : ℝ) (h : (above x).Nonempty) :
      ∃ z ∈ above x, ∀ y ∈ above x, u z ≤ u y := by
    refine ⟨_,wf.min_mem _ h,fun y hy => le_of_not_gt fun lt => ?_⟩
    exact wf.not_lt_min _ hy (ord _ hy.1 _ (wf.min_mem _ h).1 lt)
  have label (x : Y) : ∃ q : Option ℚ,
      (∀ r, q = some r → u x < (r : ℝ)) ∧
      ∀ y ∈ above x, ∃ r : ℚ, q = some r ∧ (r : ℝ) < u y := by
    by_cases h : (above x).Nonempty
    · obtain ⟨z,hz,hmin⟩ := successor x h
      obtain ⟨r,l,g⟩ := exists_rat_btwn hz.2
      refine ⟨some r,?_,fun y hy => ⟨r,rfl,g.trans_le (hmin y hy)⟩⟩
      rintro s e
      cases e
      exact l
    exact ⟨none,by simp,fun y hy => (h ⟨y,hy⟩).elim⟩
  choose q hq using label
  have distinct (x y : Y) (lt : u x < u y) : q x ≠ q y := by
    obtain ⟨r,e,h⟩ := (hq x).2 y ⟨y.property,lt⟩
    exact fun eq => (hq y).1 r (eq.symm.trans e) |>.not_ge h.le
  apply countable_coe_iff.mp
  apply Function.Injective.countable (f := q)
  intro x y e
  apply Subtype.ext
  apply inj
  exact le_antisymm (le_of_not_gt fun l => distinct y x l e.symm)
    (le_of_not_gt fun l => distinct x y l e)

/-- comb.ramsey.false-uncountable.witness -/
theorem sierpinski :
    (∀ x y, colour x y = colour y x) ∧
    ∀ (Y : Set ℝ) (c : Bool), (∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → colour x y = c) →
      Y.Countable := by
  refine ⟨fun x y => by simp only [colour,min_comm x y,max_comm x y],?_⟩
  intro Y c mono
  cases c with
  | true =>
    exact gaps Y id Function.injective_id fun x hx y hy l =>
      (red l).mp (mono x hx y hy (ne_of_lt l))
  | false =>
    apply gaps Y (fun x => -x) neg_injective
    intro x hx y hy l
    have lt := neg_lt_neg_iff.mp l
    exact blue lt (mono y hy x hx lt.ne)

end Arche.Lessons.Ramsey.Sierpinski

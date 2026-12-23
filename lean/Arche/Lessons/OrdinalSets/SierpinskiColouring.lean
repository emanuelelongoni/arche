import Mathlib

namespace Arche.Lessons.OrdinalSets.SierpinskiColouring

open Set

-- Use f = id for red and f = negation for blue.
private theorem gaps (Y : Set ℝ) (f : ℝ → ℝ) (hf : Function.Injective f)
    (h : ∀ x ∈ Y, ∀ y ∈ Y, f x < f y → WellOrderingRel x y) :
    Y.Countable := by
  classical
  have gap (x : Y) : ∃ q : ℚ, f x < q ∧ ∀ y : Y, f x < f y → (q : ℝ) < f y := by
    let S := {y ∈ Y | f x < f y}
    by_cases hs : S.Nonempty
    · obtain ⟨z, hz, hm⟩ := (IsWellOrder.wf (r := WellOrderingRel)).has_min S hs
      obtain ⟨q, hq, hqz⟩ := exists_rat_btwn hz.2
      refine ⟨q, hq, fun y hy => hqz.trans_le (le_of_not_gt fun hyz => ?_)⟩
      exact hm y ⟨y.property, hy⟩ (h y y.property z hz.1 hyz)
    · obtain ⟨q, hq, -⟩ := exists_rat_btwn (show f x < f x + 1 by linarith)
      exact ⟨q, hq, fun y hy => (hs ⟨y, y.property, hy⟩).elim⟩
  choose q hq sep using gap
  have strict (x y : Y) (hxy : f x < f y) : q x < q y := by
    exact_mod_cast (sep x y hxy).trans (hq y)
  apply countable_coe_iff.mp
  apply Function.Injective.countable (f := q)
  intro x y he
  rcases lt_trichotomy (f x) (f y) with l | e | g
  · exact ((strict x y l).ne he).elim
  · exact Subtype.ext (hf e)
  · exact ((strict y x g).ne he.symm).elim

/-- logic.sets.sierpinski-colouring.proof. Represent each pair in increasing order. -/
theorem colouring : ∃ c : ℝ → ℝ → Bool, ∀ Y : Set ℝ, ∀ b,
    (∀ x ∈ Y, ∀ y ∈ Y, x < y → c x y = b) → Y.Countable := by
  classical
  refine ⟨fun x y => decide (WellOrderingRel x y), ?_⟩
  intro Y b hb
  cases b
  · refine gaps Y (fun x => -x) neg_injective ?_
    intro x hx y hy hxy
    have l := neg_lt_neg_iff.mp hxy
    have hn : ¬ WellOrderingRel y x := by simpa using hb y hy x hx l
    exact (trichotomous_of WellOrderingRel y x).resolve_left hn |>.resolve_left l.ne
  · refine gaps Y id Function.injective_id ?_
    intro x hx y hy hxy
    simpa using hb x hx y hy hxy

end Arche.Lessons.OrdinalSets.SierpinskiColouring

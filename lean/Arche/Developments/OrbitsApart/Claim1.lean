import Arche.Lessons.First.W4Topology.RationalShifts
import Mathlib.Analysis.Real.Cardinality

set_option autoImplicit false

open Set Topology

namespace Arche.Developments.OrbitsApart.Claim1

/-!
Certificate for the claim `m1` of `dev.top.built.orbit-space.when-orbits-stay-apart`, stated in the
opening.

`RationalShifts.Y` is the set of the classes of real numbers whose difference is rational, with the
quotient topology, and `RationalShifts.q` sends each number to its class.
-/

open Arche.Lessons.First.W4Topology.RationalShifts

/-- If the classes could be listed, then all real numbers could be. -/
theorem uncountable_classes : Uncountable Y := by
  rw [← not_countable_iff]
  intro h
  have hs : Function.Surjective fun p : Y × ℚ => p.1.out + (p.2 : ℝ) := by
    intro x
    obtain ⟨r, hr⟩ := (q_eq_iff_shift (q x).out x).1 (Quotient.out_eq (q x)).symm
    exact ⟨(q x, r), hr.symm⟩
  have : Countable ℝ := hs.countable
  exact Cardinal.not_countable_real (Set.to_countable _)

/-- The claim `m1`. -/
theorem certificate :
    -- two numbers have the same class exactly if their difference is rational
    (∀ x x' : ℝ, q x = q x' ↔ ∃ r : ℚ, x - x' = r) ∧
    -- a set of classes is open exactly if the numbers in these classes form an open set
    (∀ V : Set Y, IsOpen V ↔ IsOpen {x : ℝ | q x ∈ V}) ∧
    -- each class can be listed
    (∀ y : Y, {x : ℝ | q x = y}.Countable) ∧
    -- the set of classes is uncountable
    Uncountable Y ∧
    -- the only open sets are the empty set and the whole, and these two are different
    (∀ V : Set Y, IsOpen V ↔ V = ∅ ∨ V = univ) ∧ (∅ : Set Y) ≠ univ := by
  refine ⟨q_eq_iff, fun V => Iff.rfl, fun y => ?_, uncountable_classes, isOpen_iff,
    (empty_ne_univ : (∅ : Set Y) ≠ univ)⟩
  obtain ⟨x, rfl⟩ := isQuotientMap_q.surjective y
  refine (countable_range fun r : ℚ => x + (r : ℝ)).mono fun z hz => ?_
  obtain ⟨r, hr⟩ := (q_eq_iff_shift x z).1 hz
  exact ⟨r, hr.symm⟩

end Arche.Developments.OrbitsApart.Claim1

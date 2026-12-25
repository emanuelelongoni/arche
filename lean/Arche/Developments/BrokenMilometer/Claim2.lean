import Arche.Developments.BrokenMilometer.Basic

set_option autoImplicit false

namespace Arche.Developments.BrokenMilometer.Claim2

open Set
open Arche.Lessons.RiemannIntegral Arche.Lessons.RiemannIntegral.Defs
open Arche.Developments.BrokenMilometer.Basic

/-!
Certificate for the claim `m2` of `dev.ana.integral.fundamental-one.broken-milometer`, stated
in the section "Too little and too much" (two cuttings).

`Defs.Partition a b` is the type of cuttings of `[a, b]`, `cuts p` the set of inner cutting
points of `p`. The function is bounded, as in the definition of the integral.
-/

/-- The claim `m2`. -/
theorem certificate (f : ℝ → ℝ) (a b : ℝ) (e : a < b) (B : Bounded f a b) :
    -- every finite set of points between `a` and `b` gives a cutting, and the points decide the sums
    ((∀ S : Finset ℝ, (∀ x ∈ S, a < x ∧ x < b) → ∃ p : Defs.Partition a b, cuts p = S) ∧
      ∀ p q : Defs.Partition a b, cuts p = cuts q → lower f p = lower f q ∧ upper f p = upper f q) ∧
    -- one more point: the lower sum does not fall and the upper sum does not rise
    (∀ (p q : Defs.Partition a b) (d : ℝ), cuts q = insert d (cuts p) →
      lower f p ≤ lower f q ∧ upper f q ≤ upper f p) ∧
    -- cutting at all points of both cuttings: the chain of the text
    (∀ p q : Defs.Partition a b, ∃ r : Defs.Partition a b, cuts r = cuts p ∪ cuts q ∧
      lower f p ≤ lower f r ∧ lower f r ≤ upper f r ∧ upper f r ≤ upper f q) ∧
    -- so every lower sum is at most every upper sum
    (∀ p q : Defs.Partition a b, lower f p ≤ upper f q) ∧
    -- if the sums come as close as we like, exactly one number lies between all of them
    ((∀ ε : ℝ, 0 < ε → ∃ p : Defs.Partition a b, upper f p - lower f p < ε) →
      ∃! c : ℝ, ∀ p q : Defs.Partition a b, lower f p ≤ c ∧ c ≤ upper f q) := by
  have chain : ∀ p q : Defs.Partition a b, ∃ r : Defs.Partition a b, cuts r = cuts p ∪ cuts q ∧
      lower f p ≤ lower f r ∧ lower f r ≤ upper f r ∧ upper f r ≤ upper f q := by
    intro p q
    obtain ⟨r, hr⟩ := exists_cuts e (cuts p ∪ cuts q) fun x hx =>
      (Finset.mem_union.1 hx).elim (cuts_mem p x) (cuts_mem q x)
    refine ⟨r, hr, (refines_of_subset p r ?_ f B).1, (cellBounds B r).2.1,
      (refines_of_subset q r ?_ f B).2⟩ <;> rw [hr]
    · exact Finset.subset_union_left
    · exact Finset.subset_union_right
  refine ⟨⟨fun S => exists_cuts e S, fun p q => sums_eq B p q⟩, fun p q d h =>
    refines_of_subset p q (by rw [h]; exact Finset.subset_insert _ _) f B, chain, ?_, fun h => ?_⟩
  · intro p q
    obtain ⟨r, -, A, C, D⟩ := chain p q
    exact A.trans (C.trans D)
  · refine ⟨integral f a b, fun p q => ⟨(enclosure B p).1, (enclosure B q).2⟩, fun c hc => ?_⟩
    exact (Integrable.unique ⟨B, h⟩ fun p => hc p p).symm

end Arche.Developments.BrokenMilometer.Claim2

import Arche.Lessons.Nonstandard.Internal

open Filter
open Arche.Lessons.Nonstandard.Shared
namespace Arche.Lessons.Nonstandard.FalseTransfer
noncomputable section

variable {U : Ultrafilter ℕ}

/-- The set `E` of the infinitesimals. -/
def infinitesimals (U : Ultrafilter ℕ) : Set (Hyper U) := {x | Infinitesimal x}

/-- `E` contains a positive number `1/ω`. -/
lemma exists_pos (hU : Free U) : ∃ x ∈ infinitesimals U, 0 < x := by
  obtain ⟨N, hN, hi⟩ := exists_infinite hU
  have h := lt_of_infinite hN hi
  have pos : 0 < N := h 0
  refine ⟨1 / N, fun r hr => ?_, one_div_pos.mpr pos⟩
  rw [abs_of_pos (one_div_pos.mpr pos), one_div_le pos (real_lt.mpr hr)]
  exact (h (1 / r)).le

lemma bounded_by_one : (1 : Hyper U) ∈ upperBounds (infinitesimals U) :=
  fun x hx => (le_abs_self x).trans (hx 1 one_pos)

/-- `E` has no least upper bound: twice an infinitesimal is infinitesimal, and half of a number that
is not infinitesimal is not infinitesimal. -/
theorem no_lub (hU : Free U) (s : Hyper U) : ¬ IsLUB (infinitesimals U) s := by
  intro hs
  obtain ⟨e, he, e0⟩ := exists_pos hU
  have s0 : 0 < s := e0.trans_le (hs.1 he)
  by_cases h : Infinitesimal s
  · -- `2s ∈ E` and `2s > s`
    have : s + s ≤ s := hs.1 (h.add h)
    linarith
  · -- `s/2` is not infinitesimal, so it is larger than every infinitesimal
    have h2 : ¬ Infinitesimal (s / 2) := fun h2 => h (by simpa using h2.add h2)
    simp only [Infinitesimal, not_forall, not_le] at h2
    obtain ⟨r, hr, h2⟩ := h2
    rw [abs_of_pos (half_pos s0)] at h2
    have : s ≤ s / 2 := hs.2 fun x hx => ((le_abs_self x).trans (hx r hr)).trans h2.le
    linarith

/-- The set of the finite numbers has no least upper bound `s`: if `s` is finite, `s + 1` is finite,
and if not, `s - 1` is a smaller upper bound. -/
theorem finite_no_lub (s : Hyper U) : ¬ IsLUB {x : Hyper U | IsFin x} s := by
  intro hs
  by_cases h : IsFin s
  · exact (lt_add_one s).not_ge (hs.1 (h.add (isFin_real (U := U) 1)))
  · refine (sub_one_lt s).not_ge (hs.2 fun x hx => ?_)
    have := hs.1 (show IsFin (x + 1) from IsFin.add hx (isFin_real (U := U) 1))
    linarith

/-- `logic.nonstandard.false-transfer.witness`. The set `E` of the infinitesimals is not empty and
bounded above by `1`, and it has no least upper bound; so the claim is false. The section "What is
true": internal sets do have least upper bounds, and neither `E` nor `ℕ` nor the set of the finite
numbers is internal. -/
theorem witness (hU : Free U) :
    ((infinitesimals U).Nonempty ∧ (1 : Hyper U) ∈ upperBounds (infinitesimals U) ∧
      ∀ s, ¬ IsLUB (infinitesimals U) s) ∧
    (¬ ∀ S : Set (Hyper U), S.Nonempty → BddAbove S → ∃ s, IsLUB S s) ∧
    (∀ S : Set (Hyper U), Shared.Internal S → S.Nonempty → BddAbove S → ∃ s, IsLUB S s) ∧
    ¬ Shared.Internal (infinitesimals U) ∧ ¬ Shared.Internal (stdNat : Set (Hyper U)) ∧
    ¬ Shared.Internal {x : Hyper U | IsFin x} := by
  have ne : (infinitesimals U).Nonempty := ⟨0, infinitesimal_zero⟩
  have bd : BddAbove (infinitesimals U) := ⟨1, bounded_by_one⟩
  refine ⟨⟨ne, bounded_by_one, no_lub hU⟩, fun h => ?_, fun S => Internal.lub, fun h => ?_,
    Internal.nat_not_internal hU, fun h => ?_⟩
  · obtain ⟨s, hs⟩ := h _ ne bd
    exact no_lub hU s hs
  · obtain ⟨s, hs⟩ := Internal.lub h ne bd
    exact no_lub hU s hs
  · obtain ⟨N, hN, hi⟩ := exists_infinite hU
    obtain ⟨s, hs⟩ := Internal.lub h ⟨0, isFin_real 0⟩ ⟨N, fun x ⟨r, hr⟩ =>
      ((le_abs_self x).trans hr).trans (lt_of_infinite hN hi r).le⟩
    exact finite_no_lub s hs

end
end Arche.Lessons.Nonstandard.FalseTransfer

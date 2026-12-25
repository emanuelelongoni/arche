import Arche.Developments.SixPromises.Basic
import Mathlib.Data.Set.Finite.Lattice

set_option autoImplicit false

namespace Arche.Developments.SixPromises.Claim6

/-!
Certificate for the claim `m6` of `dev.ana.line.equivalent-forms.six-promises`, stated in the section
"There and back": from Border to Cover, by creeping.
-/

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The points `x` from `a` to `b` such that finitely many of the sets cover everything from `a` to
`x`. -/
def reached (C : Set (Set K)) (a b : K) : Set K :=
  {x | x ∈ Set.Icc a b ∧ ∃ F ⊆ C, F.Finite ∧ Set.Icc a x ⊆ ⋃₀ F}

theorem cover_of_border (h : Border K) : Cover K := by
  intro a b hab C hC cov
  -- the point `a` is reached
  have ha : a ∈ reached C a b := by
    obtain ⟨U, hU, aU⟩ := cov ⟨le_rfl, hab⟩
    refine ⟨⟨le_rfl, hab⟩, {U}, Set.singleton_subset_iff.2 hU, Set.finite_singleton U, ?_⟩
    intro y hy
    rw [Set.sUnion_singleton, le_antisymm hy.2 hy.1]
    exact aU
  obtain ⟨s, hs⟩ := h _ ⟨a, ha⟩ ⟨b, fun y hy => hy.1.2⟩
  have as : a ≤ s := hs.1 ha
  have sb : s ≤ b := hs.2 fun y hy => hy.1.2
  -- one of the open sets contains `s`, and with `s` a little on both sides
  obtain ⟨U, hU, sU⟩ := cov ⟨as, sb⟩
  obtain ⟨e, he, near⟩ := hC U hU s sU
  -- a little to the left of `s`, or at `s` itself, there is a point that is reached
  obtain ⟨x, ⟨-, F, hF, fin, hx⟩, l, -⟩ := hs.exists_between (sub_lt_self s he)
  -- so each point of the interval less than `e` beyond `s` is reached, `s` included
  have go (y : K) (hy : y ∈ Set.Icc a b) (ys : y < s + e) : y ∈ reached C a b := by
    refine ⟨hy, insert U F, Set.insert_subset hU hF, fin.insert U, fun z hz => ?_⟩
    rcases le_or_gt z x with c | c
    · obtain ⟨V, hV, zV⟩ := hx ⟨hz.1, c⟩
      exact ⟨V, Set.mem_insert_of_mem U hV, zV⟩
    · exact ⟨U, Set.mem_insert U F, near z (abs_lt.2 ⟨by linarith, by linarith [hz.2]⟩)⟩
  -- nothing that is reached is above `s`, so `s = b`
  have e1 : s = b := by
    by_contra ne
    have lt : s < b := lt_of_le_of_ne sb ne
    have p : s < min b (s + e / 2) := lt_min lt (by linarith)
    exact absurd (hs.1 (go _ ⟨as.trans p.le, min_le_left _ _⟩
      ((min_le_right _ _).trans_lt (by linarith)))) (not_le.2 p)
  exact (go b ⟨hab, le_rfl⟩ (by linarith)).2

/-- The claim `m6`. -/
theorem certificate (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (h : Border K) : Cover K :=
  cover_of_border h

end Arche.Developments.SixPromises.Claim6

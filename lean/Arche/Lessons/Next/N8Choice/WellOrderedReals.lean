import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Denumerable
import Mathlib.Data.Set.Countable
import Mathlib.Tactic

/-!
# Well-ordered sets of real numbers are countable

A rational number is chosen between each element and the next one: the first in a fixed list.
-/

namespace Arche.Lessons.Next.N8Choice.WellOrderedReals

/-- `W` is well-ordered by the usual order: every non-empty subset has a least element. -/
def WellOrderedByUsual (W : Set ℝ) : Prop :=
  ∀ S : Set ℝ, S ⊆ W → S.Nonempty → ∃ m, IsLeast S m

/-- `w'` is the next element of `W` after `w`. -/
def IsNext (W : Set ℝ) (w w' : ℝ) : Prop := IsLeast {v | v ∈ W ∧ w < v} w'

/-- Step 1, first half: an element that is not the largest has a next element. -/
theorem exists_next {W : Set ℝ} (hW : WellOrderedByUsual W) {w : ℝ}
    (hw : ∃ v ∈ W, w < v) : ∃ w', IsNext W w w' := by
  obtain ⟨v, hv, hwv⟩ := hw
  exact hW _ (fun _ h => h.1) ⟨v, hv, hwv⟩

/-- Step 1, second half: for `v < w` the intervals `(v, v')` and `(w, w')` are disjoint. -/
theorem disjoint_intervals {W : Set ℝ} {v v' w w' : ℝ} (hw : w ∈ W)
    (hv' : IsNext W v v') (hvw : v < w) : Disjoint (Set.Ioo v v') (Set.Ioo w w') := by
  have h : v' ≤ w := hv'.2 ⟨hw, hvw⟩
  rw [Set.disjoint_left]
  intro t ht ht'
  exact absurd (ht.2.trans_le h) (not_lt.mpr ht'.1.le)

/-- The elements of `W` that are not the largest element. -/
def notLargest (W : Set ℝ) : Set ℝ := {w | w ∈ W ∧ ∃ v ∈ W, w < v}

/-- Step 2: the elements that are not the largest form a countable set. The map sends `w` to the
first rational number of a fixed list that lies in `(w, w')`. -/
theorem countable_not_largest {W : Set ℝ} (hW : WellOrderedByUsual W) :
    (notLargest W).Countable := by
  classical
  obtain ⟨list, hlist⟩ := exists_surjective_nat ℚ
  have hnext : ∀ w : notLargest W, ∃ w', IsNext W w w' :=
    fun w => exists_next hW w.2.2
  -- the next element is unique, so no choice is made here
  let next : notLargest W → ℝ := fun w => sInf {v | v ∈ W ∧ (w : ℝ) < v}
  have next_spec : ∀ w : notLargest W, IsNext W w (next w) := by
    intro w
    obtain ⟨w', h⟩ := hnext w
    have : next w = w' := h.csInf_eq
    rwa [this]
  have hrat : ∀ w : notLargest W, ∃ n, ((list n : ℚ) : ℝ) ∈ Set.Ioo (w : ℝ) (next w) := by
    intro w
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn (next_spec w).1.2
    obtain ⟨n, rfl⟩ := hlist q
    exact ⟨n, h1, h2⟩
  let g : notLargest W → ℚ := fun w => list (Nat.find (hrat w))
  have hg : ∀ w : notLargest W, ((g w : ℚ) : ℝ) ∈ Set.Ioo (w : ℝ) (next w) := fun w => Nat.find_spec (hrat w)
  have key : ∀ v w : notLargest W, (v : ℝ) < w → g v ≠ g w := by
    intro v w hvw h
    have hd := disjoint_intervals (w' := next w) w.2.1 (next_spec v) hvw
    exact Set.disjoint_left.mp hd (hg v) (h ▸ hg w)
  have hinj : Function.Injective g := by
    intro v w h
    rcases lt_trichotomy (v : ℝ) w with hlt | heq | hgt
    · exact absurd h (key v w hlt)
    · exact Subtype.ext heq
    · exact absurd h.symm (key w v hgt)
  exact Set.countable_coe_iff.mp hinj.countable

/-- **set.choice.well-ordered-reals.proof**: a set of real numbers that is well-ordered by the
usual order is countable. -/
theorem countable_of_wellOrdered (W : Set ℝ) (hW : WellOrderedByUsual W) : W.Countable := by
  have h0 := countable_not_largest hW
  -- one more element does not matter
  by_cases hmax : ∃ m, IsGreatest W m
  · obtain ⟨m, hm⟩ := hmax
    refine (h0.insert m).mono fun w hw => ?_
    rcases (hm.2 hw).eq_or_lt with h | h
    · exact Or.inl h
    · exact Or.inr ⟨hw, m, hm.1, h⟩
  · refine h0.mono fun w hw => ?_
    by_contra hcon
    exact hmax ⟨w, hw, fun v hv => not_lt.mp fun h => hcon ⟨hw, v, hv, h⟩⟩

/-- The same statement for Mathlib's predicate `Set.IsWF`, for use in other files. -/
theorem countable_of_isWF {W : Set ℝ} (hW : W.IsWF) : W.Countable :=
  countable_of_wellOrdered W fun _ hS hne =>
    ⟨(hW.mono hS).min hne, (hW.mono hS).min_mem hne, fun _ hx => (hW.mono hS).min_le hne hx⟩

end Arche.Lessons.Next.N8Choice.WellOrderedReals

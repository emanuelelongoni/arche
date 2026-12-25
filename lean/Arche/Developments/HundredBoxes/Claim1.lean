import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.GroupTheory.Perm.Cycle.Factors

set_option autoImplicit false

namespace Arche.Developments.HundredBoxes.Claim1

/-!
Certificate for the claim `m1` of
`dev.grp.permutations.average-number-of-cycles.hundred-boxes`, stated in the section "Let the boxes
lead you".

Persons, boxes and names are the elements of one finite set `X`. The arrangement is a permutation
`s` of `X`: box `x` contains the name `s x`. The boxes that a person opens are numbered from 0, so
the box with the number `i` is the `(i + 1)`-th box.
-/

open Equiv Finset Function

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The cycle of `s` through `x`: all points that lie on one cycle with `x`. For a fixed point it
is `{x}`. -/
def cyc (s : Perm X) (x : X) : Finset X := {y | s.SameCycle x y}

/-- The set of all cycles of `s`, each as the set of its points, fixed points included. -/
def cycles (s : Perm X) : Finset (Finset X) := univ.image (cyc s)

/-- The boxes that person `p` opens with the plan: first the box `p`, then always the box whose
number has just been found. -/
def opened {X : Type*} (s : Perm X) (p : X) : ℕ → X
  | 0 => p
  | i + 1 => s (opened s p i)

/-- Person `p` finds the own name in one of the first `m` boxes that `p` opens. -/
def FindsWithin {X : Type*} (s : Perm X) (m : ℕ) (p : X) : Prop := ∃ i < m, s (opened s p i) = p

/-- The boxes are obtained by applying `s` again and again. -/
theorem opened_eq {X : Type*} (s : Perm X) (p : X) (i : ℕ) : opened s p i = s^[i] p := by
  induction i with
  | zero => rfl
  | succ i ih => rw [opened, ih, iterate_succ_apply']

omit [DecidableEq X] in
/-- The first return to `x` takes a positive number of steps. -/
theorem period_pos (s : Perm X) (x : X) : 0 < minimalPeriod s x :=
  minimalPeriod_pos_of_mem_periodicPts (s.injective.mem_periodicPts x)

/-- The length of the cycle through `x` is the number of steps until the first return to `x`. -/
theorem card_cyc (s : Perm X) (x : X) : #(cyc s x) = minimalPeriod s x := by
  have h : cyc s x = (range (minimalPeriod s x)).image fun i => s^[i] x := by
    ext y
    simp only [cyc, mem_filter, mem_univ, true_and, mem_image, mem_range]
    constructor
    · intro h
      obtain ⟨i, rfl⟩ := h.exists_nat_pow_eq
      exact ⟨i % minimalPeriod s x, Nat.mod_lt _ (period_pos s x), by
        rw [iterate_mod_minimalPeriod_eq, Perm.coe_pow]⟩
    · rintro ⟨i, _, rfl⟩
      exact ⟨i, by rw [zpow_natCast, Perm.coe_pow]⟩
  rw [h, card_image_of_injOn, card_range]
  intro i hi j hj e
  exact (iterate_eq_iterate_iff_of_lt_minimalPeriod (mem_range.1 hi) (mem_range.1 hj)).1 e

/-- Person `p` finds the name within `m` boxes exactly when the cycle through `p` is not longer than
`m`. -/
theorem finds_iff (s : Perm X) (m : ℕ) (p : X) : FindsWithin s m p ↔ #(cyc s p) ≤ m := by
  rw [card_cyc]
  constructor
  · rintro ⟨i, hi, h⟩
    rw [opened_eq, ← iterate_succ_apply' s] at h
    exact (IsPeriodicPt.minimalPeriod_le (Nat.succ_pos i) h).trans hi
  · intro h
    have hp := period_pos s p
    refine ⟨minimalPeriod s p - 1, by omega, ?_⟩
    rw [opened_eq, ← iterate_succ_apply' s, Nat.succ_eq_add_one, Nat.sub_add_cancel hp]
    exact iterate_minimalPeriod

/-- The claim `m1`. -/
theorem certificate (s : Perm X) :
    -- let `l` be the length of the cycle through `p`; the `l`-th box contains the name `p`, and no
    -- box that is opened before does
    (∀ p : X, ∃ i, i + 1 = #(cyc s p) ∧ s (opened s p i) = p ∧
      ∀ j < i, s (opened s p j) ≠ p) ∧
    -- the length is 1 exactly when `p` is fixed
    (∀ p : X, #(cyc s p) = 1 ↔ s p = p) ∧
    -- all find their names within `m` boxes exactly when no cycle is longer than `m`
    (∀ m : ℕ, (∀ p, FindsWithin s m p) ↔ ∀ C ∈ cycles s, #C ≤ m) := by
  refine ⟨fun p => ?_, fun p => ?_, fun m => ?_⟩
  · have hp : 0 < #(cyc s p) := card_cyc s p ▸ period_pos s p
    obtain ⟨i, hi, h⟩ := (finds_iff s _ p).2 le_rfl
    have least : ∀ j, s (opened s p j) = p → #(cyc s p) ≤ j + 1 := fun j hj =>
      (finds_iff s _ p).1 ⟨j, j.lt_succ_self, hj⟩
    have := least i h
    exact ⟨i, by omega, h, fun j hj e => by have := least j e; omega⟩
  · rw [card_cyc, minimalPeriod_eq_one_iff_isFixedPt, IsFixedPt]
  · simp only [finds_iff, cycles, mem_image, mem_univ, true_and, forall_exists_index,
      forall_apply_eq_imp_iff]

end Arche.Developments.HundredBoxes.Claim1

import Arche.Lessons.Permutations.CycleOfAPoint

set_option autoImplicit false

namespace Arche.Developments.HundredBoxes.Claim2

/-!
Certificate for the claim `m2` of
`dev.grp.permutations.average-number-of-cycles.hundred-boxes`, stated in the section "The cycle of one
person".

Persons, boxes and names are the elements of one finite set `X` with `2m` elements. The arrangement
is a permutation `s` of `X`: box `x` contains the name `s x`.
-/

open Equiv Finset Function Arche.Lessons.Permutations

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The cycle of `s` through `x`: all points that lie on one cycle with `x`. For a fixed point it
is `{x}`. -/
def cyc (s : Perm X) (x : X) : Finset X := {y | s.SameCycle x y}

/-- The set of all cycles of `s`, each as the set of its points, fixed points included. -/
def cycles (s : Perm X) : Finset (Finset X) := univ.image (cyc s)

/-- The boxes that person `p` opens with the plan: first the box `p`, then always the box whose
number has just been found. The box with the number `i` is the `(i + 1)`-th box. -/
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

theorem mem_cyc (s : Perm X) (x y : X) : y ∈ cyc s x ↔ s.SameCycle x y := by simp [cyc]

theorem cyc_eq_iff (s : Perm X) (x y : X) : cyc s x = cyc s y ↔ s.SameCycle x y := by
  constructor
  · intro h
    rw [← mem_cyc, h, mem_cyc]
  · intro h
    ext z
    rw [mem_cyc, mem_cyc]
    exact ⟨h.symm.trans, h.trans⟩

/-- The length of the cycle through `x` is the number of steps until the first return to `x`. -/
theorem card_cyc (s : Perm X) (x : X) : #(cyc s x) = minimalPeriod s x := by
  have hp : 0 < minimalPeriod s x :=
    minimalPeriod_pos_of_mem_periodicPts (s.injective.mem_periodicPts x)
  have h : cyc s x = (range (minimalPeriod s x)).image fun i => s^[i] x := by
    ext y
    simp only [mem_cyc, mem_image, mem_range]
    constructor
    · intro h
      obtain ⟨i, rfl⟩ := h.exists_nat_pow_eq
      exact ⟨i % minimalPeriod s x, Nat.mod_lt _ hp, by
        rw [iterate_mod_minimalPeriod_eq, Perm.coe_pow]⟩
    · rintro ⟨i, _, rfl⟩
      exact ⟨i, by rw [zpow_natCast, Perm.coe_pow]⟩
  rw [h, card_image_of_injOn, card_range]
  intro i hi j hj e
  exact (iterate_eq_iterate_iff_of_lt_minimalPeriod (mem_range.1 hi) (mem_range.1 hj)).1 e

theorem cyc_pos (s : Perm X) (x : X) : 0 < #(cyc s x) :=
  card_pos.2 ⟨x, (mem_cyc _ _ _).2 (Perm.SameCycle.refl _ _)⟩

/-- All lengths of the cycle of one point `x` are equally frequent. -/
theorem uniform (x : X) {k : ℕ} (hk : 1 ≤ k) (hle : k ≤ Fintype.card X) :
    #{s : Perm X | #(cyc s x) = k} = (Fintype.card X - 1).factorial := by
  simp only [card_cyc]
  exact CycleOfAPoint.uniformLength x hk hle

/-- Two cycles that together have more points than there are are one and the same. -/
theorem same (s : Perm X) {x y : X} (h : Fintype.card X < #(cyc s x) + #(cyc s y)) :
    s.SameCycle x y := by
  by_contra hne
  have hd : Disjoint (cyc s x) (cyc s y) := by
    rw [Finset.disjoint_left]
    intro z hx hy
    exact hne (((mem_cyc _ _ _).1 hx).trans ((mem_cyc _ _ _).1 hy).symm)
  have := card_le_univ (cyc s x ∪ cyc s y)
  rw [card_union_of_disjoint hd] at this
  omega

/-- Person `p` finds the name within `m` boxes exactly when the cycle through `p` is not longer than
`m`. -/
theorem finds_iff (s : Perm X) (m : ℕ) (p : X) : FindsWithin s m p ↔ #(cyc s p) ≤ m := by
  have hp := cyc_pos s p
  rw [card_cyc] at hp ⊢
  constructor
  · rintro ⟨i, hi, h⟩
    rw [opened_eq, ← iterate_succ_apply' s] at h
    exact (IsPeriodicPt.minimalPeriod_le (Nat.succ_pos i) h).trans hi
  · intro h
    refine ⟨minimalPeriod s p - 1, by omega, ?_⟩
    rw [opened_eq, ← iterate_succ_apply' s, Nat.succ_eq_add_one, Nat.sub_add_cancel hp]
    exact iterate_minimalPeriod

open Classical in
/-- The claim `m2`. -/
theorem certificate (m : ℕ) (hm : 1 ≤ m) (hX : Fintype.card X = 2 * m) :
    -- each person succeeds in exactly one half of the `(2m)!` arrangements
    Fintype.card (Perm X) = (2 * m).factorial ∧
    (∀ p : X, 2 * #{s : Perm X | FindsWithin s m p} = (2 * m).factorial) ∧
    -- if anybody fails, then more than `m` persons fail, and they all lie on one cycle
    (∀ s : Perm X, (∃ p, ¬ FindsWithin s m p) →
      m < #{p | ¬ FindsWithin s m p} ∧
      ∃ C ∈ cycles s, ∀ p, ¬ FindsWithin s m p → p ∈ C) := by
  refine ⟨by rw [Fintype.card_perm, hX], fun p => ?_, fun s ⟨p, hp⟩ => ?_⟩
  · have h : ({s : Perm X | FindsWithin s m p} : Finset (Perm X)) =
        (Icc 1 m).biUnion fun k => {s : Perm X | #(cyc s p) = k} := by
      ext s
      have := cyc_pos s p
      simp only [finds_iff, mem_filter, mem_univ, true_and, mem_biUnion, mem_Icc]
      exact ⟨fun h => ⟨_, ⟨this, h⟩, rfl⟩, fun ⟨k, h, e⟩ => e ▸ h.2⟩
    rw [h, card_biUnion]
    · rw [sum_congr rfl fun k hk => uniform p (mem_Icc.1 hk).1
        ((mem_Icc.1 hk).2.trans (by omega)), sum_const, Nat.card_Icc, smul_eq_mul,
        Nat.add_sub_cancel, ← mul_assoc, hX, Nat.mul_factorial_pred (by omega)]
    · intro k _ l _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro s h1 h2
      exact hne ((mem_filter.1 h1).2.symm.trans (mem_filter.1 h2).2)
  · simp only [finds_iff, not_le] at hp ⊢
    refine ⟨hp.trans_le (card_le_card fun q hq => ?_), cyc s p, mem_image_of_mem _ (mem_univ p),
      fun q hq => (mem_cyc _ _ _).2 (same s (by omega))⟩
    rw [mem_filter, ← (cyc_eq_iff _ _ _).2 ((mem_cyc _ _ _).1 hq)]
    exact ⟨mem_univ _, hp⟩

end Arche.Developments.HundredBoxes.Claim2

import Arche.Lessons.Permutations.AverageNumberOfCycles
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.Tactic
import TauCeti.GroupTheory.Perm.SwapFactors

set_option autoImplicit false

namespace Arche.Drills.Items.HundredBoxes

/-!
Certificates for the drills of
`library/drills/dev.grp.permutations.average-number-of-cycles.hundred-boxes.yaml`.

An arrangement of numbers in boxes is the permutation `σ` that sends each box to the number in it.
The points, persons and boxes `1, …, n` of a drill are the elements `0, …, n - 1` of `Fin n` here, so
every number in a cycle is one smaller than in the drill. `[a, b, c].formPerm` is the cycle that
sends `a` to `b`, `b` to `c` and `c` to `a`. A fixed point is a cycle with one point.
-/

open Equiv Equiv.Perm Finset TauCeti
open scoped Nat

/-! ### Cycles as sets of points -/

section Cycles

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The cycle of `σ` through `p`, as the set of its points. -/
def cyc (σ : Perm X) (p : X) : Finset X := {q | σ.SameCycle p q}

/-- All cycles of `σ`, fixed points included. -/
def cycles (σ : Perm X) : Finset (Finset X) := univ.image (cyc σ)

/-- The number of cycles of `σ` with `k` points. -/
def numCycles (σ : Perm X) (k : ℕ) : ℕ := #{C ∈ cycles σ | #C = k}

/-- `σ` has at least one cycle with `k` points. -/
abbrev HasCycle (σ : Perm X) (k : ℕ) : Prop := ∃ C ∈ cycles σ, #C = k

theorem mem_cyc {σ : Perm X} {p q : X} : q ∈ cyc σ p ↔ σ.SameCycle p q := by simp [cyc]

theorem cyc_eq_iff {σ : Perm X} {p q : X} : cyc σ q = cyc σ p ↔ σ.SameCycle p q := by
  constructor
  · intro h
    rw [← mem_cyc, ← h, mem_cyc]
  · intro h
    ext x
    rw [mem_cyc, mem_cyc]
    exact ⟨h.trans, h.symm.trans⟩

/-- The number of points of the cycle through `p` is the number of steps until `p` returns. -/
theorem card_cyc (σ : Perm X) (p : X) : #(cyc σ p) = Function.minimalPeriod σ p := by
  rw [← ncard_setOf_sameCycle, ← Set.ncard_coe_finset]
  congr 1
  ext q
  simp [cyc]

/-- Two different cycles have no point in common, so together they have at most all points. -/
theorem card_add_card_le {σ : Perm X} {C D : Finset X} (hC : C ∈ cycles σ) (hD : D ∈ cycles σ)
    (h : C ≠ D) : #C + #D ≤ Fintype.card X := by
  obtain ⟨p, -, rfl⟩ := mem_image.1 hC
  obtain ⟨q, -, rfl⟩ := mem_image.1 hD
  have hd : Disjoint (cyc σ p) (cyc σ q) := by
    rw [disjoint_left]
    intro x hp hq
    exact h (cyc_eq_iff.2 ((mem_cyc.1 hq).trans (mem_cyc.1 hp).symm))
  rw [← card_union_of_disjoint hd]
  exact card_le_univ _

/-- The points on cycles of length `k` are `k` times as many as these cycles. -/
theorem mul_numCycles (σ : Perm X) (k : ℕ) : k * numCycles σ k = #{x | #(cyc σ x) = k} := by
  have hm : ∀ x ∈ ({x | #(cyc σ x) = k} : Finset X), cyc σ x ∈ {C ∈ cycles σ | #C = k} :=
    fun x hx => mem_filter.2 ⟨mem_image_of_mem _ (mem_univ x), (mem_filter.1 hx).2⟩
  rw [card_eq_sum_card_fiberwise hm, numCycles, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun C hC => ?_
  obtain ⟨hC, hk⟩ := mem_filter.1 hC
  obtain ⟨p, -, rfl⟩ := mem_image.1 hC
  rw [← hk]
  congr 1
  ext x
  simp only [mem_filter, mem_univ, true_and, cyc_eq_iff, mem_cyc]
  exact ⟨fun h => ⟨by rw [cyc_eq_iff.2 h], h⟩, fun h => h.2⟩

/-- The cycle through a given point has each length from `1` to `n` in `(n - 1)!` permutations. -/
theorem through_a_point (a : X) {k : ℕ} (hk : 1 ≤ k) (hle : k ≤ Fintype.card X) :
    #{σ : Perm X | #(cyc σ a) = k} = (Fintype.card X - 1)! := by
  simp only [card_cyc]
  exact Arche.Lessons.Permutations.CycleOfAPoint.uniformLength a hk hle

/-- All permutations of `n` points together have `n! / k` cycles of length `k`. -/
theorem mul_total {k : ℕ} (hk : 1 ≤ k) (hle : k ≤ Fintype.card X) :
    k * ∑ σ : Perm X, numCycles σ k = (Fintype.card X)! := by
  simp only [mul_sum, mul_numCycles, card_filter]
  rw [sum_comm]
  simp only [← card_filter, through_a_point _ hk hle, sum_const, card_univ, smul_eq_mul]
  exact Nat.mul_factorial_pred (by omega)

theorem hasCycle_iff {σ : Perm X} {k : ℕ} : HasCycle σ k ↔ 1 ≤ numCycles σ k := by
  rw [numCycles, Nat.one_le_iff_ne_zero, Finset.card_ne_zero, filter_nonempty_iff]

/-- Two cycles with more than half of the points do not fit. -/
theorem numCycles_le_one {k : ℕ} (h : Fintype.card X < 2 * k) (σ : Perm X) :
    numCycles σ k ≤ 1 := by
  rw [numCycles, card_le_one]
  intro C hC D hD
  by_contra hne
  have := card_add_card_le (mem_filter.1 hC).1 (mem_filter.1 hD).1 hne
  rw [(mem_filter.1 hC).2, (mem_filter.1 hD).2] at this
  omega

/-- For `k` larger than half of `n`, exactly `n! / k` permutations have a cycle of length `k`. -/
theorem mul_card_hasCycle {k : ℕ} (h : Fintype.card X < 2 * k) (hle : k ≤ Fintype.card X) :
    k * #{σ : Perm X | HasCycle σ k} = (Fintype.card X)! := by
  rw [← mul_total (by omega) hle, card_filter]
  congr 1
  refine sum_congr rfl fun σ _ => ?_
  have h1 := numCycles_le_one h σ
  split_ifs with h2
  · have := hasCycle_iff.1 h2
    omega
  · have := mt hasCycle_iff.2 h2
    omega

/-- If some permutation has two cycles of length `k`, fewer than `n! / k` permutations have one. -/
theorem mul_card_hasCycle_lt {k : ℕ} (hk : 1 ≤ k) (hle : k ≤ Fintype.card X)
    (h : ∃ σ : Perm X, 2 ≤ numCycles σ k) :
    k * #{σ : Perm X | HasCycle σ k} < (Fintype.card X)! := by
  rw [← mul_total hk hle, card_filter]
  refine Nat.mul_lt_mul_of_pos_left (sum_lt_sum (fun σ _ => ?_) ?_) (by omega)
  · split_ifs with h2
    · exact hasCycle_iff.1 h2
    · exact Nat.zero_le _
  · obtain ⟨σ, hσ⟩ := h
    refine ⟨σ, mem_univ _, ?_⟩
    split_ifs <;> omega

/-- The number of all cycles is the number of classes of points that the library TauCeti counts. -/
theorem card_cycles (σ : Perm X) : #(cycles σ) = orbitCount σ := by
  rw [orbitCount_def, ← Nat.card_eq_finsetCard]
  refine (Nat.card_congr (Equiv.ofBijective (Quotient.lift (s := SameCycle.setoid σ)
    (fun p => (⟨cyc σ p, mem_image_of_mem _ (mem_univ p)⟩ : cycles σ))
    fun p q h => Subtype.ext (cyc_eq_iff.2 (SameCycle.symm h))) ⟨?_, ?_⟩)).symm
  · rintro ⟨p⟩ ⟨q⟩ h
    exact Quotient.sound (s := SameCycle.setoid σ)
      (cyc_eq_iff.1 (congrArg Subtype.val h)).symm
  · rintro ⟨C, hC⟩
    obtain ⟨p, -, rfl⟩ := mem_image.1 hC
    exact ⟨Quotient.mk (SameCycle.setoid σ) p, rfl⟩

/-- If `c` of `N` objects do not have a property, then `N - c` have it. -/
theorem card_of_card_not {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] {N c : ℕ}
    (hN : Fintype.card α = N) (hc : #{x | ¬ P x} = c) : #{x | P x} = N - c := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset α)) P
  rw [card_univ, hN] at h
  rw [← hc]
  exact Nat.eq_sub_of_add_eq h

end Cycles

/-! ### Follow the boxes -/

/-- The box that person `p` opens after `i` other boxes. The first one is the box `p`, and the next
one is always the box whose number has just been found. -/
def opened {X : Type*} (σ : Perm X) (p : X) : ℕ → X
  | 0 => p
  | i + 1 => σ (opened σ p i)

/-- Person `p` finds their own number in the box that they open as number `m`, and not earlier. So
`m` boxes are opened, the last one included. -/
def Needs {X : Type*} (σ : Perm X) (p : X) (m : ℕ) : Prop :=
  IsLeast {m | ∃ i, m = i + 1 ∧ σ (opened σ p i) = p} m

/-- Every person finds their own number in one of the first `m` boxes that they open. -/
def AllFind {X : Type*} (σ : Perm X) (m : ℕ) : Prop :=
  ∀ p, ∃ i < m, σ (opened σ p i) = p

theorem opened_eq {X : Type*} (σ : Perm X) (p : X) (i : ℕ) : opened σ p i = σ^[i] p := by
  induction i with
  | zero => rfl
  | succ i ih => rw [opened, ih, Function.iterate_succ_apply']

section Boxes

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Each person needs as many boxes as their cycle has points. -/
theorem needs_card_cyc (σ : Perm X) (p : X) : Needs σ p #(cyc σ p) := by
  have hpos : 0 < Function.minimalPeriod σ p :=
    Function.minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts p)
  rw [card_cyc]
  constructor
  · refine ⟨Function.minimalPeriod σ p - 1, by omega, ?_⟩
    rw [opened_eq, ← Function.iterate_succ_apply' σ, Nat.succ_eq_add_one, Nat.sub_add_cancel hpos]
    exact Function.isPeriodicPt_minimalPeriod σ p
  · rintro m ⟨i, rfl, h⟩
    rw [opened_eq, ← Function.iterate_succ_apply' σ] at h
    exact Function.IsPeriodicPt.minimalPeriod_le (Nat.succ_pos i) h

/-- All find their own number within `m` boxes exactly when no cycle has more than `m` points. -/
theorem allFind_iff (σ : Perm X) (m : ℕ) : AllFind σ m ↔ ∀ C ∈ cycles σ, #C ≤ m := by
  simp only [cycles, mem_image, mem_univ, true_and, forall_exists_index,
    forall_apply_eq_imp_iff]
  refine forall_congr' fun p => ?_
  obtain ⟨⟨i, hi, h⟩, hl⟩ := needs_card_cyc σ p
  constructor
  · rintro ⟨j, hj, h'⟩
    exact (hl ⟨j, rfl, h'⟩).trans hj
  · intro hm
    exact ⟨i, by omega, h⟩

instance (σ : Perm X) (m : ℕ) : Decidable (AllFind σ m) := decidable_of_iff' _ (allFind_iff σ m)

end Boxes

/-- `how-many-boxes`: if the numbers `3, 7, 5, 8, 1, 6, 2, 4` lie in this order in the boxes
`1, …, 8`, then the persons `1`, `6` and `8` open `3`, `1` and `2` boxes, the last one included. The
numbers that they find are written out. The arrangement is `(1 3 5)(2 7)(4 8)(6)`, and there is one.
In every arrangement of finitely many numbers, each person opens as many boxes as their cycle has
points. Point `i` of the drill is `i - 1` here. -/
theorem how_many_boxes :
    (∀ σ : Perm (Fin 8), (∀ b, (σ b : ℕ) + 1 = ![3, 7, 5, 8, 1, 6, 2, 4] b) →
      Needs σ 0 3 ∧ Needs σ 5 1 ∧ Needs σ 7 2 ∧
      (σ 0 = 2 ∧ σ 2 = 4 ∧ σ 4 = 0) ∧ σ 5 = 5 ∧ (σ 7 = 3 ∧ σ 3 = 7) ∧
      σ = [0, 2, 4].formPerm * [1, 6].formPerm * [3, 7].formPerm) ∧
    (∃ σ : Perm (Fin 8), ∀ b, (σ b : ℕ) + 1 = ![3, 7, 5, 8, 1, 6, 2, 4] b) ∧
    (∀ (X : Type*) [Fintype X] [DecidableEq X] (σ : Perm X) (p : X), Needs σ p #(cyc σ p)) := by
  have h0 : ∀ b, ((([0, 2, 4].formPerm * [1, 6].formPerm * [3, 7].formPerm : Perm (Fin 8)) b :
      Fin 8) : ℕ) + 1 = ![3, 7, 5, 8, 1, 6, 2, 4] b := by decide
  refine ⟨fun σ h => ?_, ⟨_, h0⟩, fun X _ _ σ p => needs_card_cyc σ p⟩
  obtain rfl : σ = [0, 2, 4].formPerm * [1, 6].formPerm * [3, 7].formPerm :=
    Equiv.ext fun b => Fin.ext (Nat.succ_injective ((h b).trans (h0 b).symm))
  have key : ∀ (σ : Perm (Fin 8)) (p : Fin 8) (m : ℕ), #(cyc σ p) = m → Needs σ p m := by
    rintro σ p _ rfl
    exact needs_card_cyc σ p
  exact ⟨key _ _ _ (by decide +kernel), key _ _ _ (by decide +kernel),
    key _ _ _ (by decide +kernel), by decide, by decide, by decide, rfl⟩

/-- `when-do-all-find`: with three boxes for each, all six persons find their own number in the
arrangements `(1 2 3)(4 5 6)`, `(1 2)(3 4)(5 6)` and `(1 3 5)(2 4)(6)`, and not all do in
`(1 2 3 4)(5 6)` and `(1 6 2 5 3 4)`, which have a cycle of length `4` and one of length `6`. For
every arrangement of finitely many numbers, all succeed with `m` boxes exactly when no cycle has more
than `m` points. Point `i` of the drill is `i - 1` here. -/
theorem when_do_all_find :
    AllFind ([0, 1, 2].formPerm * [3, 4, 5].formPerm : Perm (Fin 6)) 3 ∧
    ¬ AllFind ([0, 1, 2, 3].formPerm * [4, 5].formPerm : Perm (Fin 6)) 3 ∧
    AllFind ([0, 1].formPerm * [2, 3].formPerm * [4, 5].formPerm : Perm (Fin 6)) 3 ∧
    AllFind ([0, 2, 4].formPerm * [1, 3].formPerm : Perm (Fin 6)) 3 ∧
    ¬ AllFind ([0, 5, 1, 4, 2, 3].formPerm : Perm (Fin 6)) 3 ∧
    HasCycle ([0, 1, 2, 3].formPerm * [4, 5].formPerm : Perm (Fin 6)) 4 ∧
    HasCycle ([0, 5, 1, 4, 2, 3].formPerm : Perm (Fin 6)) 6 ∧
    (∀ (X : Type*) [Fintype X] [DecidableEq X] (σ : Perm X) (m : ℕ),
      (AllFind σ m ↔ ∀ C ∈ cycles σ, #C ≤ m) ∧ ∀ p, Needs σ p #(cyc σ p)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun X _ _ σ m => ⟨allFind_iff σ m, needs_card_cyc σ⟩⟩
  all_goals decide +kernel

/-! ### The cycle through one point -/

/-- `lengths-through-one`: there are `120` permutations of five points. The point `1` lies on a cycle
of length `4` in `24` of them, and on a cycle of length at least `3` in `72`. Each length from `1` to
`5` occurs in `4! = 24`, and at least `3` means `3`, `4` or `5`. On every finite set with `n` points,
each length from `1` to `n` occurs for a given point in `(n - 1)!` permutations. -/
theorem lengths_through_one :
    Fintype.card (Perm (Fin 5)) = 120 ∧
    #{σ : Perm (Fin 5) | #(cyc σ 0) = 4} = 24 ∧
    #{σ : Perm (Fin 5) | 3 ≤ #(cyc σ 0)} = 72 ∧
    (∀ k, 1 ≤ k → k ≤ 5 → #{σ : Perm (Fin 5) | #(cyc σ 0) = k} = 4 !) ∧ 4 ! = 24 ∧
    (∀ σ : Perm (Fin 5), 3 ≤ #(cyc σ 0) ↔
      #(cyc σ 0) = 3 ∨ #(cyc σ 0) = 4 ∨ #(cyc σ 0) = 5) ∧
    (∀ (X : Type*) [Fintype X] [DecidableEq X] (a : X) (k : ℕ), 1 ≤ k → k ≤ Fintype.card X →
      #{σ : Perm X | #(cyc σ a) = k} = (Fintype.card X - 1)!) := by
  have each : ∀ k, 1 ≤ k → k ≤ 5 → #{σ : Perm (Fin 5) | #(cyc σ 0) = k} = 4 ! := by
    intro k h1 h2
    simpa using through_a_point (0 : Fin 5) h1 (by simpa using h2)
  have three : ∀ σ : Perm (Fin 5), 3 ≤ #(cyc σ 0) ↔
      #(cyc σ 0) = 3 ∨ #(cyc σ 0) = 4 ∨ #(cyc σ 0) = 5 := by
    intro σ
    have : #(cyc σ 0) ≤ 5 := by simpa using card_le_univ (cyc σ 0)
    omega
  refine ⟨by rw [Fintype.card_perm]; decide, each 4 (by norm_num) (by norm_num), ?_, each,
    by decide, three, fun X _ _ a k => through_a_point a⟩
  simp only [three]
  rw [filter_or, card_union_of_disjoint, filter_or, card_union_of_disjoint,
    each 3 (by norm_num) (by norm_num), each 4 (by norm_num) (by norm_num),
    each 5 (by norm_num) (by norm_num)]
  · decide
  · rw [disjoint_filter]
    omega
  · rw [disjoint_filter]
    omega

/-- Multiplying with the exchange of two different points decides anew whether they lie on one
cycle. -/
theorem sameCycle_mul_swap {X : Type*} [Finite X] [DecidableEq X] {a b : X} (hab : a ≠ b)
    (σ : Perm X) : (σ * swap a b).SameCycle a b ↔ ¬ σ.SameCycle a b := by
  have back : σ * swap a b * swap a b = σ := by rw [mul_assoc, swap_mul_self, mul_one]
  by_cases h : σ.SameCycle a b <;> by_cases h' : (σ * swap a b).SameCycle a b
  · have h1 := orbitCount_mul_swap_of_sameCycle hab h
    have h2 := orbitCount_mul_swap_of_sameCycle hab h'
    rw [back] at h2
    omega
  · simp [h, h']
  · simp [h, h']
  · have h1 := orbitCount_mul_swap_add_one_of_not_sameCycle h
    have h2 := orbitCount_mul_swap_add_one_of_not_sameCycle h'
    rw [back] at h2
    omega

/-- Two different points lie on the same cycle in one half of all permutations. -/
theorem two_mul_card_sameCycle {X : Type*} [Fintype X] [DecidableEq X] {a b : X} (hab : a ≠ b) :
    2 * #{σ : Perm X | σ.SameCycle a b} = (Fintype.card X)! := by
  have h : #{σ : Perm X | σ.SameCycle a b} = #{σ : Perm X | ¬ σ.SameCycle a b} := by
    refine card_equiv (Equiv.mulRight (swap a b)) fun σ => ?_
    simp only [mem_filter, mem_univ, true_and, Equiv.coe_mulRight, sameCycle_mul_swap hab,
      not_not]
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Perm X)))
    fun σ => σ.SameCycle a b
  rw [← h, card_univ, Fintype.card_perm] at h2
  omega

/-- `on-one-cycle`: of the `720` permutations of six points, `360` have the points `1` and `2` on the
same cycle. On every finite set, for `a ≠ b`: if `a` and `b` lie on one cycle of `σ`, they lie on two
cycles of `σ (a b)`, which has one cycle more; if they lie on two, they lie on one cycle of
`σ (a b)`, which has one cycle fewer. Doing it twice gives `σ` back. So it is one half of all
permutations. -/
theorem on_one_cycle :
    Fintype.card (Perm (Fin 6)) = 720 ∧
    #{σ : Perm (Fin 6) | σ.SameCycle 0 1} = 360 ∧
    (∀ (X : Type*) [Fintype X] [DecidableEq X] (a b : X), a ≠ b →
      (∀ σ : Perm X,
        (σ.SameCycle a b → ¬ (σ * swap a b).SameCycle a b ∧
          #(cycles (σ * swap a b)) = #(cycles σ) + 1) ∧
        (¬ σ.SameCycle a b → (σ * swap a b).SameCycle a b ∧
          #(cycles (σ * swap a b)) + 1 = #(cycles σ)) ∧
        σ * swap a b * swap a b = σ) ∧
      2 * #{σ : Perm X | σ.SameCycle a b} = (Fintype.card X)!) := by
  have six : (Fintype.card (Fin 6))! = 720 := by decide
  refine ⟨by rw [Fintype.card_perm, six], ?_, fun X _ _ a b hab => ⟨fun σ => ⟨fun h => ⟨?_, ?_⟩,
    fun h => ⟨(sameCycle_mul_swap hab σ).2 h, ?_⟩, ?_⟩, two_mul_card_sameCycle hab⟩⟩
  · have := two_mul_card_sameCycle (show (0 : Fin 6) ≠ 1 by decide)
    omega
  · exact fun h' => (sameCycle_mul_swap hab σ).1 h' h
  · rw [card_cycles, card_cycles, orbitCount_mul_swap_of_sameCycle hab h]
  · rw [card_cycles, card_cycles, orbitCount_mul_swap_add_one_of_not_sameCycle h]
  · rw [mul_assoc, swap_mul_self, mul_one]

/-! ### Average or chance -/

/-- `all-cycles-of-four`: all `24` permutations of four points together have `24`, `12`, `8` and `6`
cycles of length `1`, `2`, `3` and `4`. Each point lies on a cycle of a given length from `1` to `4`
in `6` permutations. Six permutations have one cycle of length `2`, and three have two. On every
finite set with `n` points, `k` times the number of all cycles of length `k` is `n!`, for
`1 ≤ k ≤ n`. -/
theorem all_cycles_of_four :
    Fintype.card (Perm (Fin 4)) = 24 ∧
    (∑ σ : Perm (Fin 4), numCycles σ 1 = 24 ∧ ∑ σ : Perm (Fin 4), numCycles σ 2 = 12 ∧
      ∑ σ : Perm (Fin 4), numCycles σ 3 = 8 ∧ ∑ σ : Perm (Fin 4), numCycles σ 4 = 6) ∧
    (∀ (a : Fin 4) (k : ℕ), 1 ≤ k → k ≤ 4 → #{σ : Perm (Fin 4) | #(cyc σ a) = k} = 6) ∧
    (#{σ : Perm (Fin 4) | numCycles σ 2 = 1} = 6 ∧ #{σ : Perm (Fin 4) | numCycles σ 2 = 2} = 3 ∧
      ∀ σ : Perm (Fin 4), numCycles σ 2 ≤ 2) ∧
    (∀ (X : Type*) [Fintype X] [DecidableEq X] (k : ℕ), 1 ≤ k → k ≤ Fintype.card X →
      k * ∑ σ : Perm X, numCycles σ k = (Fintype.card X)!) := by
  have four : (Fintype.card (Fin 4))! = 24 := by decide
  have h : ∀ k, 1 ≤ k → k ≤ 4 → k * ∑ σ : Perm (Fin 4), numCycles σ k = 24 := by
    intro k h1 h2
    rw [mul_total h1 (by simpa using h2), four]
  have h1 := h 1 (by norm_num) (by norm_num)
  have h2 := h 2 (by norm_num) (by norm_num)
  have h3 := h 3 (by norm_num) (by norm_num)
  have h4 := h 4 (by norm_num) (by norm_num)
  refine ⟨by rw [Fintype.card_perm, four], ⟨by omega, by omega, by omega, by omega⟩, ?_, ?_,
    fun X _ _ k => mul_total⟩
  · intro a k h1 h2
    rw [through_a_point a h1 (by simpa using h2)]
    decide
  · decide +kernel

/-- The average number of cycles of length `k`, over all permutations of `X`. -/
def average (X : Type*) [Fintype X] [DecidableEq X] (k : ℕ) : ℚ :=
  (∑ σ : Perm X, numCycles σ k : ℕ) / Fintype.card (Perm X)

/-- The chance that a permutation of `X` has at least one cycle of length `k`, all permutations being
equally likely. -/
def chance (X : Type*) [Fintype X] [DecidableEq X] (k : ℕ) : ℚ :=
  (#{σ : Perm X | HasCycle σ k} : ℕ) / Fintype.card (Perm X)

/-- On average a permutation of `n` points has `1/k` cycles of length `k`, for `1 ≤ k ≤ n`. If two
cycles of length `k` do not fit, this is also the chance that there is one. -/
theorem average_eq (X : Type*) [Fintype X] [DecidableEq X] (k : ℕ) (h1 : 1 ≤ k)
    (h2 : k ≤ Fintype.card X) :
    average X k = 1 / k ∧ (Fintype.card X < 2 * k → chance X k = 1 / k) := by
  have hk : (k : ℚ) ≠ 0 := by positivity
  have hn : ((Fintype.card X)! : ℚ) ≠ 0 := by positivity
  refine ⟨?_, fun h => ?_⟩
  · rw [average, Fintype.card_perm, div_eq_div_iff hn hk, one_mul, mul_comm]
    exact_mod_cast mul_total (X := X) h1 h2
  · rw [chance, Fintype.card_perm, div_eq_div_iff hn hk, one_mul, mul_comm]
    exact_mod_cast mul_card_hasCycle (X := X) h h2

/-- `average-or-chance`: for `10` points and `1 ≤ k ≤ 10`, the average number of cycles of length `k`
is `1/k`. The chance of at least one such cycle is `1/k` for `k > 5` and smaller for `k ≤ 5`. So of
the options, `6`, `8` and `10` are right, and `3` and `5` are wrong. For `k > 5` no permutation has
two cycles of length `k`; for `k ≤ 5` some permutation has. For `k = 5` none has more than two. On
every finite set the average is `1/k`, and the chance is `1/k` if two cycles of length `k` do not
fit. -/
theorem average_or_chance :
    (chance (Fin 10) 3 ≠ 1 / 3 ∧ chance (Fin 10) 5 ≠ 1 / 5 ∧ chance (Fin 10) 6 = 1 / 6 ∧
      chance (Fin 10) 8 = 1 / 8 ∧ chance (Fin 10) 10 = 1 / 10) ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ 10 → average (Fin 10) k = 1 / k ∧
      (5 < k → chance (Fin 10) k = 1 / k ∧ ∀ σ : Perm (Fin 10), numCycles σ k ≤ 1) ∧
      (k ≤ 5 → chance (Fin 10) k < 1 / k ∧ ∃ σ : Perm (Fin 10), 2 ≤ numCycles σ k)) ∧
    (∀ σ : Perm (Fin 10), numCycles σ 5 ≤ 2) ∧
    (∀ (X : Type*) [Fintype X] [DecidableEq X] (k : ℕ), 1 ≤ k → k ≤ Fintype.card X →
      average X k = 1 / k ∧ (Fintype.card X < 2 * k → chance X k = 1 / k)) := by
  have two : ∀ k : ℕ, 1 ≤ k → k ≤ 5 → ∃ σ : Perm (Fin 10), 2 ≤ numCycles σ k := by
    intro k h1 h2
    interval_cases k
    · exact ⟨1, by decide +kernel⟩
    · exact ⟨[0, 1].formPerm * [2, 3].formPerm, by decide +kernel⟩
    · exact ⟨[0, 1, 2].formPerm * [3, 4, 5].formPerm, by decide +kernel⟩
    · exact ⟨[0, 1, 2, 3].formPerm * [4, 5, 6, 7].formPerm, by decide +kernel⟩
    · exact ⟨[0, 1, 2, 3, 4].formPerm * [5, 6, 7, 8, 9].formPerm, by decide +kernel⟩
  have less : ∀ k : ℕ, 1 ≤ k → k ≤ 5 → chance (Fin 10) k < 1 / k := by
    intro k h1 h2
    rw [chance, Fintype.card_perm, div_lt_div_iff₀ (by positivity) (by positivity), one_mul,
      mul_comm]
    exact_mod_cast mul_card_hasCycle_lt h1 (by simp; omega) (two k h1 h2)
  have big : ∀ k : ℕ, 5 < k → k ≤ 10 → chance (Fin 10) k = 1 / k := fun k h1 h2 =>
    (average_eq (Fin 10) k (by omega) (by simpa using h2)).2 (by simp; omega)
  refine ⟨⟨by exact_mod_cast (less 3 (by norm_num) (by norm_num)).ne,
    by exact_mod_cast (less 5 (by norm_num) (by norm_num)).ne,
    by exact_mod_cast big 6 (by norm_num) (by norm_num),
    by exact_mod_cast big 8 (by norm_num) (by norm_num),
    by exact_mod_cast big 10 (by norm_num) (by norm_num)⟩, fun k h1 h2 =>
    ⟨(average_eq (Fin 10) k h1 (by simpa using h2)).1,
      fun h => ⟨big k h h2, numCycles_le_one (by simp; omega)⟩,
      fun h => ⟨less k h1 h, two k h1 h⟩⟩, fun σ => ?_, average_eq⟩
  have h := mul_numCycles σ 5
  have h' : #{x | #(cyc σ x) = 5} ≤ 10 := by simpa using card_le_univ {x | #(cyc σ x) = 5}
  omega

/-- `six-people`: with three boxes for each of six persons, all find their own number in `276` of the
`720` arrangements. Somebody fails exactly when there is a cycle of length `4`, `5` or `6`. No
arrangement has two such cycles, and `180`, `144` and `120` arrangements have one of length `4`, `5`
and `6`. -/
theorem six_people :
    Fintype.card (Perm (Fin 6)) = 720 ∧
    #{σ : Perm (Fin 6) | AllFind σ 3} = 276 ∧
    (∀ σ : Perm (Fin 6), ¬ AllFind σ 3 ↔ HasCycle σ 4 ∨ HasCycle σ 5 ∨ HasCycle σ 6) ∧
    (∀ σ : Perm (Fin 6), #{C ∈ cycles σ | 4 ≤ #C} ≤ 1) ∧
    #{σ : Perm (Fin 6) | HasCycle σ 4} = 180 ∧ #{σ : Perm (Fin 6) | HasCycle σ 5} = 144 ∧
    #{σ : Perm (Fin 6) | HasCycle σ 6} = 120 := by
  have six : (Fintype.card (Fin 6))! = 720 := by decide
  have count : ∀ k c : ℕ, 3 < k → k ≤ 6 → k * c = 720 → #{σ : Perm (Fin 6) | HasCycle σ k} = c := by
    intro k c h1 h2 hc
    have h := mul_card_hasCycle (X := Fin 6) (k := k) (by simp; omega) (by simpa using h2)
    rw [six, ← hc] at h
    exact Nat.eq_of_mul_eq_mul_left (by omega) h
  have h4 := count 4 180 (by norm_num) (by norm_num) (by norm_num)
  have h5 := count 5 144 (by norm_num) (by norm_num) (by norm_num)
  have h6 := count 6 120 (by norm_num) (by norm_num) (by norm_num)
  have fail : ∀ σ : Perm (Fin 6), ¬ AllFind σ 3 ↔ HasCycle σ 4 ∨ HasCycle σ 5 ∨ HasCycle σ 6 := by
    intro σ
    rw [allFind_iff]
    push Not
    constructor
    · rintro ⟨C, hC, h⟩
      have h' : #C ≤ 6 := by simpa using card_le_univ C
      obtain h | h | h : #C = 4 ∨ #C = 5 ∨ #C = 6 := by omega
      · exact Or.inl ⟨C, hC, h⟩
      · exact Or.inr (Or.inl ⟨C, hC, h⟩)
      · exact Or.inr (Or.inr ⟨C, hC, h⟩)
    · rintro (⟨C, hC, h⟩ | ⟨C, hC, h⟩ | ⟨C, hC, h⟩) <;> exact ⟨C, hC, by omega⟩
  have one : ∀ (σ : Perm (Fin 6)) (j k : ℕ), 4 ≤ j → 4 ≤ k → j ≠ k →
      HasCycle σ j → ¬ HasCycle σ k := by
    rintro σ j k hj hk hne ⟨C, hC, rfl⟩ ⟨D, hD, rfl⟩
    have := card_add_card_le hC hD (fun h => hne (congrArg card h))
    rw [Fintype.card_fin] at this
    omega
  have parts : univ.filter (fun σ : Perm (Fin 6) => ¬ AllFind σ 3) =
      univ.filter (fun σ => HasCycle σ 4) ∪
        (univ.filter (fun σ => HasCycle σ 5) ∪ univ.filter fun σ => HasCycle σ 6) := by
    ext σ
    rw [mem_union, mem_union, mem_filter, mem_filter, mem_filter, mem_filter, fail]
    simp only [mem_univ, true_and]
  have d1 : _root_.Disjoint (univ.filter fun σ : Perm (Fin 6) => HasCycle σ 5)
      (univ.filter fun σ => HasCycle σ 6) :=
    disjoint_filter.2 fun σ _ => one σ 5 6 (by norm_num) (by norm_num) (by norm_num)
  have d2 : _root_.Disjoint (univ.filter fun σ : Perm (Fin 6) => HasCycle σ 4)
      (univ.filter (fun σ => HasCycle σ 5) ∪ univ.filter fun σ => HasCycle σ 6) :=
    disjoint_union_right.2
      ⟨disjoint_filter.2 fun σ _ => one σ 4 5 (by norm_num) (by norm_num) (by norm_num),
        disjoint_filter.2 fun σ _ => one σ 4 6 (by norm_num) (by norm_num) (by norm_num)⟩
  have lost : #{σ : Perm (Fin 6) | ¬ AllFind σ 3} = 444 := by
    rw [parts, card_union_of_disjoint d2, card_union_of_disjoint d1, h4, h5, h6]
  have won : #{σ : Perm (Fin 6) | AllFind σ 3} = 276 :=
    card_of_card_not (fun σ : Perm (Fin 6) => AllFind σ 3) (Fintype.card_perm.trans six) lost
  refine ⟨by rw [Fintype.card_perm, six], won, fail, fun σ => ?_, h4, h5, h6⟩
  rw [card_le_one]
  intro C hC D hD
  by_contra hne
  have := card_add_card_le (mem_filter.1 hC).1 (mem_filter.1 hD).1 hne
  rw [Fintype.card_fin] at this
  have := (mem_filter.1 hC).2
  have := (mem_filter.1 hD).2
  omega

/-! ### How many tables? -/

/-- A way in which `n` people can come in one after another. The person `i`, who finds the `i`
persons `0, …, i - 1` in the room, has `i + 1` possibilities: a number `j < i` means to sit down
directly to the left of person `j`, and the number `i` means to begin a new table. -/
abbrev Way (n : ℕ) : Type := ∀ i : Fin n, Fin (i + 1)

/-- Person `i` begins a new table. -/
abbrev Begins {n : ℕ} (w : Way n) (i : Fin n) : Prop := (w i : ℕ) = i

/-- A seating sends each person to the one on their left, and whoever sits alone to themselves. This
is the seating after the newcomer `m` has sat down directly to the left of `j`, or at a new table if
`j = m`; see `sit_spec`. -/
def sit {X : Type*} [DecidableEq X] (L : Perm X) (m j : X) : Perm X := L * swap j m

/-- After the newcomer `m` has sat down to the left of `j`, the person on the left of `j` is `m`, the
person on the left of `m` is the one who was on the left of `j`, and nothing else has changed. At a
new table nothing changes for the others, and `m` sits alone. -/
theorem sit_spec {X : Type*} [DecidableEq X] (L : Perm X) (m j : X) (hm : L m = m) :
    (j ≠ m → sit L m j j = m ∧ sit L m j m = L j ∧ ∀ x, x ≠ j → x ≠ m → sit L m j x = L x) ∧
    (sit L m m = L ∧ sit L m m m = m) := by
  refine ⟨fun _ => ⟨by simp [sit, hm], by simp [sit], fun x h1 h2 => ?_⟩,
    by simp [sit, ← Perm.one_def], by simp [sit, hm]⟩
  rw [sit, Perm.mul_apply, swap_apply_of_ne_of_ne h1 h2]

/-- The seating when the first `m` persons have come. Those who have not come yet are sent to
themselves. -/
def seating {n : ℕ} (w : Way n) : ℕ → Perm (Fin n)
  | 0 => 1
  | m + 1 => if h : m < n then
      sit (seating w m) ⟨m, h⟩ ⟨w ⟨m, h⟩, lt_of_lt_of_le (w ⟨m, h⟩).isLt h⟩ else seating w m

/-- The number of tables when all have come: the number of cycles of the seating. -/
def tables {n : ℕ} (w : Way n) : ℕ := #(cycles (seating w n))

/-- Whoever has not come yet sits nowhere. -/
theorem seating_fix {n : ℕ} (w : Way n) (m : ℕ) (x : Fin n) (hx : m ≤ x) :
    seating w m x = x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h : m < n := by omega
    have hj := (w ⟨m, h⟩).isLt
    rw [seating, dite_eq_left h, sit, Perm.mul_apply, swap_apply_of_ne_of_ne, ih (by omega)]
    · intro he
      have := congrArg Fin.val he
      simp only at this hj
      omega
    · intro he
      have := congrArg Fin.val he
      simp only at this
      omega

theorem orbitCount_seating {n : ℕ} (w : Way n) (m : ℕ) (hm : m ≤ n) :
    orbitCount (seating w m) + #{i : Fin n | (i : ℕ) < m ∧ ¬ Begins w i} = n := by
  induction m with
  | zero => simp [seating, orbitCount_one]
  | succ m ih =>
    have h : m < n := hm
    have ih := ih h.le
    rw [seating, dite_eq_left h, sit]
    by_cases hb : Begins w ⟨m, h⟩
    · have e1 : (⟨w ⟨m, h⟩, lt_of_lt_of_le (w ⟨m, h⟩).isLt h⟩ : Fin n) = ⟨m, h⟩ := Fin.ext hb
      have e2 : univ.filter (fun i : Fin n => (i : ℕ) < m + 1 ∧ ¬ Begins w i) =
          univ.filter (fun i : Fin n => (i : ℕ) < m ∧ ¬ Begins w i) := by
        ext i
        simp only [mem_filter, mem_univ, true_and]
        refine ⟨fun hi => ⟨?_, hi.2⟩, fun hi => ⟨by omega, hi.2⟩⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi.1 with h1 | h1
        · exact h1
        · obtain rfl : i = ⟨m, h⟩ := Fin.ext h1
          exact absurd hb hi.2
      rw [e1, swap_self, ← Perm.one_def, mul_one, e2]
      exact ih
    · have e2 : univ.filter (fun i : Fin n => (i : ℕ) < m + 1 ∧ ¬ Begins w i) =
          insert ⟨m, h⟩ (univ.filter fun i : Fin n => (i : ℕ) < m ∧ ¬ Begins w i) := by
        ext i
        simp only [mem_filter, mem_univ, true_and, mem_insert]
        constructor
        · intro hi
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi.1 with h1 | h1
          · exact Or.inr ⟨h1, hi.2⟩
          · exact Or.inl (Fin.ext h1)
        · rintro (rfl | hi)
          · exact ⟨Nat.lt_succ_self m, hb⟩
          · exact ⟨by omega, hi.2⟩
      have hn : ¬ (seating w m).SameCycle
          ⟨w ⟨m, h⟩, lt_of_lt_of_le (w ⟨m, h⟩).isLt h⟩ ⟨m, h⟩ := by
        intro hs
        have := hs.symm.eq_of_left (seating_fix w m ⟨m, h⟩ le_rfl)
        exact hb (congrArg Fin.val this).symm
      have h1 := orbitCount_mul_swap_add_one_of_not_sameCycle hn
      rw [e2, card_insert_of_notMem (by simp)]
      omega

/-- At the end there are as many tables as persons who began one. -/
theorem tables_eq {n : ℕ} (w : Way n) : tables w = #{i | Begins w i} := by
  have h := orbitCount_seating w n le_rfl
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) fun i => Begins w i
  simp only [Fin.is_lt, true_and] at h
  rw [card_univ, Fintype.card_fin] at h2
  rw [tables, card_cycles]
  omega

/-- There are `n!` ways. -/
theorem card_way (n : ℕ) : Fintype.card (Way n) = n ! := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  rw [Fin.prod_univ_eq_prod_range (fun i => i + 1) n, prod_range_add_one_eq_factorial]

/-- Person `i` begins a new table in one of `i + 1` ways. -/
theorem mul_card_begins {n : ℕ} (i : Fin n) : (i + 1) * #{w : Way n | Begins w i} = n ! := by
  have e : univ.filter (fun w : Way n => Begins w i) = Fintype.piFinset fun j : Fin n =>
      univ.filter fun x : Fin (j + 1) => j = i → (x : ℕ) = j := by
    ext w
    simp [Fintype.mem_piFinset]
  have c : ∀ j : Fin n, j ≠ i → #{x : Fin (j + 1) | j = i → (x : ℕ) = j} = j + 1 := by
    intro j hj
    simp [hj]
  have c' : #{x : Fin (i + 1) | i = i → (x : ℕ) = i} = 1 := by
    rw [card_eq_one]
    refine ⟨Fin.last i, ?_⟩
    ext x
    simp [Fin.ext_iff]
  rw [e, Fintype.card_piFinset, ← mul_prod_erase univ _ (mem_univ i), c', one_mul,
    prod_congr rfl fun j hj => c j (ne_of_mem_erase hj),
    mul_prod_erase univ (fun j : Fin n => (j : ℕ) + 1) (mem_univ i),
    Fin.prod_univ_eq_prod_range (fun i => i + 1) n, prod_range_add_one_eq_factorial]

/-- The average number of tables at the end, all ways being equally likely. -/
def averageTables (n : ℕ) : ℚ := (∑ w : Way n, tables w : ℕ) / Fintype.card (Way n)

/-- The average number of tables is `1 + 1/2 + … + 1/n`. -/
theorem averageTables_eq (n : ℕ) : averageTables n = harmonic n := by
  have hn : ((n ! : ℕ) : ℚ) ≠ 0 := by positivity
  have h : ∑ w : Way n, tables w = ∑ i : Fin n, #{w : Way n | Begins w i} := by
    simp only [tables_eq, card_filter]
    exact sum_comm
  rw [averageTables, h, card_way, Nat.cast_sum, sum_div, harmonic,
    ← Fin.sum_univ_eq_sum_range (fun i => ((i + 1 : ℕ) : ℚ)⁻¹) n]
  refine sum_congr rfl fun i _ => ?_
  rw [inv_eq_one_div, div_eq_div_iff hn (by positivity), one_mul, mul_comm]
  exact_mod_cast mul_card_begins i

/-- `expected-tables`: if a thousand people come in and all ways are equally likely, the average
number of tables at the end is `1 + 1/2 + … + 1/1000`, which lies between `7.485` and `7.486`. So
`7.5` is nearer to it than `2`, `32` and `500`. For any number `n` of people, the person who comes as
number `i + 1` begins a new table in one of `i + 1` ways, and the average is `1 + 1/2 + … + 1/n`. A
seating is the permutation that sends each person to the one on their left, tables are its cycles, and
the last two parts say what a newcomer does to it. -/
theorem expected_tables :
    averageTables 1000 = ∑ i ∈ range 1000, 1 / ((i : ℚ) + 1) ∧
    (7.485 < averageTables 1000 ∧ averageTables 1000 < 7.486) ∧
    (∀ v ∈ ({2, 32, 500} : Finset ℚ), |averageTables 1000 - 7.5| < |averageTables 1000 - v|) ∧
    (∀ (n : ℕ) (i : Fin n), (i + 1) * #{w : Way n | Begins w i} = Fintype.card (Way n)) ∧
    (∀ n : ℕ, averageTables n = harmonic n) ∧
    (∀ (n : ℕ) (w : Way n), tables w = #{i | Begins w i}) ∧
    (∀ (n : ℕ) (w : Way n) (m : Fin n), seating w m m = m) ∧
    (∀ (X : Type*) [DecidableEq X] (L : Perm X) (m j : X), L m = m →
      (j ≠ m → sit L m j j = m ∧ sit L m j m = L j ∧ ∀ x, x ≠ j → x ≠ m → sit L m j x = L x) ∧
      (sit L m m = L ∧ sit L m m m = m)) := by
  have h : (7.485 : ℚ) < harmonic 1000 ∧ harmonic 1000 < 7.486 := by
    have : (7485 / 1000 : ℚ) < harmonic 1000 ∧ harmonic 1000 < 7486 / 1000 := by decide +kernel
    rwa [show (7485 / 1000 : ℚ) = 7.485 by norm_num,
      show (7486 / 1000 : ℚ) = 7.486 by norm_num] at this
  refine ⟨?_, by rwa [averageTables_eq], ?_, fun n i => by rw [mul_card_begins, card_way],
    averageTables_eq, fun n => tables_eq, fun n w m => seating_fix w m m le_rfl,
    fun X _ => sit_spec⟩
  · rw [averageTables_eq, harmonic]
    exact sum_congr rfl fun i _ => by push_cast; rw [one_div]
  · rw [averageTables_eq]
    have h1 : |harmonic 1000 - 7.5| < 1 := by
      rw [abs_lt]
      constructor <;> linarith [h.1, h.2]
    intro v hv
    refine h1.trans ?_
    simp only [mem_insert, mem_singleton] at hv
    rw [lt_abs]
    rcases hv with rfl | rfl | rfl
    · left; linarith [h.1]
    · right; linarith [h.2]
    · right; linarith [h.2]

/-- `who-is-alone`: four people can come in `24` ways. In `6` of them the last one begins a new
table, and in `11` there are exactly two tables at the end. If the second table is begun by person
`2`, `3` or `4`, there are `6`, `3` and `2` ways, and there is always exactly one such person. Person
`i` of the drill is `i - 1` here. -/
theorem who_is_alone :
    Fintype.card (Way 4) = 24 ∧
    #{w : Way 4 | Begins w 3} = 6 ∧
    #{w : Way 4 | tables w = 2} = 11 ∧
    (#{w : Way 4 | tables w = 2 ∧ Begins w 1} = 2 * 3 ∧
      #{w : Way 4 | tables w = 2 ∧ Begins w 2} = 1 * 3 ∧
      #{w : Way 4 | tables w = 2 ∧ Begins w 3} = 1 * 2) ∧
    (∀ w : Way 4, Begins w 0 ∧ (tables w = 2 →
      ∃ i : Fin 4, i ≠ 0 ∧ Begins w i ∧ ∀ j, j ≠ 0 → Begins w j → j = i)) := by
  simp only [tables_eq]
  refine ⟨by rw [card_way]; decide, ?_, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  all_goals decide +kernel

end Arche.Drills.Items.HundredBoxes

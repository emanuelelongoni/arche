import Arche.Lessons.Permutations.CycleOfAPoint

set_option autoImplicit false

namespace Arche.Developments.HundredBoxes.Claim7

/-!
Certificate for the claim `m7` of
`dev.grp.permutations.average-number-of-cycles.hundred-boxes`, stated in the problem "Somebody who knows
the plan".

Box `x` contains the name `s x`, and `t` gives the new numbers of the boxes. In a product the factor
on the right acts first, so `s * t` sends `x` to `s (t x)`.
-/

open Equiv Finset Function Arche.Lessons.Permutations

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The cycle of `s` through `x`: all points that lie on one cycle with `x`. For a fixed point it
is `{x}`. -/
def cyc (s : Perm X) (x : X) : Finset X := {y | s.SameCycle x y}

/-- The set of all cycles of `s`, each as the set of its points, fixed points included. -/
def cycles (s : Perm X) : Finset (Finset X) := univ.image (cyc s)

/-- The boxes that person `p` opens with the new numbers: first the box `t p`, then always the box
`t q`, where `q` is the name that has just been found. The box with the number `i` is the
`(i + 1)`-th box. -/
def opened {X : Type*} (s t : Perm X) (p : X) : ℕ → X
  | 0 => t p
  | i + 1 => t (s (opened s t p i))

/-- The name in the `(i + 1)`-th box is the image of `p` after `i + 1` steps of `s t`. -/
theorem found {X : Type*} (s t : Perm X) (p : X) (i : ℕ) :
    s (opened s t p i) = (s * t)^[i + 1] p := by
  induction i with
  | zero => rfl
  | succ i ih => rw [opened, ih, iterate_succ_apply' _ (i + 1), Perm.mul_apply]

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

/-- For a length `k` that is more than half of the number `n` of points, count the pairs of a
permutation and a point on a cycle of length `k`: there are `n (n - 1)!`, and a permutation with such
a cycle belongs to `k` of them. -/
theorem long (k : ℕ) (hk : 1 ≤ k) (hle : k ≤ Fintype.card X) (h2 : Fintype.card X < 2 * k) :
    k * #{s : Perm X | ∃ x, #(cyc s x) = k} = (Fintype.card X).factorial := by
  have row (s : Perm X) : #{x | #(cyc s x) = k} = if ∃ x, #(cyc s x) = k then k else 0 := by
    split_ifs with h
    · obtain ⟨x, hx⟩ := h
      rw [← hx]
      congr 1
      ext y
      rw [mem_filter, and_iff_right (mem_univ _), mem_cyc]
      exact ⟨fun hy => same s (by omega), fun hy => by rw [(cyc_eq_iff _ _ _).2 hy]⟩
    · rw [card_eq_zero, filter_eq_empty_iff]
      exact fun x _ hx => h ⟨x, hx⟩
  have total : ∑ s : Perm X, #{x | #(cyc s x) = k} = (Fintype.card X).factorial := by
    simp only [card_filter]
    rw [sum_comm]
    simp only [← card_filter, uniform _ hk hle]
    rw [sum_const, card_univ, smul_eq_mul, Nat.mul_factorial_pred (by omega)]
  rw [← total]
  simp only [row]
  rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]

/-- The sum `1/(m+1) + ... + 1/(2m)`. -/
def tail (m : ℕ) : ℚ := ∑ k ∈ Icc (m + 1) (2 * m), 1 / (k : ℚ)

/-- The permutations of `2m` points without a cycle longer than `m`. -/
theorem noLong (m : ℕ) (hX : Fintype.card X = 2 * m) :
    (#{s : Perm X | ∀ C ∈ cycles s, #C ≤ m} : ℚ) = (2 * m).factorial * (1 - tail m) := by
  have split := card_filter_add_card_filter_not (s := (univ : Finset (Perm X)))
    (fun s => ∀ C ∈ cycles s, #C ≤ m)
  rw [card_univ, Fintype.card_perm, hX] at split
  have bad : ({s : Perm X | ¬ ∀ C ∈ cycles s, #C ≤ m} : Finset (Perm X)) =
      (Icc (m + 1) (2 * m)).biUnion fun k => {s : Perm X | ∃ x, #(cyc s x) = k} := by
    ext s
    simp only [cycles, mem_filter, mem_univ, true_and, mem_image, forall_exists_index,
      forall_apply_eq_imp_iff, not_forall, not_le, mem_biUnion, mem_Icc]
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨_, ⟨hx, hX ▸ card_le_univ _⟩, x, rfl⟩
    · rintro ⟨k, ⟨h, _⟩, x, rfl⟩
      exact ⟨x, h⟩
  have disj : ((Icc (m + 1) (2 * m) : Finset ℕ) : Set ℕ).PairwiseDisjoint
      fun k => ({s : Perm X | ∃ x, #(cyc s x) = k} : Finset (Perm X)) := by
    intro k hk l hl hne
    rw [Function.onFun, Finset.disjoint_left]
    intro s h1 h2
    obtain ⟨x, hx⟩ := (mem_filter.1 h1).2
    obtain ⟨y, hy⟩ := (mem_filter.1 h2).2
    have hk := mem_Icc.1 (mem_coe.1 hk)
    have hl := mem_Icc.1 (mem_coe.1 hl)
    have := (cyc_eq_iff _ _ _).2 (same s (x := x) (y := y) (by omega))
    exact hne (by rw [← hx, ← hy, this])
  have count : (#{s : Perm X | ¬ ∀ C ∈ cycles s, #C ≤ m} : ℚ) =
      (2 * m).factorial * tail m := by
    rw [bad, card_biUnion disj, Nat.cast_sum, tail, mul_sum]
    refine sum_congr rfl fun k hk => ?_
    have hk := mem_Icc.1 hk
    have h := long (X := X) k (by omega) (by omega) (by omega)
    rw [hX] at h
    have hk0 : (k : ℚ) ≠ 0 := by
      have : k ≠ 0 := by omega
      exact_mod_cast this
    rw [← h]
    push_cast
    field_simp
  have split' := congrArg (Nat.cast (R := ℚ)) split
  push_cast at split'
  rw [count] at split'
  linear_combination split'

/-- The claim `m7`. -/
theorem certificate (m : ℕ) (hX : Fintype.card X = 2 * m) (s : Perm X) :
    -- the number of all `t`, and of those for which `s t` has no cycle longer than `m`
    Fintype.card (Perm X) = (2 * m).factorial ∧
    (#{t : Perm X | ∀ C ∈ cycles (s * t), #C ≤ m} : ℚ) =
      (2 * m).factorial * (1 - ∑ k ∈ Icc (m + 1) (2 * m), 1 / (k : ℚ)) ∧
    -- let `l` be the length of the cycle of `s t` through `p`; the `l`-th box contains the name
    -- `p`, and no box that is opened before does
    (∀ (t : Perm X) (p : X), ∃ i, i + 1 = #(cyc (s * t) p) ∧ s (opened s t p i) = p ∧
      ∀ j < i, s (opened s t p j) ≠ p) := by
  refine ⟨by rw [Fintype.card_perm, hX], ?_, fun t p => ?_⟩
  · refine Eq.trans ?_ (noLong m hX)
    congr 1
    refine card_bij (fun t _ => s * t) (fun t ht => ?_) (fun _ _ _ _ h => mul_left_cancel h)
      fun r hr => ⟨s⁻¹ * r, ?_, mul_inv_cancel_left s r⟩
    · exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 ht).2⟩
    · rw [mem_filter, mul_inv_cancel_left]
      exact ⟨mem_univ _, (mem_filter.1 hr).2⟩
  · have hp := cyc_pos (s * t) p
    rw [card_cyc] at hp ⊢
    refine ⟨minimalPeriod (s * t) p - 1, by omega, ?_, fun j hj h => ?_⟩
    · rw [found, Nat.sub_add_cancel hp]
      exact iterate_minimalPeriod
    · rw [found] at h
      have := IsPeriodicPt.minimalPeriod_le (Nat.succ_pos j) h
      omega

end Arche.Developments.HundredBoxes.Claim7

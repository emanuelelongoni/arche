import Arche.Lessons.Permutations.CycleOfAPoint
import Mathlib.Analysis.Complex.ExponentialBounds

set_option autoImplicit false

namespace Arche.Developments.HundredBoxes.Claim3

/-!
Certificate for the claim `m3` of
`dev.grp.permutations.average-number-of-cycles.hundred-boxes`, stated in the section "The long cycles".
-/

open Equiv Finset Function Arche.Lessons.Permutations

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The cycle of `s` through `x`: all points that lie on one cycle with `x`. For a fixed point it
is `{x}`. -/
def cyc (s : Perm X) (x : X) : Finset X := {y | s.SameCycle x y}

/-- The set of all cycles of `s`, each as the set of its points, fixed points included. -/
def cycles (s : Perm X) : Finset (Finset X) := univ.image (cyc s)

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

/-- The sum grows: the step from `m` to `m + 1` adds `1/(2m+1) - 1/(2m+2)`. -/
theorem tail_succ (m : ℕ) :
    tail (m + 1) = tail m + (1 / (2 * m + 1 : ℚ) - 1 / (2 * m + 2 : ℚ)) := by
  have h1 : ∑ k ∈ Icc (m + 1) (2 * m + 2), 1 / (k : ℚ) =
      tail m + 1 / (2 * m + 1 : ℚ) + 1 / (2 * m + 2 : ℚ) := by
    rw [sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega), tail]
    push_cast
    ring
  have h2 : ∑ k ∈ Icc (m + 1) (2 * m + 2), 1 / (k : ℚ) = 1 / (m + 1 : ℚ) + tail (m + 1) := by
    rw [← add_sum_Ioc_eq_sum_Icc (by omega), tail, show 2 * (m + 1) = 2 * m + 2 by ring,
      ← Icc_add_one_left_eq_Ioc]
    push_cast
    ring
  have h3 : 1 / (m + 1 : ℚ) = 2 * (1 / (2 * m + 2 : ℚ)) := by field_simp
  linear_combination h1 - h2 - h3

theorem tail_strictMono : StrictMono tail := by
  refine strictMono_nat_of_lt_succ fun m => ?_
  rw [tail_succ]
  have : 1 / (2 * m + 2 : ℚ) < 1 / (2 * m + 1 : ℚ) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  linarith

/-- The bars with the areas `1/(m+1), ..., 1/N` lie under the curve `1/x` between `m` and `N`. -/
theorem bars (m : ℕ) (hm : 1 ≤ m) (N : ℕ) (hN : m ≤ N) :
    ∑ k ∈ Icc (m + 1) N, 1 / (k : ℝ) ≤ Real.log N - Real.log m := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    rw [sum_Icc_succ_top (by omega)]
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hm.trans hN
    have h := Real.one_sub_inv_le_log_of_pos (x := ((N + 1 : ℕ) : ℝ) / N) (by positivity)
    rw [Real.log_div (by positivity) hN0.ne', inv_div] at h
    have e : 1 - (N : ℝ) / ((N + 1 : ℕ) : ℝ) = 1 / ((N + 1 : ℕ) : ℝ) := by
      push_cast
      field_simp
      ring
    linarith

theorem tail_lt_log_two (m : ℕ) : (tail m : ℝ) < Real.log 2 := by
  have h1 : (tail m : ℝ) < tail (m + 1) := by exact_mod_cast tail_strictMono m.lt_succ_self
  have h2 := bars (m + 1) (by omega) (2 * (m + 1)) (by omega)
  have e : Real.log ((2 * (m + 1) : ℕ) : ℝ) = Real.log 2 + Real.log ((m + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Real.log_mul (by norm_num) (by positivity)]
    norm_num
  rw [e] at h2
  have h3 : (tail (m + 1) : ℝ) = ∑ k ∈ Icc (m + 1 + 1) (2 * (m + 1)), 1 / (k : ℝ) := by
    rw [tail]
    push_cast
    rfl
  linarith

/-- The claim `m3`. -/
theorem certificate :
    -- the number of permutations of `2m` points that have no cycle longer than `m`
    (∀ (X : Type*) [Fintype X] [DecidableEq X] (m : ℕ), 1 ≤ m → Fintype.card X = 2 * m →
      (#{s : Perm X | ∀ C ∈ cycles s, #C ≤ m} : ℚ) =
        (2 * m).factorial * (1 - ∑ k ∈ Icc (m + 1) (2 * m), 1 / (k : ℚ))) ∧
    -- the share for `m = 50`
    (0.311 < 1 - ∑ k ∈ Icc (51 : ℕ) 100, 1 / (k : ℚ) ∧ 1 - ∑ k ∈ Icc (51 : ℕ) 100, 1 / (k : ℚ) < 0.312) ∧
    -- the sum grows with `m`, it is smaller than `log 2`, and the share is larger than 0.3
    StrictMono (fun m : ℕ => ∑ k ∈ Icc (m + 1) (2 * m), 1 / (k : ℚ)) ∧
    (∀ m : ℕ, ((∑ k ∈ Icc (m + 1) (2 * m), 1 / (k : ℚ) : ℚ) : ℝ) < Real.log 2) ∧
    (∀ m : ℕ, 0.3 < 1 - ∑ k ∈ Icc (m + 1) (2 * m), 1 / (k : ℚ)) ∧
    -- everybody opens boxes at random
    ((10 : ℚ)⁻¹ ^ 31 < (1 / 2) ^ 100 ∧ (1 / 2 : ℚ) ^ 100 < 10⁻¹ ^ 30) ∧
    (1 / 2 : ℚ) ^ 1000000 < 10⁻¹ ^ 300000 := by
  refine ⟨fun X _ _ m _ hX => noLong m hX, ⟨by decide +kernel, by decide +kernel⟩,
    tail_strictMono, tail_lt_log_two, fun m => ?_, by norm_num, ?_⟩
  · have h : (tail m : ℝ) < ((0.7 : ℚ) : ℝ) := by
      have := tail_lt_log_two m
      have := Real.log_two_lt_d9
      push_cast
      linarith
    have h : tail m < 0.7 := by exact_mod_cast h
    change 0.3 < 1 - tail m
    linarith
  · rw [show 1000000 = 10 * 100000 by norm_num, show 300000 = 3 * 100000 by norm_num, pow_mul,
      pow_mul]
    exact pow_lt_pow_left₀ (by norm_num) (by positivity) (by norm_num)

end Arche.Developments.HundredBoxes.Claim3

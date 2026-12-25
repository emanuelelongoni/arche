import Arche.Lessons.First.W5Near.PowersOfTwo
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Euclidean.Projection
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic
import Mathlib.Topology.Instances.Irrational
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Sequences

set_option autoImplicit false

namespace Arche.Drills.Items.WhatFixedPointsKnow

/-!
Certificates for the drills of
`library/drills/dev.ana.contract.converse.what-fixed-points-know.yaml`.

A map `Shrinks` if any two different points come closer, and it is a contraction if one number `q < 1`
serves for all pairs. The move of a point `x` is the distance `dist x (T x)`.
-/

open Filter Topology Function
open Arche.Lessons.First.W5Near

/-- Any two different points come closer. -/
def Shrinks {X : Type*} [MetricSpace X] (T : X → X) : Prop :=
  ∀ x y, x ≠ y → dist (T x) (T y) < dist x y

/-- `T` is a contraction: one number `q < 1` serves for all pairs of points. -/
def IsContraction {X : Type*} [MetricSpace X] (T : X → X) : Prop :=
  ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ x y, dist (T x) (T y) ≤ q * dist x y

/-- A contraction of a complete space that is not empty has exactly one fixed point. -/
theorem IsContraction.existsUnique {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {T : X → X} (h : IsContraction T) : ∃! p, T p = p := by
  obtain ⟨q, h0, h1, h⟩ := h
  have hc : ContractingWith ⟨q, h0⟩ T := ⟨h1, LipschitzWith.of_dist_le_mul h⟩
  exact ⟨_, hc.fixedPoint_isFixedPt, fun _ hy => hc.fixedPoint_unique hy⟩

/-! ### Everybody changes places -/

/-- Drill `dev.ana.contract.converse.what-fixed-points-know/all-different`. The chairs are the points of
a finite metric space with at least two points, and the person on `x` goes to `T x`. If any two people
come closer, they cannot all be on different chairs: two of them are on the same chair. The steps of the
explanation: if all chairs were different, every chair would be taken again; some two chairs are as far
apart as any two are; and the two people who now stand on two different chairs were farther apart before.
In every such hall the hypothesis can be met, for instance if all go to one chair. -/
theorem all_different :
    (∀ (K : Type*) [MetricSpace K] [Finite K] [Nontrivial K] (T : K → K), Shrinks T →
      ¬ Injective T ∧ ∃ x y, x ≠ y ∧ T x = T y) ∧
    (∀ (K : Type*) [Finite K] (T : K → K), Injective T → Surjective T) ∧
    (∀ (K : Type*) [MetricSpace K] [Finite K] [Nontrivial K],
      ∃ a b : K, a ≠ b ∧ ∀ x y : K, dist x y ≤ dist a b) ∧
    (∀ (K : Type*) [MetricSpace K] (T : K → K), Shrinks T → ∀ x y, T x ≠ T y →
      dist (T x) (T y) < dist x y) ∧
    (∀ (K : Type*) [MetricSpace K] (c : K), Shrinks fun _ : K => c) := by
  have far : ∀ (K : Type _) [MetricSpace K] [Finite K] [Nontrivial K],
      ∃ a b : K, a ≠ b ∧ ∀ x y : K, dist x y ≤ dist a b := by
    intro K _ _ _
    obtain ⟨⟨a, b⟩, h⟩ := Finite.exists_max fun p : K × K => dist p.1 p.2
    obtain ⟨u, v, huv⟩ := exists_pair_ne K
    exact ⟨a, b, dist_pos.1 ((dist_pos.2 huv).trans_le (h (u, v))), fun x y => h (x, y)⟩
  refine ⟨fun K _ _ _ T hT => ?_, fun K _ T h => Finite.surjective_of_injective h, ?_,
    fun K _ T hT x y h => hT x y fun e => h (e ▸ rfl), fun K _ c x y h => ?_⟩
  · have no : ¬ Injective T := fun hi => by
      obtain ⟨u, v, huv⟩ := exists_pair_ne K
      obtain ⟨⟨a, b⟩, h⟩ := Finite.exists_max fun p : K × K => dist p.1 p.2
      have hab : a ≠ b := dist_pos.1 ((dist_pos.2 huv).trans_le (h (u, v)))
      obtain ⟨x, rfl⟩ := Finite.surjective_of_injective hi a
      obtain ⟨y, rfl⟩ := Finite.surjective_of_injective hi b
      exact (hT x y fun e => hab (e ▸ rfl)).not_ge (h (x, y))
    refine ⟨no, ?_⟩
    simp only [Injective, not_forall] at no
    obtain ⟨x, y, h, hne⟩ := no
    exact ⟨x, y, hne, h⟩
  · exact far
  · rw [dist_self]
    exact dist_pos.2 h

/-- The five chairs. -/
def chairs : Finset ℕ := {0, 1, 3, 7, 15}

/-- The person on the chair `n` goes to the largest chair that is not above `n/2`. -/
def Halve (T : ℕ → ℕ) : Prop :=
  ∀ n ∈ chairs, IsGreatest {c : ℕ | c ∈ chairs ∧ (c : ℝ) ≤ (n : ℝ) / 2} (T n)

/-- Where the five people go. -/
def seat (n : ℕ) : ℕ := if n = 15 then 7 else if n = 7 then 3 else if n = 3 then 1 else 0

theorem halve_seat : Halve seat := by
  intro n hn
  simp only [chairs, Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl <;>
  · refine ⟨⟨by decide, by norm_num [seat]⟩, ?_⟩
    rintro c ⟨hc, h⟩
    simp only [chairs, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;>
      first | (norm_num [seat]; done) | (norm_num at h)

/-- Drill `dev.ana.contract.converse.what-fixed-points-know/who-moves-least`. The rule can be followed in
one way only: `15` goes to `7`, `7` to `3`, `3` to `1`, `1` to `0`, and `0` stays. The moves from `15`,
`7` and `1` are `8`, `4` and `1`, the move from `3` is `2`, and that from `0` is `0`. Whoever moves goes to
a chair whose owner moves less. -/
theorem who_moves_least :
    (∃ T, Halve T) ∧ ∀ T, Halve T →
      (|(15 : ℝ) - T 15| = 8 ∧ |(7 : ℝ) - T 7| = 4 ∧ |(1 : ℝ) - T 1| = 1) ∧
      (T 15 = 7 ∧ T 7 = 3 ∧ T 3 = 1 ∧ T 1 = 0 ∧ T 0 = 0) ∧
      (|(3 : ℝ) - T 3| = 2 ∧ |(0 : ℝ) - T 0| = 0) ∧
      ∀ n ∈ chairs, T n ≠ n → T n ∈ chairs ∧ |(T n : ℝ) - T (T n)| < |(n : ℝ) - T n| := by
  refine ⟨⟨seat, halve_seat⟩, fun T hT => ?_⟩
  have e : ∀ n ∈ chairs, T n = seat n := fun n hn => (hT n hn).unique (halve_seat n hn)
  have e15 : T 15 = 7 := e 15 (by decide)
  have e7 : T 7 = 3 := e 7 (by decide)
  have e3 : T 3 = 1 := e 3 (by decide)
  have e1 : T 1 = 0 := e 1 (by decide)
  have e0 : T 0 = 0 := e 0 (by decide)
  refine ⟨?_, ⟨e15, e7, e3, e1, e0⟩, ?_, fun n hn hne => ⟨(hT n hn).1.1, ?_⟩⟩
  · rw [e15, e7, e1]; norm_num
  · rw [e3, e0]; norm_num
  · simp only [chairs, Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl
    · exact absurd e0 hne
    · rw [e1, e0]; norm_num
    · rw [e3, e1]; norm_num
    · rw [e7, e3]; norm_num
    · rw [e15, e7]; norm_num

/-! ### Is there a least? -/

/-- The numbers `1, 1/2, 1/3, …`, numbered from `0`. -/
noncomputable def unitFrac (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem unitFrac_lim : Tendsto unitFrac atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

/-- Drill `dev.ana.contract.converse.what-fixed-points-know/which-compact`. A set is compact if every
sequence in it has a subsequence that converges to a point of the set (`IsSeqCompact`); for sets of real
numbers this is the same as compactness by open covers. The numbers with `x² ≤ 2` (option 0) and
`1, 1/2, 1/3, …` together with `0` (option 3) are compact, `0 < x ≤ 1` and the integers are not. Every
subsequence of `1, 1/2, 1/3, …` tends to `0`, no subsequence of `1, 2, 3, …` converges, and a sequence in
the last set takes one value infinitely often or has a subsequence that tends to `0`. The first set is
the interval from `-√2` to `√2` with both ends, and it is closed and bounded. -/
theorem which_compact :
    (IsSeqCompact {x : ℝ | x ^ 2 ≤ 2} ∧ ¬ IsSeqCompact (Set.Ioc (0 : ℝ) 1) ∧
      ¬ IsSeqCompact (Set.range ((↑) : ℤ → ℝ)) ∧ IsSeqCompact (insert 0 (Set.range unitFrac))) ∧
    (∀ s : Set ℝ, IsCompact s ↔ IsSeqCompact s) ∧
    ((∀ n, unitFrac n ∈ Set.Ioc (0 : ℝ) 1) ∧
      ∀ φ : ℕ → ℕ, StrictMono φ → Tendsto (unitFrac ∘ φ) atTop (𝓝 0)) ∧
    (∀ φ : ℕ → ℕ, StrictMono φ → ¬ ∃ a : ℝ, Tendsto (fun n => (φ n : ℝ) + 1) atTop (𝓝 a)) ∧
    (∀ x : ℕ → ℝ, (∀ n, x n ∈ insert 0 (Set.range unitFrac)) →
      (∃ v, ∃ᶠ n in atTop, x n = v) ∨
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 0)) ∧
    ({x : ℝ | x ^ 2 ≤ 2} = Set.Icc (-√2) √2 ∧ IsClosed {x : ℝ | x ^ 2 ≤ 2} ∧
      Bornology.IsBounded {x : ℝ | x ^ 2 ≤ 2}) := by
  have first : {x : ℝ | x ^ 2 ≤ 2} = Set.Icc (-√2) √2 := by
    ext x
    exact Real.sq_le (by norm_num)
  have mem : ∀ n, unitFrac n ∈ Set.Ioc (0 : ℝ) 1 := fun n => by
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    refine ⟨by unfold unitFrac; positivity, ?_⟩
    rw [unitFrac, div_le_one (by positivity)]
    linarith
  have sub : ∀ φ : ℕ → ℕ, StrictMono φ → Tendsto (unitFrac ∘ φ) atTop (𝓝 0) :=
    fun φ h => unitFrac_lim.comp h.tendsto_atTop
  have far : ∀ φ : ℕ → ℕ, StrictMono φ →
      ¬ ∃ a : ℝ, Tendsto (fun n => (φ n : ℝ) + 1) atTop (𝓝 a) := by
    rintro φ h ⟨a, ha⟩
    have top : Tendsto (fun n => (φ n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp h.tendsto_atTop)
    exact not_tendsto_nhds_of_tendsto_atTop top a ha
  refine ⟨⟨first ▸ isCompact_Icc.isSeqCompact, fun h => ?_, fun h => ?_,
    unitFrac_lim.isCompact_insert_range.isSeqCompact⟩, fun s => isCompact_iff_isSeqCompact,
    ⟨mem, sub⟩, far, fun x hx => ?_,
    first, first ▸ isClosed_Icc, first ▸ Metric.isBounded_Icc _ _⟩
  · obtain ⟨a, ha, φ, hφ, hl⟩ := h mem
    exact ha.1.ne' (tendsto_nhds_unique hl (sub φ hφ))
  · obtain ⟨a, _, φ, hφ, hl⟩ := h (x := fun n : ℕ => (n : ℝ) + 1)
      fun n => ⟨(n : ℤ) + 1, by push_cast; rfl⟩
    exact far φ hφ ⟨a, hl⟩
  · by_cases hv : ∃ v, ∃ᶠ n in atTop, x n = v
    · exact .inl hv
    · right
      simp only [not_exists, not_frequently] at hv
      refine ⟨id, strictMono_id, ?_⟩
      rw [Function.comp_id, Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 unitFrac_lim ε hε
      have ev : ∀ᶠ n in atTop, ∀ i ∈ Set.Iio N, x n ≠ unitFrac i :=
        (eventually_all_finite (Set.finite_Iio N)).2 fun i _ => hv _
      obtain ⟨M, hM⟩ := eventually_atTop.1 ev
      refine ⟨M, fun n hn => ?_⟩
      rcases hx n with h0 | ⟨i, hi⟩
      · rw [h0, dist_self]; exact hε
      · rw [← hi]
        exact hN i (not_lt.1 fun hlt => hM n hn i hlt hi.symm)

/-- The real numbers with `0 < x ≤ 1`. -/
abbrev Unit0 : Type := Set.Ioc (0 : ℝ) 1

/-- The map `x/2` on the numbers with `0 < x ≤ 1`. -/
noncomputable def half (x : Unit0) : Unit0 :=
  ⟨1 / 2 * x, by linarith [x.2.1], by linarith [x.2.1, x.2.2]⟩

theorem half_dist (x y : Unit0) : dist (half x) (half y) = 1 / 2 * dist x y := by
  rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
  change |1 / 2 * (x : ℝ) - 1 / 2 * y| = _
  rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]

theorem half_move (x : Unit0) : dist x (half x) = 1 / 2 * (x : ℝ) := by
  rw [Subtype.dist_eq, Real.dist_eq]
  change |(x : ℝ) - 1 / 2 * x| = _
  rw [abs_of_pos (by linarith [x.2.1])]
  ring

/-- Drill `dev.ana.contract.converse.what-fixed-points-know/no-least`. The map `x/2` on the numbers with
`0 < x ≤ 1` brings any two different points closer and has no fixed point. Its moves are `x/2`. They are
continuous (line 0), but they have no least value (line 1 is the fault): the point `x/2` moves less than
`x`, and the greatest lower bound `0` is no move. The last part says that lines 2 and 3 are right, for
every space and every map that brings any two different points closer: a point that moves goes to a point
that moves less, and a point that moves least is fixed. -/
theorem no_least :
    (Shrinks half ∧ ∀ p, half p ≠ p) ∧
    Continuous (fun x => dist x (half x)) ∧
    (¬ ∃ p, ∀ x, dist p (half p) ≤ dist x (half x)) ∧
    ((∀ x, dist x (half x) = 1 / 2 * (x : ℝ)) ∧
      (∀ x, dist (half x) (half (half x)) < dist x (half x)) ∧
      IsGLB (Set.range fun x => dist x (half x)) 0 ∧ ∀ x, dist x (half x) ≠ 0) ∧
    (∀ (X : Type*) [MetricSpace X] (T : X → X), Shrinks T →
      (∀ p, T p ≠ p → dist (T p) (T (T p)) < dist p (T p)) ∧
      ∀ p, (∀ x, dist p (T p) ≤ dist x (T x)) → T p = p) := by
  have shr : Shrinks half := fun x y hxy => by
    rw [half_dist]
    linarith [dist_pos.2 hxy]
  have ne : ∀ x, dist x (half x) ≠ 0 := fun x => by
    rw [half_move]
    linarith [x.2.1]
  have less : ∀ x, dist (half x) (half (half x)) < dist x (half x) := fun x =>
    shr _ _ fun h => ne x (dist_eq_zero.2 h)
  refine ⟨⟨shr, fun p h => ne p (by rw [h, dist_self])⟩, ?_,
    fun ⟨p, hp⟩ => (less p).not_ge (hp _), ⟨half_move, less, ⟨?_, fun b hb => ?_⟩, ne⟩,
    fun X _ T hT => ?_⟩
  · simp only [half_move]
    fun_prop
  · rintro _ ⟨x, rfl⟩
    exact dist_nonneg
  · refine ge_of_tendsto' unitFrac_lim fun n => ?_
    have h0 : 0 < unitFrac n := by unfold unitFrac; positivity
    have h1 : unitFrac n ≤ 1 := by
      rw [unitFrac, div_le_one (by positivity)]
      linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    have := (hb ⟨⟨unitFrac n, h0, h1⟩, rfl⟩).trans_eq (half_move _)
    change b ≤ 1 / 2 * unitFrac n at this
    linarith
  · have step : ∀ p, T p ≠ p → dist (T p) (T (T p)) < dist p (T p) := fun p h => hT _ _ h.symm
    exact ⟨step, fun p hp => by_contra fun h => (step p h).not_ge (hp _)⟩

/-- The numbers with `0 ≤ x ≤ 1`. -/
abbrev Unit01 : Type := Set.Icc (0 : ℝ) 1

/-- The map `x - x²/2` on the numbers with `0 ≤ x ≤ 1`. -/
noncomputable def creep (x : Unit01) : Unit01 :=
  ⟨x - 1 / 2 * (x : ℝ) ^ 2, by nlinarith [x.2.1, x.2.2], by nlinarith [x.2.1, x.2.2]⟩

theorem creep_val (x : Unit01) : (creep x : ℝ) = x - 1 / 2 * (x : ℝ) ^ 2 := rfl

/-- The point `0`. -/
def zero01 : Unit01 := ⟨0, by norm_num, by norm_num⟩

/-- Drill `dev.ana.contract.converse.what-fixed-points-know/creeping`. For `T(x) = x - x²/2` on the
compact set of the numbers with `0 ≤ x ≤ 1`, any two different points come closer (option 0), `T` is no
contraction (option 1 is false), `T` has exactly one fixed point (option 2), which is `0`, and two steps
of `T` are no contraction (option 3 is false). The explanation: the factor for `x ≠ y` is
`1 - (x + y)/2`, between `0` and `1`; the factors for `y` and `0` after one step and after two steps tend
to `1` when `y` tends to `0`. -/
theorem creeping :
    (Shrinks creep ∧ ¬ IsContraction creep ∧ (∃! p, creep p = p) ∧
      ¬ IsContraction (creep ∘ creep)) ∧
    (CompactSpace Unit01 ∧ creep zero01 = zero01) ∧
    (∀ x y : Unit01, (creep x : ℝ) - creep y = (x - y) * (1 - ((x : ℝ) + y) / 2) ∧
      (x ≠ y → 0 < 1 - ((x : ℝ) + y) / 2 ∧ 1 - ((x : ℝ) + y) / 2 < 1)) ∧
    (∀ y : Unit01, dist (creep (creep y)) (creep (creep zero01)) =
      (1 - (y : ℝ) / 2) * (1 - (creep y : ℝ) / 2) * dist y zero01) ∧
    (Tendsto (fun y : Unit01 => 1 - (y : ℝ) / 2) (𝓝 zero01) (𝓝 1) ∧
      Tendsto (fun y : Unit01 => (1 - (y : ℝ) / 2) * (1 - (creep y : ℝ) / 2))
        (𝓝 zero01) (𝓝 1)) := by
  have hz : creep zero01 = zero01 := Subtype.ext (by simp [creep_val, zero01])
  have fac : ∀ x y : Unit01, (creep x : ℝ) - creep y = (x - y) * (1 - ((x : ℝ) + y) / 2) :=
    fun x y => by rw [creep_val, creep_val]; ring
  have br : ∀ x y : Unit01, x ≠ y → 0 < 1 - ((x : ℝ) + y) / 2 ∧ 1 - ((x : ℝ) + y) / 2 < 1 := by
    intro x y h
    have h' : (x : ℝ) ≠ y := fun e => h (Subtype.ext e)
    have := x.2.1; have := x.2.2; have := y.2.1; have := y.2.2
    rcases lt_or_gt_of_ne h' with h | h <;> constructor <;> linarith
  have d0 : ∀ y : Unit01, dist y zero01 = y := fun y => by
    rw [Subtype.dist_eq, Real.dist_eq]
    change |(y : ℝ) - 0| = y
    rw [sub_zero, abs_of_nonneg y.2.1]
  have one : ∀ y : Unit01, dist (creep y) (creep zero01) = (1 - (y : ℝ) / 2) * y := fun y => by
    rw [hz, d0, creep_val]; ring
  have two : ∀ y : Unit01, dist (creep (creep y)) (creep (creep zero01)) =
      (1 - (y : ℝ) / 2) * (1 - (creep y : ℝ) / 2) * dist y zero01 := fun y => by
    rw [hz, one, d0, creep_val y]; ring
  have cont : Continuous fun y : Unit01 => (creep y : ℝ) := by
    simp only [creep_val]; fun_prop
  refine ⟨⟨fun x y h => ?_, ?_, ⟨zero01, hz, fun y hy => ?_⟩, ?_⟩, ⟨inferInstance, hz⟩,
    fun x y => ⟨fac x y, br x y⟩, two, ?_, ?_⟩
  · have hne : (x : ℝ) - y ≠ 0 := sub_ne_zero.2 fun e => h (Subtype.ext e)
    rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq, fac, abs_mul,
      abs_of_pos (br x y h).1]
    exact mul_lt_of_lt_one_right (abs_pos.2 hne) (br x y h).2
  · rintro ⟨q, h0, h1, h⟩
    have := h ⟨1 - q, by linarith, by linarith⟩ zero01
    rw [one, d0] at this
    have := le_of_mul_le_mul_right this (by linarith : 0 < 1 - q)
    linarith
  · have h := congrArg Subtype.val hy
    rw [creep_val] at h
    have : (y : ℝ) = 0 := by
      have : (y : ℝ) ^ 2 = 0 := by linarith
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    exact Subtype.ext this
  · rintro ⟨q, h0, h1, h⟩
    have h2 := h ⟨1 - q, by linarith, by linarith⟩ zero01
    rw [comp_apply, comp_apply, two, d0] at h2
    have h3 := le_of_mul_le_mul_right h2 (by linarith : 0 < 1 - q)
    rw [creep_val] at h3
    change (1 - (1 - q) / 2) * (1 - ((1 - q) - 1 / 2 * (1 - q) ^ 2) / 2) ≤ q at h3
    nlinarith [pow_pos (by linarith : 0 < 1 - q) 2, pow_pos (by linarith : 0 < 1 - q) 3,
      mul_nonneg h0 (sq_nonneg (1 - q))]
  · have c : Continuous fun y : Unit01 => 1 - (y : ℝ) / 2 := by fun_prop
    have := c.tendsto zero01
    simpa [zero01] using this
  · have c : Continuous fun y : Unit01 => (1 - (y : ℝ) / 2) * (1 - (creep y : ℝ) / 2) :=
      (by fun_prop : Continuous fun y : Unit01 => 1 - (y : ℝ) / 2).mul
        (continuous_const.sub (cont.div_const 2))
    have := c.tendsto zero01
    rw [hz] at this
    simpa [zero01] using this

/-- A space with two points, `0` and `1`, at the distance `1`. -/
abbrev TwoPoints : Type := {n : ℤ // n = 0 ∨ n = 1}

/-- The map that exchanges the two points. -/
def exchange (n : TwoPoints) : TwoPoints := ⟨1 - n, by have := n.2; omega⟩

/-- Drill `dev.ana.contract.converse.what-fixed-points-know/not-farther`. It is not true that every map
of a compact space, not empty, that makes no distance larger has a fixed point. The exchange of two points
keeps the distance and leaves nobody alone. So does every turn of the circle that is not the identity,
and it is continuous. In general there is always a point that moves least, and its image moves just as
far. -/
theorem not_farther :
    (¬ ∀ (K : Type) [MetricSpace K] [CompactSpace K] [Nonempty K] (T : K → K),
      (∀ x y, dist (T x) (T y) ≤ dist x y) → ∃ p, T p = p) ∧
    (Nat.card TwoPoints = 2 ∧ (∀ x y, dist (exchange x) (exchange y) = dist x y) ∧
      ∀ p, exchange p ≠ p) ∧
    (CompactSpace Circle ∧ ∀ a : Circle, a ≠ 1 → Continuous (fun z => a * z) ∧
      (∀ x y : Circle, dist (a * x) (a * y) = dist x y) ∧ ∀ p : Circle, a * p ≠ p) ∧
    (∀ (K : Type*) [MetricSpace K] [CompactSpace K] [Nonempty K] (T : K → K),
      (∀ x y, dist (T x) (T y) ≤ dist x y) →
      ∃ p, (∀ x, dist p (T p) ≤ dist x (T x)) ∧ dist (T p) (T (T p)) = dist p (T p)) := by
  have keep : ∀ x y, dist (exchange x) (exchange y) = dist x y := fun x y => by
    rw [Subtype.dist_eq, Subtype.dist_eq]
    exact dist_sub_left 1 (x : ℤ) y
  have none : ∀ p, exchange p ≠ p := fun p h => by
    have : 1 - (p : ℤ) = p := congrArg Subtype.val h
    omega
  have fin : Finite TwoPoints :=
    Set.Finite.to_subtype (s := {n : ℤ | n = 0 ∨ n = 1}) (Set.toFinite {0, 1})
  have ne : Nonempty TwoPoints := ⟨⟨0, .inl rfl⟩⟩
  refine ⟨fun h => ?_, ⟨?_, keep, none⟩, ⟨inferInstance, fun a ha => ⟨by fun_prop, fun x y => ?_,
    fun p h => ha (mul_eq_right.1 h)⟩⟩, fun K _ _ _ T hT => ?_⟩
  · obtain ⟨p, hp⟩ := h TwoPoints exchange fun x y => (keep x y).le
    exact none p hp
  · exact Set.ncard_pair (show (0 : ℤ) ≠ 1 by norm_num)
  · change dist ((a * x : Circle) : ℂ) ((a * y : Circle) : ℂ) = dist (x : ℂ) y
    rw [Circle.coe_mul, Circle.coe_mul, dist_eq_norm, ← mul_sub, norm_mul, Circle.norm_coe, one_mul,
      dist_eq_norm]
  · have hc : Continuous T := (LipschitzWith.mk_one hT).continuous
    obtain ⟨p, _, hp⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
      (continuous_id.dist hc).continuousOn
    have hp' : ∀ x, dist p (T p) ≤ dist x (T x) := fun x => hp (Set.mem_univ x)
    exact ⟨p, hp', le_antisymm (hT _ _) (hp' _)⟩

/-! ### Finding a hole -/

/-- The term `x_n = 1/2^n`. -/
noncomputable def term (n : ℕ) : ℝ := 1 / 2 ^ n

theorem term_pos (n : ℕ) : 0 < term n := by unfold term; positivity

theorem term_succ (n : ℕ) : term (n + 1) = term n / 2 := by
  unfold term; rw [pow_succ]; field_simp

theorem term_le_iff (m n : ℕ) : term m ≤ term n ↔ n ≤ m := by
  unfold term
  rw [one_div_le_one_div (by positivity) (by positivity)]
  exact pow_le_pow_iff_right₀ one_lt_two

theorem term_lim : Tendsto term atTop (𝓝 0) := by
  have := PowersOfTwo.inv_pow_lim (b := 2) (by norm_num)
  exact this.congr fun n => (one_div _).symm

/-- The least upper bound of the distances of the terms from `x_k` on is `1/2^k`, and no distance
reaches it. -/
theorem tail (k : ℕ) :
    IsLUB {r | ∃ i ≥ k, ∃ j ≥ k, r = |term i - term j|} (term k) ∧
      ∀ i ≥ k, ∀ j ≥ k, |term i - term j| < term k := by
  have lt : ∀ i ≥ k, ∀ j ≥ k, |term i - term j| < term k := fun i hi j hj => by
    have := term_pos i; have := term_pos j
    have := (term_le_iff i k).2 hi; have := (term_le_iff j k).2 hj
    rw [abs_lt]; constructor <;> linarith
  refine ⟨⟨?_, fun b hb => ?_⟩, lt⟩
  · rintro _ ⟨i, hi, j, hj, rfl⟩
    exact (lt i hi j hj).le
  · have l : Tendsto (fun m => |term k - term (k + m)|) atTop (𝓝 (term k)) := by
      have h1 : Tendsto (fun m => term (k + m)) atTop (𝓝 0) :=
        term_lim.comp (tendsto_atTop_mono (fun m => Nat.le_add_left m k) tendsto_id)
      have := (h1.const_sub (term k)).abs
      rwa [sub_zero, abs_of_pos (term_pos k)] at this
    exact le_of_tendsto' l fun m => hb ⟨k, le_rfl, k + m, Nat.le_add_right k m, rfl⟩

/-- Drill `dev.ana.contract.converse.what-fixed-points-know/how-far-to-jump`. `ρ_n = 1/2^{n+1}` is the
distance from `x_n` to `x_{n+1}`, and every other term is farther away. For every `n ≥ 1` the first `k`
such that any two of the terms from `x_k` on are at most `ρ_n/2` apart is `n + 2`; so it is `3`, `4`, `7`
for `n = 1, 2, 5`. The terms from `x_k` on lie between `0` and `1/2^k`, and the least upper bound of their
distances is `1/2^k`, which is not reached; so the condition is `1/2^k ≤ ρ_n/2 = 1/2^{n+2}`, that is
`k ≥ n + 2`. The jump from `x_n` to `x_{n+2}` divides by `4`, and that to the next term divides by `2`,
so it halves the distances too. The last part says that the rule is safe: in every metric space, if all
other terms are at least `ρ_n > 0` away from `x_n`, and any two terms from the place `k_n` on are at most
`ρ_n/2` apart, then the jump from `x_n` to `x_{k_n}` goes ahead and at least halves all distances. For a
Cauchy sequence there is such a place `k_n` for each `n`. -/
theorem how_far_to_jump :
    let ρ : ℕ → ℝ := fun n => 1 / 2 ^ (n + 1)
    let Close : ℕ → ℕ → Prop := fun n k => ∀ i ≥ k, ∀ j ≥ k, |term i - term j| ≤ 1 / 2 * ρ n
    (IsLeast {k | 1 ≤ k ∧ Close 1 k} 3 ∧ IsLeast {k | 1 ≤ k ∧ Close 2 k} 4 ∧
      IsLeast {k | 1 ≤ k ∧ Close 5 k} 7) ∧
    (∀ n ≥ 1, IsLeast {k | 1 ≤ k ∧ Close n k} (n + 2)) ∧
    (∀ n ≥ 1, |term n - term (n + 1)| = ρ n ∧
      ∀ m ≥ 1, m ≠ n → m ≠ n + 1 → ρ n < |term n - term m|) ∧
    (∀ k, (∀ i ≥ k, 0 < term i ∧ term i ≤ 1 / 2 ^ k) ∧
      IsLUB {r | ∃ i ≥ k, ∃ j ≥ k, r = |term i - term j|} (1 / 2 ^ k) ∧
      ∀ i ≥ k, ∀ j ≥ k, |term i - term j| < 1 / 2 ^ k) ∧
    (∀ n k, (Close n k ↔ (1 / 2 ^ k : ℝ) ≤ 1 / 2 * ρ n) ∧ 1 / 2 * ρ n = 1 / 2 ^ (n + 2) ∧
      (Close n k ↔ n + 2 ≤ k)) ∧
    (∀ n, term (n + 2) = 1 / 4 * term n) ∧
    (∀ n, term (n + 1) = 1 / 2 * term n) ∧
    (∀ (X : Type*) [MetricSpace X] (x : ℕ → X) (r : ℕ → ℝ), (∀ n, 0 < r n) →
      (∀ n m, m ≠ n → r n ≤ dist (x n) (x m)) →
      (CauchySeq x → ∀ n, ∃ k, ∀ i ≥ k, ∀ j ≥ k, dist (x i) (x j) ≤ 1 / 2 * r n) ∧
      ∀ K : ℕ → ℕ, (∀ n, ∀ i ≥ K n, ∀ j ≥ K n, dist (x i) (x j) ≤ 1 / 2 * r n) →
        (∀ n, n < K n) ∧
        ∀ n m, dist (x (K n)) (x (K m)) ≤ 1 / 2 * dist (x n) (x m)) := by
  intro ρ Close
  have hρ : ∀ n, 1 / 2 * ρ n = term (n + 2) := fun n => by
    simp only [ρ, term, pow_succ]; field_simp
  have c1 : ∀ n k, Close n k ↔ term k ≤ 1 / 2 * ρ n := fun n k =>
    ⟨fun h => (tail k).1.2 (by rintro _ ⟨i, hi, j, hj, rfl⟩; exact h i hi j hj),
      fun h i hi j hj => ((tail k).2 i hi j hj).le.trans h⟩
  have c2 : ∀ n k, Close n k ↔ n + 2 ≤ k := fun n k => by rw [c1, hρ, term_le_iff]
  have least : ∀ n, IsLeast {k | 1 ≤ k ∧ Close n k} (n + 2) := fun n =>
    ⟨⟨by omega, (c2 n _).2 le_rfl⟩, fun k hk => (c2 n k).1 hk.2⟩
  have hρ' : ∀ n, ρ n = term n / 2 := fun n => term_succ n
  refine ⟨⟨least 1, least 2, least 5⟩, fun n _ => least n, fun n _ => ⟨?_, fun m _ h1 h2 => ?_⟩,
    fun k => ⟨fun i hi => ⟨term_pos i, (term_le_iff i k).2 hi⟩, tail k⟩,
    fun n k => ⟨c1 n k, hρ n, c2 n k⟩, fun n => ?_, fun n => ?_, fun X _ x r r0 hr =>
    ⟨fun hx n => ?_, fun K hK => ⟨fun n => ?_, fun n m => ?_⟩⟩⟩
  · rw [hρ', term_succ, abs_of_pos (by linarith [term_pos n])]; ring
  · have := term_pos n
    rw [hρ', lt_abs]
    rcases lt_or_gt_of_ne h1 with h | h
    · right
      have h3 := (term_le_iff (m + 1) m).2 (Nat.le_succ m)
      have h4 := (term_le_iff n (m + 1)).2 h
      rw [term_succ] at h4
      linarith
    · left
      have h4 := (term_le_iff m (n + 1 + 1)).2 (by omega)
      rw [term_succ, term_succ] at h4
      linarith
  · rw [term_succ, term_succ]; ring
  · rw [term_succ]; ring
  · obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hx (1 / 2 * r n) (by linarith [r0 n])
    exact ⟨N, fun i hi j hj => (hN i hi j hj).le⟩
  · by_contra h
    have h1 := hK n n (not_lt.1 h) (n + 1) (by omega)
    linarith [hr n (n + 1) (by omega), r0 n]
  · rcases eq_or_ne m n with rfl | hne
    · simp
    · rcases le_total (K n) (K m) with h | h
      · linarith [hK n (K n) le_rfl (K m) h, hr n m hne]
      · linarith [hK m (K n) h (K m) le_rfl, hr m n hne.symm, dist_comm (x n) (x m)]

/-- The space `X` has a closed subset, not empty, with a contraction of this subset into itself that
leaves no point alone. -/
def HasHole (X : Type*) [MetricSpace X] : Prop :=
  ∃ A : Set X, A.Nonempty ∧ IsClosed A ∧ ∃ T : A → A, IsContraction T ∧ ∀ p, T p ≠ p

/-- A complete space has no hole. -/
theorem not_hasHole (X : Type*) [MetricSpace X] [CompleteSpace X] : ¬ HasHole X := by
  rintro ⟨A, ne, cl, T, hT, no⟩
  have : Nonempty A := ne.to_subtype
  have : CompleteSpace A := cl.completeSpace_coe
  obtain ⟨p, hp, _⟩ := hT.existsUnique
  exact no p hp

/-- The real numbers other than `0`. -/
abbrev Punctured : Type := {x : ℝ // x ≠ 0}

/-- The step `x/2` on the numbers with `0 < x ≤ 1` shows the hole at `0`. -/
theorem punctured_hole : HasHole Punctured := by
  have cl : IsClosed {x : Punctured | (0 : ℝ) < x ∧ (x : ℝ) ≤ 1} := by
    have e : {x : Punctured | (0 : ℝ) < x ∧ (x : ℝ) ≤ 1} = Subtype.val ⁻¹' Set.Icc (0 : ℝ) 1 := by
      ext x
      exact ⟨fun h => ⟨h.1.le, h.2⟩, fun h => ⟨lt_of_le_of_ne h.1 x.2.symm, h.2⟩⟩
    rw [e]
    exact isClosed_Icc.preimage continuous_subtypeVal
  refine ⟨{x | (0 : ℝ) < x ∧ (x : ℝ) ≤ 1}, ⟨⟨1, one_ne_zero⟩, one_pos, le_rfl⟩, cl,
    fun x => ⟨⟨1 / 2 * x.1.1, mul_ne_zero (by norm_num) x.1.2⟩, ?_, ?_⟩,
    ⟨1 / 2, by norm_num, by norm_num, fun x y => le_of_eq ?_⟩, fun p h => ?_⟩
  · have := x.2.1
    change (0 : ℝ) < 1 / 2 * x.1.1
    linarith
  · have h0 := x.2.1
    have h1 := x.2.2
    change 1 / 2 * x.1.1 ≤ 1
    linarith
  · change |1 / 2 * x.1.1 - 1 / 2 * y.1.1| = 1 / 2 * |x.1.1 - y.1.1|
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  · have h1 : 1 / 2 * p.1.1 = p.1.1 := congrArg (fun q => q.1.1) h
    have := p.2.1
    linarith

/-- The step `x/2 + 1/x` on the fractions with `1 ≤ x ≤ 2` shows the hole at `√2`. -/
theorem rat_hole : HasHole ℚ := by
  have maps : ∀ x : Set.Icc (1 : ℚ) 2, (x : ℚ) / 2 + 1 / x ∈ Set.Icc (1 : ℚ) 2 := fun x => by
    obtain ⟨x, h1, h2⟩ := x
    have h0 : 0 < x := by linarith
    have e : x / 2 + 1 / x = (x ^ 2 + 2) / (2 * x) := by field_simp
    change x / 2 + 1 / x ∈ _
    rw [e]
    constructor
    · rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (x - 1)]
    · rw [div_le_iff₀ (by positivity)]; nlinarith
  refine ⟨Set.Icc 1 2, ⟨1, by norm_num, by norm_num⟩, isClosed_Icc, fun x => ⟨_, maps x⟩,
    ⟨1 / 2, by norm_num, by norm_num, fun x y => ?_⟩, fun p h => ?_⟩
  · obtain ⟨x, hx, _⟩ := x
    obtain ⟨y, hy, _⟩ := y
    have hx' : (1 : ℝ) ≤ x := by exact_mod_cast hx
    have hy' : (1 : ℝ) ≤ y := by exact_mod_cast hy
    rw [Subtype.dist_eq, Subtype.dist_eq, Rat.dist_eq, Rat.dist_eq]
    push_cast
    have e : ((x : ℝ) / 2 + 1 / x) - (y / 2 + 1 / y) = (1 / 2 - 1 / (x * y)) * (x - y) := by
      have : (x : ℝ) ≠ 0 := by positivity
      have : (y : ℝ) ≠ 0 := by positivity
      field_simp
      ring
    have h1 : 1 ≤ (x : ℝ) * y := one_le_mul_of_one_le_of_one_le hx' hy'
    have h2 : 1 / ((x : ℝ) * y) ≤ 1 := (div_le_one (by positivity)).2 h1
    have h3 : 0 < 1 / ((x : ℝ) * y) := by positivity
    rw [e, abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _)
  · have hp : (p : ℚ) / 2 + 1 / p = p := congrArg Subtype.val h
    have h0 : (p : ℚ) ≠ 0 := (one_pos.trans_le p.2.1).ne'
    have hs : (p : ℚ) * p = 2 := by field_simp at hp; linarith
    refine irrational_sqrt_two ⟨p, ?_⟩
    rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq_of_pos (by exact_mod_cast one_pos.trans_le p.2.1)]
    exact_mod_cast hs

/-- The decimal fraction of `√2` with `n` digits after the point. -/
noncomputable def decimal (n : ℕ) : ℚ := (⌊(10 : ℝ) ^ n * √2⌋ : ℚ) / 10 ^ n

theorem decimal_lim : Tendsto (fun n => (decimal n : ℝ)) atTop (𝓝 √2) := by
  have h := PowersOfTwo.inv_pow_lim (b := 10) (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using h.const_sub √2)
    tendsto_const_nhds (fun n => ?_) fun n => ?_
  · have hp : (0 : ℝ) < 10 ^ n := by positivity
    simp only [decimal]
    push_cast
    rw [le_div_iff₀ hp, sub_mul, inv_mul_cancel₀ hp.ne']
    linarith [Int.sub_one_lt_floor ((10 : ℝ) ^ n * √2)]
  · have hp : (0 : ℝ) < 10 ^ n := by positivity
    simp only [decimal]
    push_cast
    rw [div_le_iff₀ hp]
    linarith [Int.floor_le ((10 : ℝ) ^ n * √2)]

theorem decimal_first : decimal 0 = 1 ∧ decimal 1 = 1.4 ∧ decimal 2 = 1.41 := by
  have h0 := Real.sqrt_nonneg 2
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have lo : (1.41 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hi : √2 < 1.42 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have f0 : ⌊(10 : ℝ) ^ 0 * √2⌋ = 1 := by
    rw [Int.floor_eq_iff]; norm_num at lo hi ⊢
  have f1 : ⌊(10 : ℝ) ^ 1 * √2⌋ = 14 := by
    rw [Int.floor_eq_iff]; norm_num at lo hi ⊢; constructor <;> linarith
  have f2 : ⌊(10 : ℝ) ^ 2 * √2⌋ = 141 := by
    rw [Int.floor_eq_iff]; norm_num at lo hi ⊢; constructor <;> linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [decimal, f0]; norm_num
  · rw [decimal, f1]; norm_num
  · rw [decimal, f2]; norm_num

/-- The numbers `1, 1/2, 1/3, …` in the last space, numbered from `0`. -/
noncomputable def fracs (n : ℕ) : Punctured :=
  ⟨unitFrac n, by unfold unitFrac; positivity⟩

/-- Drill `dev.ana.contract.converse.what-fixed-points-know/which-have-holes`. The quotients of integers
(option 0) and the real numbers other than `0` (option 3) have a closed subset, not empty, with a
contraction into itself that leaves no point alone. The integers and the interval with its ends have
none. The first two are not complete, the other two are, and a complete space never has such a subset. The
decimal fractions `1, 1.4, 1.41, …` of `√2` are a Cauchy sequence of quotients of integers without a limit
among them; `1, 1/2, 1/3, …` is a Cauchy sequence in the last space, it tends to `0` on the line, and has
no limit in the space. Different integers are at least `1` apart. -/
theorem which_have_holes :
    (HasHole ℚ ∧ ¬ HasHole ℤ ∧ ¬ HasHole (Set.Icc (0 : ℝ) 1) ∧ HasHole Punctured) ∧
    (¬ CompleteSpace ℚ ∧ CompleteSpace ℤ ∧ CompleteSpace (Set.Icc (0 : ℝ) 1) ∧
      ¬ CompleteSpace Punctured) ∧
    (∀ (X : Type*) [MetricSpace X], CompleteSpace X → ¬ HasHole X) ∧
    ((decimal 0 = 1 ∧ decimal 1 = 1.4 ∧ decimal 2 = 1.41) ∧ CauchySeq decimal ∧
      Tendsto (fun n => (decimal n : ℝ)) atTop (𝓝 √2) ∧ ¬ ∃ p, Tendsto decimal atTop (𝓝 p)) ∧
    ((∀ n, (fracs n : ℝ) = 1 / ((n : ℝ) + 1)) ∧ CauchySeq fracs ∧
      Tendsto (fun n => (fracs n : ℝ)) atTop (𝓝 0) ∧ ¬ ∃ p, Tendsto fracs atTop (𝓝 p)) ∧
    (∀ m n : ℤ, m ≠ n → 1 ≤ dist m n) := by
  have whole : ∀ (X : Type _) [MetricSpace X], CompleteSpace X → ¬ HasHole X :=
    fun X _ _ => not_hasHole X
  have decC : CauchySeq decimal := by
    have := decimal_lim.cauchySeq
    rw [Metric.cauchySeq_iff] at this ⊢
    simpa only [Rat.dist_eq, Real.dist_eq] using this
  have decN : ¬ ∃ p, Tendsto decimal atTop (𝓝 p) := by
    rintro ⟨p, hp⟩
    have h : Tendsto (fun n => (decimal n : ℝ)) atTop (𝓝 (p : ℝ)) :=
      (Rat.continuous_coe_real.tendsto p).comp hp
    exact irrational_sqrt_two ⟨p, tendsto_nhds_unique h decimal_lim⟩
  have fracC : CauchySeq fracs := by
    have := unitFrac_lim.cauchySeq
    rw [Metric.cauchySeq_iff] at this ⊢
    exact this
  have fracN : ¬ ∃ p, Tendsto fracs atTop (𝓝 p) := by
    rintro ⟨p, hp⟩
    have h : Tendsto unitFrac atTop (𝓝 (p : ℝ)) := (continuous_subtypeVal.tendsto p).comp hp
    exact p.2 (tendsto_nhds_unique h unitFrac_lim)
  refine ⟨⟨rat_hole, not_hasHole ℤ, not_hasHole _, punctured_hole⟩,
    ⟨fun _ => decN (cauchySeq_tendsto_of_complete decC), inferInstance, inferInstance,
      fun _ => fracN (cauchySeq_tendsto_of_complete fracC)⟩, whole,
    ⟨decimal_first, decC, decimal_lim, decN⟩, ⟨fun _ => rfl, fracC, unitFrac_lim, fracN⟩,
    fun m n h => ?_⟩
  rw [Int.dist_eq]
  exact_mod_cast Int.one_le_abs (sub_ne_zero.2 h)

/-! ### Powers and mirrors -/

open Classical in
/-- The map with the value `0` at the fractions and `1` at the other real numbers. -/
noncomputable def jumpy (x : ℝ) : ℝ := if x ∈ Set.range ((↑) : ℚ → ℝ) then 0 else 1

/-- Drill `dev.ana.contract.converse.what-fixed-points-know/need-not-be-continuous`. It is not true that a
map of the real line is continuous if two steps of it are a contraction. The map with the value `0` at the
fractions and `1` elsewhere has only fractions as values, two steps of it send everything to `0`, which is
a contraction with `q = 0`, and it is continuous at no point. Its only fixed point is `0`. -/
theorem need_not_be_continuous :
    (¬ ∀ T : ℝ → ℝ, IsContraction (T ∘ T) → Continuous T) ∧
    ((∀ x, jumpy x ∈ Set.range ((↑) : ℚ → ℝ)) ∧ (∀ x, jumpy (jumpy x) = 0) ∧
      (∀ x y, dist (jumpy (jumpy x)) (jumpy (jumpy y)) ≤ 0 * dist x y)) ∧
    (∀ x, ¬ ContinuousAt jumpy x) ∧
    ∀ p, jumpy p = p ↔ p = 0 := by
  have rat : ∀ q : ℚ, jumpy q = 0 := fun q => ite_eq_left ⟨q, rfl⟩
  have irr : ∀ x, Irrational x → jumpy x = 1 := fun x h => ite_eq_right h
  have val : ∀ x, jumpy x ∈ Set.range ((↑) : ℚ → ℝ) := fun x => by
    by_cases h : x ∈ Set.range ((↑) : ℚ → ℝ)
    · exact ⟨0, by rw [jumpy, ite_eq_left h, Rat.cast_zero]⟩
    · exact ⟨1, by rw [jumpy, ite_eq_right h, Rat.cast_one]⟩
  have two : ∀ x, jumpy (jumpy x) = 0 := fun x => ite_eq_left (val x)
  have con : ∀ x y, dist (jumpy (jumpy x)) (jumpy (jumpy y)) ≤ 0 * dist x y := fun x y => by
    rw [two, two, dist_self, zero_mul]
  have disc : ∀ x, ¬ ContinuousAt jumpy x := by
    intro x h
    obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.1 h (1 / 2) (by norm_num)
    obtain ⟨y, hy, hxy⟩ := dense_irrational.exists_dist_lt x hδ
    obtain ⟨q, hxq⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).exists_dist_lt x hδ
    have h1 := hd (by rwa [dist_comm] : dist y x < δ)
    have h2 := hd (by rwa [dist_comm] : dist (q : ℝ) x < δ)
    rw [irr y hy] at h1
    rw [rat q] at h2
    have := dist_triangle_right (1 : ℝ) 0 (jumpy x)
    rw [dist_zero_right, norm_one] at this
    linarith
  refine ⟨fun h => disc 0 (h jumpy ⟨0, le_rfl, one_pos, con⟩).continuousAt, ⟨val, two, con⟩, disc,
    fun p => ⟨fun h => ?_, ?_⟩⟩
  · rw [← h, ← two p, h, h]
  · rintro rfl
    exact_mod_cast rat 0

/-- The plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- Drill `dev.ana.contract.converse.what-fixed-points-know/on-the-mirror`. For every line `ℓ` of the plane
and every contraction `S` that may be exchanged with the reflection in `ℓ`, there is exactly one fixed
point, and it is on `ℓ` (option 0). So it is never outside `ℓ` and does not depend on `S` in this; and for
each line there is such an `S`. The explanation: whenever `S` has exactly one fixed point `p` and `U` may
be exchanged with `S`, then `Up` is a fixed point of `S` and `Up = p`; and the points that the reflection
leaves alone are the points of `ℓ`. -/
theorem on_the_mirror :
    (∀ (ℓ : AffineSubspace ℝ Plane) [Nonempty ℓ], Module.finrank ℝ ℓ.direction = 1 →
      (∀ S : Plane → Plane, IsContraction S →
        (∀ x, S (EuclideanGeometry.reflection ℓ x) = EuclideanGeometry.reflection ℓ (S x)) →
        (∃! p, S p = p) ∧ ∀ p, S p = p → p ∈ ℓ) ∧
      (∃ S : Plane → Plane, IsContraction S ∧
        ∀ x, S (EuclideanGeometry.reflection ℓ x) = EuclideanGeometry.reflection ℓ (S x)) ∧
      ∀ x, EuclideanGeometry.reflection ℓ x = x ↔ x ∈ ℓ) ∧
    (∀ (X : Type*) (S U : X → X) (p : X), (∀ x, S (U x) = U (S x)) → S p = p →
      S (U p) = U p ∧ ((∀ y, S y = y → y = p) → U p = p)) := by
  refine ⟨fun ℓ _ _ => ⟨fun S hS hU => ?_, ?_, fun x =>
    EuclideanGeometry.reflection_eq_self_iff x⟩, ?_⟩
  · obtain ⟨p, hp, only⟩ := hS.existsUnique
    refine ⟨⟨p, hp, only⟩, fun r hr => (EuclideanGeometry.reflection_eq_self_iff r).1 ?_⟩
    have hr' := only r hr
    subst hr'
    exact only _ (by change S _ = _; rw [hU, hr])
  · obtain ⟨c⟩ := ‹Nonempty ℓ›
    refine ⟨fun _ => c, ⟨0, le_rfl, one_pos, fun x y => by simp⟩, fun x => ?_⟩
    exact ((EuclideanGeometry.reflection_eq_self_iff _).2 c.2).symm
  · intro X S U p h hp
    have : S (U p) = U p := by rw [h, hp]
    exact ⟨this, fun only => only _ this⟩

/-- The map `4/x` on the real numbers other than `0`. -/
noncomputable def fourOver (x : Punctured) : Punctured := ⟨4 / x, div_ne_zero (by norm_num) x.2⟩

/-- The map `-x` on the real numbers other than `0`. -/
def minus (x : Punctured) : Punctured := ⟨-x, neg_ne_zero.2 x.2⟩

/-- The point `2`. -/
def two : Punctured := ⟨2, by norm_num⟩

theorem fourOver_iff (x : Punctured) : x = fourOver x ↔ (x : ℝ) ^ 2 = 4 := by
  have h0 := x.2
  rw [Subtype.ext_iff]
  change (x : ℝ) = 4 / x ↔ _
  rw [eq_div_iff h0, sq]

theorem solutions (x : Punctured) : x = fourOver x ↔ x = two ∨ x = minus two := by
  rw [fourOver_iff, show (4 : ℝ) = 2 ^ 2 by norm_num, sq_eq_sq_iff_eq_or_eq_neg, Subtype.ext_iff,
    Subtype.ext_iff]
  rfl

/-- Drill `dev.ana.contract.converse.what-fixed-points-know/several-solutions`. On the real numbers other
than `0` the maps `S(x) = 4/x` and `U(x) = -x` may be exchanged, but `U` does not leave each solution of
`x = S(x)` alone. The equation says `x² = 4`, the solutions are `2` and `-2`, `U` exchanges them, and it
leaves the set of solutions alone. The last part: that a map leaves a set `A`, not empty, alone says that
it leaves the members alone only if `A` has exactly one member. -/
theorem several_solutions :
    (∀ x, fourOver (minus x) = minus (fourOver x)) ∧
    (¬ ∀ x, x = fourOver x → minus x = x) ∧
    ((∀ x : Punctured, x = fourOver x ↔ (x : ℝ) ^ 2 = 4) ∧
      {x | x = fourOver x} = {two, minus two} ∧ minus two ≠ two ∧ minus (minus two) = two ∧
      minus '' {x | x = fourOver x} = {x | x = fourOver x}) ∧
    (∀ (X : Type*) (A : Set X), A.Nonempty →
      ((∀ U : X → X, U '' A = A → ∀ p ∈ A, U p = p) ↔ ∃ p, A = {p})) := by
  have back : ∀ x, minus (minus x) = x := fun x => Subtype.ext (neg_neg (x : ℝ))
  have comm : ∀ x, fourOver (minus x) = minus (fourOver x) := fun x =>
    Subtype.ext (div_neg (4 : ℝ))
  have ne2 : minus two ≠ two := fun h => by
    have : (-2 : ℝ) = 2 := congrArg Subtype.val h
    norm_num at this
  have keep : ∀ x, x = fourOver x → minus x = fourOver (minus x) := fun x h => by
    rw [comm, ← h]
  refine ⟨comm, fun h => ne2 (h two ((solutions _).2 (.inl rfl))),
    ⟨fourOver_iff, Set.ext solutions, ne2, back two, ?_⟩, fun X A ne => ?_⟩
  · ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact keep y hy
    · exact fun hx => ⟨minus x, keep x hx, back x⟩
  · classical
    constructor
    · intro h
      obtain ⟨p, hp⟩ := ne
      refine ⟨p, Set.eq_singleton_iff_unique_mem.2 ⟨hp, fun r hr => ?_⟩⟩
      have := h (Equiv.swap p r) ?_ p hp
      · rwa [Equiv.swap_apply_left] at this
      · have maps : ∀ x ∈ A, Equiv.swap p r x ∈ A := fun x hx => by
          rw [Equiv.swap_apply_def]
          split_ifs <;> assumption
        ext x
        constructor
        · rintro ⟨y, hy, rfl⟩
          exact maps y hy
        · exact fun hx => ⟨Equiv.swap p r x, maps x hx, by simp⟩
    · rintro ⟨p, rfl⟩ U hU r rfl
      rw [Set.image_singleton] at hU
      exact Set.singleton_injective hU

end Arche.Drills.Items.WhatFixedPointsKnow

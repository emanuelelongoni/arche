import Arche.Lessons.First.W4Topology.Nets
import Mathlib.Analysis.SpecificLimits.Basic

set_option autoImplicit false

/-!
# Nets of real numbers

Certificates for `top.filters.false-bounded-net.witness` and
`x.top.filters.countable-stages.solution`.
-/

namespace Arche.Lessons.First.W4Topology.NetsOfNumbers

open Set Arche.FilterNet Nets

universe w

variable {I : Type w} [Preorder I]

/-- Convergence of a net of real numbers with `ε`. -/
theorem converges_iff_eps (η : I → ℝ) (x : ℝ) :
    Converges η x ↔ ∀ ε > 0, ∃ i, ∀ j ≥ i, |η j - x| < ε := by
  constructor
  · intro h ε hε
    exact h (Metric.ball x ε) Metric.isOpen_ball (Metric.mem_ball_self hε)
  · intro h U hU hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU x hx
    obtain ⟨i, hi⟩ := h ε hε
    exact ⟨i, fun j hj => hball (show |η j - x| < ε from hi j hj)⟩

/-! ### A convergent net that is not bounded -/

/-- The integers with their usual order are a directed set. -/
theorem stages_int : Stages ℤ :=
  ⟨⟨0⟩, fun i j => ⟨max i j, le_max_left _ _, le_max_right _ _⟩⟩

/-- The net `x_n = 2⁻ⁿ` with the integers as stages. -/
noncomputable def halves (n : ℤ) : ℝ := 2 ^ (-n)

/-- For `ε > 0` there is `N` with `0 < x_n < ε` for all `n ≥ N`. -/
theorem halves_small {ε : ℝ} (hε : 0 < ε) : ∃ N : ℤ, ∀ n ≥ N, 0 < halves n ∧ halves n < ε := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨k, fun n hn => ⟨by unfold halves; positivity, ?_⟩⟩
  calc halves n ≤ 2 ^ (-(k : ℤ)) := zpow_le_zpow_right₀ (by norm_num) (neg_le_neg hn)
    _ = (1 / 2 : ℝ) ^ k := by rw [zpow_neg, zpow_natCast, one_div, inv_pow]
    _ < ε := hk

/-- The net converges to `0`. -/
theorem halves_converges : Converges halves 0 := by
  refine (converges_iff_eps _ _).2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := halves_small hε
  refine ⟨N, fun n hn => ?_⟩
  rw [sub_zero, abs_of_pos (hN n hn).1]
  exact (hN n hn).2

/-- `x_{-k} = 2ᵏ`. -/
theorem halves_neg (k : ℕ) : halves (-k) = 2 ^ k := by
  rw [halves, neg_neg, zpow_natCast]

/-- The net is not bounded. -/
theorem halves_unbounded : ¬ ∃ M, ∀ n, |halves n| ≤ M := by
  rintro ⟨M, hM⟩
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt M (by norm_num : (1 : ℝ) < 2)
  have := hM (-k)
  rw [halves_neg] at this
  exact absurd (hk.trans_le (le_abs_self _)) (not_lt.2 this)

/-- What is true: a convergent net of numbers is bounded from some stage on, where its values are
within distance `1` of the limit. -/
theorem bounded_from_some_stage {η : I → ℝ} {x : ℝ} (h : Converges η x) :
    ∃ i, ∀ j ≥ i, |η j - x| < 1 ∧ |η j| ≤ |x| + 1 := by
  obtain ⟨i, hi⟩ := (converges_iff_eps η x).1 h 1 one_pos
  refine ⟨i, fun j hj => ⟨hi j hj, ?_⟩⟩
  linarith [hi j hj, abs_sub_abs_le_abs_sub (η j) x]

/-- Where the argument breaks: it is correct if for each stage only finitely many stages are not
later, because finitely many numbers have a bound. -/
theorem bounded_of_finite_rest (fin : ∀ i : I, {j | ¬ i ≤ j}.Finite) {η : I → ℝ} {x : ℝ}
    (h : Converges η x) : ∃ M, ∀ i, |η i| ≤ M := by
  obtain ⟨i, hi⟩ := bounded_from_some_stage h
  obtain ⟨B, hB⟩ := ((fin i).image fun j => |η j|).bddAbove
  refine ⟨max B (|x| + 1), fun j => ?_⟩
  by_cases hj : i ≤ j
  · exact (hi j hj).2.trans (le_max_right _ _)
  · exact (hB (mem_image_of_mem _ hj)).trans (le_max_left _ _)

/-- So a convergent sequence is bounded. -/
theorem sequence_bounded {η : ℕ → ℝ} {x : ℝ} (h : Converges η x) : ∃ M, ∀ n, |η n| ≤ M :=
  bounded_of_finite_rest (fun i => (finite_lt_nat i).subset fun _ hj => not_le.1 hj) h

/-- Among the integers infinitely many stages are not later than a given one. -/
theorem infinite_rest (i : ℤ) : {j | ¬ i ≤ j}.Infinite :=
  (Iio_infinite i).mono fun _ hj => not_le.2 hj

/-- Certifies `top.filters.false-bounded-net.witness`: the net `2⁻ⁿ` over the integers, the
refutation of the claim, the place where the argument breaks, and what is true. The claim is refuted
for stages in the lowest universe; the two true statements hold in every universe. -/
theorem false_bounded_net :
    (Stages ℤ ∧ Converges halves 0 ∧ (∀ k : ℕ, halves (-k) = 2 ^ k) ∧
      ¬ ∃ M, ∀ n, |halves n| ≤ M) ∧
    (¬ ∀ (I : Type) [Preorder I] (η : I → ℝ), Stages I → (∃ x, Converges η x) →
      ∃ M, ∀ i, |η i| ≤ M) ∧
    ((∀ (η : ℕ → ℝ) (x : ℝ), Converges η x → ∃ M, ∀ n, |η n| ≤ M) ∧
      ∀ i : ℤ, {j | ¬ i ≤ j}.Infinite) ∧
    ∀ (I : Type w) [Preorder I] (η : I → ℝ) (x : ℝ), Stages I → Converges η x →
      ∃ i M, ∀ j ≥ i, |η j| ≤ M := by
  refine ⟨⟨stages_int, halves_converges, halves_neg, halves_unbounded⟩, fun h => ?_,
    ⟨fun _ _ => sequence_bounded, infinite_rest⟩, fun I _ η x _ hx => ?_⟩
  · exact halves_unbounded (h ℤ halves stages_int ⟨0, halves_converges⟩)
  · obtain ⟨i, hi⟩ := bounded_from_some_stage hx
    exact ⟨i, _, fun j hj => (hi j hj).2⟩

/-! ### Increasing nets, and nets whose stages are countable sets -/

/-- Step 1: a nondecreasing net converges to the least upper bound of its values. -/
theorem converges_of_isLUB {η : I → ℝ} (mono : ∀ i j, i ≤ j → η i ≤ η j) {s : ℝ}
    (hs : IsLUB (range η) s) : Converges η s := by
  refine (converges_iff_eps η s).2 fun ε hε => ?_
  obtain ⟨_, ⟨i₀, rfl⟩, hi₀⟩ := (lt_isLUB_iff hs).1 (sub_lt_self s hε)
  refine ⟨i₀, fun i hi => abs_sub_lt_iff.2 ⟨?_, ?_⟩⟩
  · linarith [hs.1 (mem_range_self i)]
  · linarith [mono i₀ i hi]

/-- The set of all countable subsets of `ℝ`, ordered by inclusion. Finite sets are countable. -/
abbrev CountableSets : Type := {C : Set ℝ // C.Countable}

/-- Step 2: it is directed. -/
theorem stages_countable : Stages CountableSets :=
  ⟨⟨⟨∅, countable_empty⟩⟩, fun C C' => ⟨⟨C.1 ∪ C'.1, C.2.union C'.2⟩,
    show C.1 ⊆ C.1 ∪ C'.1 from subset_union_left, show C'.1 ⊆ C.1 ∪ C'.1 from subset_union_right⟩⟩

/-- Step 3: a convergent net over the countable sets is equal to its limit from some stage on. -/
theorem finally_equal {η : CountableSets → ℝ} {x : ℝ} (h : Converges η x) :
    ∃ C, ∀ D ≥ C, η D = x := by
  have each : ∀ n : ℕ, ∃ C, ∀ D ≥ C, |η D - x| < 1 / ((n : ℝ) + 1) := fun n =>
    (converges_iff_eps η x).1 h _ Nat.one_div_pos_of_nat
  choose C hC using each
  let C' : CountableSets := ⟨⋃ n, (C n).1, countable_iUnion fun n => (C n).2⟩
  refine ⟨C', fun D hD => ?_⟩
  have small : ∀ n : ℕ, |η D - x| < 1 / ((n : ℝ) + 1) := fun n =>
    hC n D (show (C n).1 ⊆ D.1 from (subset_iUnion (fun n => (C n).1) n).trans hD)
  by_contra hne
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.2 (sub_ne_zero.2 hne))
  exact lt_asymm hn (small n)

/-- Certifies `x.top.filters.countable-stages.solution`, parts (a) and (b). -/
theorem countable_stages :
    (∀ (I : Type w) [Preorder I] (η : I → ℝ) (M : ℝ), Stages I → (∀ i j, i ≤ j → η i ≤ η j) →
      (∀ i, η i ≤ M) → ∃ s, IsLUB (range η) s ∧ Converges η s) ∧
    Stages CountableSets ∧
    ∀ (η : CountableSets → ℝ) (x : ℝ), Converges η x → ∃ C, ∀ D ≥ C, η D = x := by
  refine ⟨fun I _ η M hI mono hM => ?_, stages_countable, fun _ _ => finally_equal⟩
  obtain ⟨i⟩ := hI.1
  have hs := isLUB_csSup ⟨_, mem_range_self (f := η) i⟩ ⟨M, by rintro _ ⟨j, rfl⟩; exact hM j⟩
  exact ⟨_, hs, converges_of_isLUB mono hs⟩

end Arche.Lessons.First.W4Topology.NetsOfNumbers

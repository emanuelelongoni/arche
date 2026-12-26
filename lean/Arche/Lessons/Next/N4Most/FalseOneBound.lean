import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/-!
Tents that run into the corner: functions on `[0,1]` with a bound at each point and no common bound
(`top.most.false-one-bound.witness`).
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N4Most.FalseOneBound

open Set

/-- The function `f_n (x) = max (0, n - n² |x - 1/n|)`. -/
noncomputable def tent (n : ℕ) (x : ℝ) : ℝ := max 0 (n - (n : ℝ) ^ 2 * |x - 1 / n|)

/-- The set `T` of the functions `f_n` with `n ≥ 1` on `[0,1]`. -/
def tents : Set (Icc (0 : ℝ) 1 → ℝ) := {f | ∃ n : ℕ, 1 ≤ n ∧ f = fun x : Icc (0 : ℝ) 1 => tent n (x : ℝ)}

lemma continuous_tent (n : ℕ) : Continuous (tent n) := by unfold tent; fun_prop

lemma tent_nonneg (n : ℕ) (x : ℝ) : 0 ≤ tent n x := le_max_left _ _

lemma tent_le (n : ℕ) (x : ℝ) : tent n x ≤ n :=
  max_le (Nat.cast_nonneg n) (sub_le_self _ (by positivity))

/-- Outside the interval of length `2/n` around `1/n` the function is `0`. -/
lemma tent_eq_zero {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (h : 1 / (n : ℝ) ≤ |x - 1 / n|) :
    tent n x = 0 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine max_eq_left ?_
  have : (n : ℝ) ^ 2 * (1 / n) ≤ (n : ℝ) ^ 2 * |x - 1 / n| :=
    mul_le_mul_of_nonneg_left h (by positivity)
  have e : (n : ℝ) ^ 2 * (1 / n) = n := by field_simp
  linarith

lemma tent_zero {n : ℕ} (hn : 1 ≤ n) : tent n 0 = 0 :=
  tent_eq_zero hn (by rw [zero_sub, abs_neg]; exact le_abs_self _)

lemma tent_right {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (h : 2 / (n : ℝ) ≤ x) : tent n x = 0 := by
  refine tent_eq_zero hn (le_trans ?_ (le_abs_self _))
  have : 2 / (n : ℝ) = 1 / n + 1 / n := by ring
  linarith

/-- At `1/n` the value is `n`. -/
lemma tent_top (n : ℕ) : tent n (1 / n) = n := by simp [tent]

/-- For `x > 0` a value `f_n (x) ≠ 0` occurs only for `n < 2/x`. -/
lemma lt_of_ne_zero {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) (h : tent n x ≠ 0) :
    (n : ℝ) < 2 / x := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  by_contra hle
  refine h (tent_right hn ?_)
  rw [div_le_iff₀ hn']
  rwa [not_lt, div_le_iff₀ hx, mul_comm] at hle

lemma finite_ne_zero {x : ℝ} (hx : 0 < x) : {n : ℕ | 1 ≤ n ∧ tent n x ≠ 0}.Finite := by
  obtain ⟨k, hk⟩ := exists_nat_ge (2 / x)
  refine (finite_lt_nat k).subset fun n hn => ?_
  exact_mod_cast (lt_of_ne_zero hn.1 hx hn.2).trans_le hk

/-- The numbers `f_n (x)` are bounded for each `x`, because only finitely many are not `0`. -/
lemma bounded_at (x : Icc (0 : ℝ) 1) : ∃ c : ℝ, ∀ f ∈ tents, |f x| ≤ c := by
  rcases x.2.1.eq_or_lt with h | h
  · refine ⟨0, ?_⟩
    rintro _ ⟨n, hn, rfl⟩
    simp [← h, tent_zero hn]
  · obtain ⟨c, hc⟩ := ((finite_ne_zero h).image fun n => |tent n x|).bddAbove
    refine ⟨max 0 c, ?_⟩
    rintro _ ⟨n, hn, rfl⟩
    by_cases h0 : tent n x = 0
    · simp [h0]
    · exact (hc ⟨n, ⟨hn, h0⟩, rfl⟩).trans (le_max_right _ _)

/-- Near `0` there is no bound: every open set that contains `0` has points `1/n` with large `n`. -/
lemma no_bound_near_zero {U : Set (Icc (0 : ℝ) 1)} (hU : IsOpen U)
    (h0 : (⟨0, by simp⟩ : Icc (0 : ℝ) 1) ∈ U) (c : ℝ) : ∃ f ∈ tents, ∃ x ∈ U, c < |f x| := by
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU _ h0
  obtain ⟨n, hn⟩ := exists_nat_gt (max c (max 1 (1 / ε)))
  have hc : c < n := (le_max_left _ _).trans_lt hn
  have h1 : (1 : ℝ) < n := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hn
  have h2 : 1 / ε < n := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hmem : (1 / n : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by positivity, by rw [div_le_one hn0]; exact h1.le⟩
  refine ⟨fun x => tent n x, ⟨n, by exact_mod_cast h1.le, rfl⟩, ⟨1 / n, hmem⟩, hεU ?_, ?_⟩
  · rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg hmem.1]
    exact (one_div_lt hε hn0).1 h2
  · change c < |tent n (1 / n)|
    rw [tent_top, abs_of_pos hn0]
    exact hc

/-- On `(1/2, 1]` all `f_n` with `n ≥ 4` are `0`. -/
lemma zero_on_right {n : ℕ} (hn : 4 ≤ n) {x : ℝ} (hx : 1 / 2 < x) : tent n x = 0 := by
  refine tent_right (by omega) (le_trans ?_ hx.le)
  have : (4 : ℝ) ≤ n := by exact_mod_cast hn
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- The claim that is refuted: on a complete and compact metric space a set of continuous functions
that is bounded at each point has one bound for all points. -/
def Claim : Prop :=
  ∀ (X : Type) [MetricSpace X] [CompleteSpace X] [CompactSpace X] (T : Set (X → ℝ)),
    (∀ f ∈ T, Continuous f) → (∀ x, ∃ c : ℝ, ∀ f ∈ T, |f x| ≤ c) →
      ∃ c : ℝ, ∀ f ∈ T, ∀ x, |f x| ≤ c

/-- `top.most.false-one-bound.witness`. The claim is false, by the functions `f_n` on `[0,1]`: they
are continuous, `f_n` is `0` at `0` and from `2/n` on, at each `x > 0` only finitely many are not
`0`, at each point they are bounded, and `f_n (1/n) = n`. No open set that contains `0` has a bound,
and on `(1/2, 1]` all `f_n` with `n ≥ 4` are `0` and one bound serves for all. -/
theorem false_one_bound :
    ¬ Claim ∧
    (∀ f ∈ tents, Continuous f) ∧
    (∀ n : ℕ, 1 ≤ n → tent n 0 = 0 ∧ (∀ x, 2 / (n : ℝ) ≤ x → tent n x = 0) ∧ tent n (1 / n) = n) ∧
    (∀ x : ℝ, 0 < x → {n : ℕ | 1 ≤ n ∧ tent n x ≠ 0}.Finite) ∧
    (∀ x, ∃ c : ℝ, ∀ f ∈ tents, |f x| ≤ c) ∧
    (∀ U : Set (Icc (0 : ℝ) 1), IsOpen U → (⟨0, by simp⟩ : Icc (0 : ℝ) 1) ∈ U →
      ¬ ∃ c : ℝ, ∀ f ∈ tents, ∀ x ∈ U, |f x| ≤ c) ∧
    (∀ n : ℕ, 4 ≤ n → ∀ x : ℝ, 1 / 2 < x → tent n x = 0) ∧
    (∃ c : ℝ, ∀ f ∈ tents, ∀ x : Icc (0 : ℝ) 1, 1 / 2 < (x : ℝ) → |f x| ≤ c) := by
  have cont : ∀ f ∈ tents, Continuous f := by
    rintro _ ⟨n, -, rfl⟩
    exact (continuous_tent n).comp continuous_subtypeVal
  have near : ∀ U : Set (Icc (0 : ℝ) 1), IsOpen U → (⟨0, by simp⟩ : Icc (0 : ℝ) 1) ∈ U →
      ¬ ∃ c : ℝ, ∀ f ∈ tents, ∀ x ∈ U, |f x| ≤ c := by
    rintro U hU h0 ⟨c, hc⟩
    obtain ⟨f, hf, x, hx, h⟩ := no_bound_near_zero hU h0 c
    exact absurd (hc f hf x hx) (not_le.2 h)
  refine ⟨fun claim => ?_, cont, fun n hn => ⟨tent_zero hn, fun x => tent_right hn, tent_top n⟩,
    fun x => finite_ne_zero, bounded_at, near, fun n hn x => zero_on_right hn, 3, ?_⟩
  · obtain ⟨c, hc⟩ := claim _ tents cont bounded_at
    exact near univ isOpen_univ (mem_univ _) ⟨c, fun f hf x _ => hc f hf x⟩
  · rintro _ ⟨n, hn, rfl⟩ x hx
    change |tent n x| ≤ 3
    rcases le_or_gt 4 n with h | h
    · simp [zero_on_right h hx]
    · rw [abs_of_nonneg (tent_nonneg _ _)]
      exact (tent_le n x).trans (by exact_mod_cast Nat.le_of_lt_succ h)

end Arche.Lessons.Next.N4Most.FalseOneBound

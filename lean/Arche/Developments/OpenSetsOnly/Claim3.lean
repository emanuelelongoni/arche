import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Arche.Developments.OpenSetsOnly.Claim3

/-!
Certificate for the claim `m3` of `dev.top.limits.continuity.open-sets-only`, stated in
the section "What is lost".

The interval `(-1, 1)` is the type `I` of the real numbers strictly between -1 and 1, a space of its
own: a sequence converges in `I` only if the limit is a point of `I`.
-/

/-- The axioms of a distance: `d x y ≥ 0`, it is 0 exactly when `x = y`, it is symmetric, and the
triangle inequality holds. -/
structure IsMetric {X : Type*} (d : X → X → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ d x y
  eq_zero : ∀ x y, d x y = 0 ↔ x = y
  symm : ∀ x y, d x y = d y x
  triangle : ∀ x y z, d x y ≤ d x z + d z y

/-- The ball `B(p, r)`: all points `x` with `d x p < r`. -/
def ball {X : Type*} (d : X → X → ℝ) (p : X) (r : ℝ) : Set X := {x | d x p < r}

/-- A set is open for `d` if it contains with each of its points a ball around it. -/
def IsOpenFor {X : Type*} (d : X → X → ℝ) (U : Set X) : Prop :=
  ∀ p ∈ U, ∃ r > 0, ball d p r ⊆ U

/-- `x` converges to `p` for `d`: each ball around `p` contains all terms from some place on. -/
def ConvergesFor {X : Type*} (d : X → X → ℝ) (x : ℕ → X) (p : X) : Prop :=
  ∀ r > 0, ∃ N, ∀ n ≥ N, x n ∈ ball d p r

/-- `f` is continuous at every point, in the sense of epsilon and delta. -/
def ContinuousFor {X Y : Type*} (d : X → X → ℝ) (e : Y → Y → ℝ) (f : X → Y) : Prop :=
  ∀ p, ∀ ε > 0, ∃ δ > 0, ∀ x, d x p < δ → e (f x) (f p) < ε

/-- `x` is a Cauchy sequence for `d`: for every `ε > 0`, any two terms from some place on are closer
than `ε`. -/
def CauchyFor {X : Type*} (d : X → X → ℝ) (x : ℕ → X) : Prop :=
  ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, d (x m) (x n) < ε

/-- Complete: each Cauchy sequence converges to a point of the space. -/
def CompleteFor {X : Type*} (d : X → X → ℝ) : Prop :=
  ∀ x : ℕ → X, CauchyFor d x → ∃ p, ConvergesFor d x p

/-- Bounded: the distances do not exceed some number. -/
def BoundedFor {X : Type*} (d : X → X → ℝ) : Prop := ∃ C : ℝ, ∀ x y, d x y ≤ C

/-- The interval `(-1, 1)`. -/
abbrev I : Type := {y : ℝ // -1 < y ∧ y < 1}

/-- The usual distance on the real line. -/
def dR (x y : ℝ) : ℝ := |x - y|

/-- The usual distance on the interval. -/
def dI (x y : I) : ℝ := |(x : ℝ) - y|

theorem squeeze_mem (x : ℝ) : -1 < x / (1 + |x|) ∧ x / (1 + |x|) < 1 := by
  have pos : 0 < 1 + |x| := by positivity
  rw [lt_div_iff₀ pos, div_lt_one pos]
  constructor <;> linarith [neg_abs_le x, le_abs_self x]

/-- `h(x) = x / (1 + |x|)`, as a map from the real numbers to the interval. -/
noncomputable def h (x : ℝ) : I := ⟨x / (1 + |x|), squeeze_mem x⟩

/-- The way back, `y / (1 - |y|)`, from the interval to the real numbers. -/
noncomputable def k (y : I) : ℝ := (y : ℝ) / (1 - |(y : ℝ)|)

/-- The distance measured in the interval. -/
noncomputable def dh (x y : ℝ) : ℝ := |x / (1 + |x|) - y / (1 + |y|)|

/-- The sequence 1/2, 2/3, 3/4, ... in the interval. -/
noncomputable def s (n : ℕ) : I :=
  ⟨((n : ℝ) + 1) / (n + 2), by
    have pos : (0 : ℝ) < n + 2 := by positivity
    rw [lt_div_iff₀ pos, div_lt_one pos]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) n]⟩

theorem k_h (x : ℝ) : k (h x) = x := by
  have pos : 0 < 1 + |x| := by positivity
  change x / (1 + |x|) / (1 - |x / (1 + |x|)|) = x
  rw [abs_div, abs_of_pos pos]
  have e : 1 - |x| / (1 + |x|) = 1 / (1 + |x|) := by field_simp; ring
  rw [e]
  field_simp

theorem one_sub_pos (y : I) : 0 < 1 - |(y : ℝ)| := by
  linarith [abs_lt.2 y.2]

theorem h_k (y : I) : h (k y) = y := by
  have pos := one_sub_pos y
  apply Subtype.ext
  change (y : ℝ) / (1 - |(y : ℝ)|) / (1 + |(y : ℝ) / (1 - |(y : ℝ)|)|) = y
  rw [abs_div, abs_of_pos pos]
  have e : 1 + |(y : ℝ)| / (1 - |(y : ℝ)|) = 1 / (1 - |(y : ℝ)|) := by field_simp; ring
  rw [e]
  field_simp

theorem h_continuous : ContinuousFor dR dI h := by
  have c : Continuous h := Continuous.subtype_mk
    (continuous_id.div (continuous_const.add continuous_abs)
      fun x => (by positivity : (0 : ℝ) < 1 + |x|).ne') _
  exact Metric.continuous_iff.1 c

theorem k_continuous : ContinuousFor dI dR k := by
  have c : Continuous k := continuous_subtypeVal.div
    (continuous_const.sub continuous_subtypeVal.abs) fun y => (one_sub_pos y).ne'
  exact Metric.continuous_iff.1 c

/-- Near for `dh` implies near for the usual distance. -/
theorem dR_of_dh (p : ℝ) {r : ℝ} (hr : 0 < r) : ∃ δ > 0, ∀ x, dh x p < δ → dR x p < r := by
  obtain ⟨δ, hδ, H⟩ := k_continuous (h p) r hr
  refine ⟨δ, hδ, fun x hx => ?_⟩
  have := H (h x) hx
  rwa [k_h, k_h] at this

theorem metric_dh : IsMetric dh where
  nonneg x y := abs_nonneg _
  eq_zero x y := by
    constructor
    · intro e
      have : h x = h y := Subtype.ext (sub_eq_zero.1 (abs_eq_zero.1 e))
      rw [← k_h x, this, k_h]
    · rintro rfl
      simp [dh]
  symm x y := abs_sub_comm _ _
  triangle x y z := abs_sub_le _ _ _

theorem dh_nat (m n : ℕ) : dh m n = |1 / (1 + (m : ℝ)) - 1 / (1 + (n : ℝ))| := by
  have hm : (0 : ℝ) < 1 + m := by positivity
  have hn : (0 : ℝ) < 1 + n := by positivity
  unfold dh
  rw [Nat.abs_cast, Nat.abs_cast, abs_sub_comm (1 / (1 + (m : ℝ)))]
  congr 1
  field_simp
  ring

theorem naturals_cauchy : CauchyFor dh fun n : ℕ => (n : ℝ) + 1 := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  have small : ∀ n ≥ N, 0 < 1 / (1 + ((n + 1 : ℕ) : ℝ)) ∧ 1 / (1 + ((n + 1 : ℕ) : ℝ)) < ε := by
    intro n hn
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    refine ⟨by positivity, lt_of_le_of_lt ?_ hN⟩
    apply one_div_le_one_div_of_le (by positivity)
    push_cast
    linarith
  refine ⟨N, fun m hm n hn => ?_⟩
  have e := dh_nat (m + 1) (n + 1)
  push_cast at e
  have a := small m hm
  have b := small n hn
  push_cast at a b
  rw [e, abs_lt]
  constructor <;> linarith [a.1, a.2, b.1, b.2]

theorem naturals_no_limit (p : ℝ) : ¬ ConvergesFor dR (fun n : ℕ => (n : ℝ) + 1) p := by
  intro H
  obtain ⟨N, hN⟩ := H 1 one_pos
  obtain ⟨M, hM⟩ := exists_nat_gt p
  have a : |((max N M : ℕ) : ℝ) + 1 - p| < 1 := hN _ (le_max_left N M)
  have b : (M : ℝ) ≤ (max N M : ℕ) := by exact_mod_cast le_max_right N M
  linarith [(abs_lt.1 a).2]

theorem s_eq (n : ℕ) : s n = h ((n : ℝ) + 1) := by
  apply Subtype.ext
  change ((n : ℝ) + 1) / (n + 2) = ((n : ℝ) + 1) / (1 + |(n : ℝ) + 1|)
  rw [abs_of_pos (by positivity)]
  congr 1
  ring

theorem s_cauchy : CauchyFor dI s := by
  have e : s = fun n : ℕ => h ((n : ℝ) + 1) := funext s_eq
  rw [e]
  exact naturals_cauchy

theorem s_no_limit (p : I) : ¬ ConvergesFor dI s p := by
  intro H
  refine naturals_no_limit (k p) fun r hr => ?_
  obtain ⟨δ, hδ, c⟩ := k_continuous p r hr
  obtain ⟨N, hN⟩ := H δ hδ
  refine ⟨N, fun n hn => ?_⟩
  have := c _ (hN n hn)
  rwa [s_eq, k_h] at this

/-- The claim `m3`. -/
theorem certificate :
    -- `h` is a bijection from the real numbers to the interval, continuous, with the continuous
    -- inverse `k`
    ((∀ x, (h x : ℝ) = x / (1 + |x|)) ∧ (∀ y : I, k y = (y : ℝ) / (1 - |(y : ℝ)|)) ∧
      Function.Bijective h ∧ (∀ x, k (h x) = x) ∧ (∀ y, h (k y) = y) ∧
      ContinuousFor dR dI h ∧ ContinuousFor dI dR k) ∧
    -- the real line is complete and unbounded
    (CompleteFor dR ∧ ¬ BoundedFor dR) ∧
    -- the interval is bounded and not complete
    (BoundedFor dI ∧ ¬ CompleteFor dI) ∧
    -- 1/2, 2/3, 3/4, ... is a Cauchy sequence without a limit in the interval
    ((∀ n : ℕ, (s n : ℝ) = ((n : ℝ) + 1) / (n + 2)) ∧ CauchyFor dI s ∧
      ∀ p : I, ¬ ConvergesFor dI s p) ∧
    -- `dh x y = |h x - h y|` is a metric on the real numbers with the usual open sets
    ((∀ x y, dh x y = |(h x : ℝ) - h y|) ∧ IsMetric dh ∧
      ∀ U : Set ℝ, IsOpenFor dh U ↔ IsOpenFor dR U) ∧
    -- its value for natural numbers
    (∀ m n : ℕ, dh m n = |1 / (1 + (m : ℝ)) - 1 / (1 + (n : ℝ))|) ∧
    -- 1, 2, 3, ... is a Cauchy sequence for `dh`, and converges to no real number, for `dh` and for
    -- the usual distance
    (CauchyFor dh (fun n : ℕ => (n : ℝ) + 1) ∧
      (∀ p : ℝ, ¬ ConvergesFor dh (fun n : ℕ => (n : ℝ) + 1) p) ∧
      ∀ p : ℝ, ¬ ConvergesFor dR (fun n : ℕ => (n : ℝ) + 1) p) := by
  refine ⟨⟨fun _ => rfl, fun _ => rfl, ⟨Function.LeftInverse.injective k_h,
      Function.RightInverse.surjective h_k⟩, k_h, h_k, h_continuous, k_continuous⟩,
    ⟨fun x hx => ?_, ?_⟩, ⟨⟨2, fun x y => ?_⟩, fun H => ?_⟩,
    ⟨fun _ => rfl, s_cauchy, s_no_limit⟩, ⟨fun _ _ => rfl, metric_dh, fun U => ⟨?_, ?_⟩⟩,
    dh_nat, naturals_cauchy, fun p H => ?_, naturals_no_limit⟩
  · have c : CauchySeq x := Metric.cauchySeq_iff.2 hx
    obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete c
    exact ⟨p, Metric.tendsto_atTop.1 hp⟩
  · rintro ⟨C, hC⟩
    have a : |(|C| + 1) - 0| ≤ C := hC (|C| + 1) 0
    rw [sub_zero, abs_of_pos (by positivity)] at a
    linarith [le_abs_self C]
  · have hx := x.2
    have hy := y.2
    exact abs_le.2 ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
  · obtain ⟨p, hp⟩ := H s s_cauchy
    exact s_no_limit p hp
  · intro hU p hp
    obtain ⟨r, hr, H⟩ := hU p hp
    obtain ⟨δ, hδ, c⟩ := h_continuous p r hr
    exact ⟨δ, hδ, fun x hx => H (c x hx)⟩
  · intro hU p hp
    obtain ⟨r, hr, H⟩ := hU p hp
    obtain ⟨δ, hδ, c⟩ := dR_of_dh p hr
    exact ⟨δ, hδ, fun x hx => H (c x hx)⟩
  · refine naturals_no_limit p fun r hr => ?_
    obtain ⟨δ, hδ, c⟩ := dR_of_dh p hr
    obtain ⟨N, hN⟩ := H δ hδ
    exact ⟨N, fun n hn => c _ (hN n hn)⟩

end Arche.Developments.OpenSetsOnly.Claim3

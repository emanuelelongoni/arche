import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# When two distances have the same limits

Certifies `ana.near.same-limits.proof` and `ana.near.false-same-limits.witness`. Two distances live
on one set, so a distance is here a function `d : X → X → ℝ` with the laws of a metric, and balls,
open sets, limits, Cauchy sequences and completeness are written out for `d`.
-/

namespace Arche.Lessons.First.W5Near.SameLimits

open Filter Topology

variable {X : Type*}

/-- The laws of a distance. -/
structure IsDistance (d : X → X → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ d x y
  zero_iff : ∀ x y, d x y = 0 ↔ x = y
  symm : ∀ x y, d x y = d y x
  triangle : ∀ x y z, d x z ≤ d x y + d y z

/-- The ball `B(p,r)` for the distance `d`. -/
def ball (d : X → X → ℝ) (p : X) (r : ℝ) : Set X := {y | d y p < r}

/-- `U` is open for `d`: around each point it contains a ball of positive radius. -/
def OpenFor (d : X → X → ℝ) (U : Set X) : Prop := ∀ p ∈ U, ∃ r > 0, ball d p r ⊆ U

/-- `xₙ → p` for `d`, that is `d(xₙ, p) → 0`. -/
def Lim (d : X → X → ℝ) (x : ℕ → X) (p : X) : Prop := Tendsto (fun n => d (x n) p) atTop (𝓝 0)

/-- `(xₙ)` is a Cauchy sequence for `d`. -/
def IsCauchy (d : X → X → ℝ) (x : ℕ → X) : Prop :=
  ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, d (x m) (x n) < ε

/-- Every Cauchy sequence for `d` has a limit for `d`. -/
def Complete (d : X → X → ℝ) : Prop := ∀ x : ℕ → X, IsCauchy d x → ∃ p, Lim d x p

/-- (a): the same limits. -/
def AgreeOnLimits (d d' : X → X → ℝ) : Prop := ∀ (x : ℕ → X) (p : X), Lim d x p ↔ Lim d' x p

/-- (b): each ball of one distance contains a ball of the other. -/
def SmallBalls (d d' : X → X → ℝ) : Prop :=
  ∀ (p : X), ∀ r > 0, ∃ s > 0, ball d' p s ⊆ ball d p r ∧ ball d p s ⊆ ball d' p r

/-- (c): the same open sets. -/
def SameOpen (d d' : X → X → ℝ) : Prop := ∀ U : Set X, OpenFor d U ↔ OpenFor d' U

variable {d d' : X → X → ℝ}

/-- The members of a sequence with limit `p` lie late in every ball around `p`. -/
theorem lim_iff (hd : IsDistance d) {x : ℕ → X} {p : X} :
    Lim d x p ↔ ∀ r > 0, ∃ N, ∀ n ≥ N, x n ∈ ball d p r := by
  simp only [Lim, ball, Set.mem_ofPred_eq, Metric.tendsto_atTop, Real.dist_eq, sub_zero,
    abs_of_nonneg (hd.nonneg _ _)]

/-- Balls are open. -/
theorem ball_open (hd : IsDistance d) (p : X) (r : ℝ) : OpenFor d (ball d p r) := by
  intro q hq
  refine ⟨r - d q p, sub_pos.2 hq, fun y hy => ?_⟩
  have h1 : d y q < r - d q p := hy
  have h2 := hd.triangle y q p
  change d y p < r
  linarith

/-- Step 1, one inclusion. If the limits for `d'` are limits for `d`, every ball of `d` contains a
ball of `d'` with the same centre: failures for `1, 1/2, 1/3, …` would form a sequence. -/
theorem ball_inside (hd' : IsDistance d') (h : ∀ (x : ℕ → X) (p : X), Lim d' x p → Lim d x p)
    (hd : IsDistance d) (p : X) {r : ℝ} (hr : 0 < r) : ∃ s > 0, ball d' p s ⊆ ball d p r := by
  by_contra hno
  push Not at hno
  have fail : ∀ n : ℕ, ∃ y, y ∈ ball d' p (1 / ((n : ℝ) + 1)) ∧ y ∉ ball d p r := fun n =>
    Set.not_subset.1 (hno _ Nat.one_div_pos_of_nat)
  choose x hx hxr using fail
  have lim' : Lim d' x p :=
    squeeze_zero (fun n => hd'.nonneg _ _) (fun n => (hx n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨N, hN⟩ := (lim_iff hd).1 (h x p lim') r hr
  exact hxr N (hN N le_rfl)

/-- Step 1. (a) implies (b): the smaller of the two radii serves for both inclusions. -/
theorem balls_of_limits (hd : IsDistance d) (hd' : IsDistance d') (h : AgreeOnLimits d d') :
    SmallBalls d d' := by
  intro p r hr
  obtain ⟨s, hs, h1⟩ := ball_inside hd' (fun x p => (h x p).2) hd p hr
  obtain ⟨t, ht, h2⟩ := ball_inside hd (fun x p => (h x p).1) hd' p hr
  exact ⟨min s t, lt_min hs ht, fun y (hy : d' y p < min s t) => h1 (hy.trans_le (min_le_left s t)),
    fun y (hy : d y p < min s t) => h2 (hy.trans_le (min_le_right s t))⟩

/-- Step 2. (b) implies (c). -/
theorem open_of_balls (h : SmallBalls d d') : SameOpen d d' := by
  intro U
  constructor
  · intro hU p hp
    obtain ⟨r, hr, hrU⟩ := hU p hp
    obtain ⟨s, hs, h1, _⟩ := h p r hr
    exact ⟨s, hs, h1.trans hrU⟩
  · intro hU p hp
    obtain ⟨r, hr, hrU⟩ := hU p hp
    obtain ⟨s, hs, _, h2⟩ := h p r hr
    exact ⟨s, hs, h2.trans hrU⟩

/-- Step 3, one direction. The ball `B(p,r)` is open for `d`, so it is open for `d'` and contains a
ball `B'(p,s)`, in which the late members lie. -/
theorem lim_of_open (hd : IsDistance d) (hd' : IsDistance d')
    (h : ∀ U : Set X, OpenFor d U → OpenFor d' U) {x : ℕ → X} {p : X} (hx : Lim d' x p) :
    Lim d x p := by
  refine (lim_iff hd).2 fun r hr => ?_
  have centre : p ∈ ball d p r := by
    change d p p < r
    rwa [(hd.zero_iff p p).2 rfl]
  obtain ⟨s, hs, hsub⟩ := h _ (ball_open hd p r) p centre
  obtain ⟨N, hN⟩ := (lim_iff hd').1 hx s hs
  exact ⟨N, fun n hn => hsub (hN n hn)⟩

/-- Step 3. (c) implies (a). -/
theorem limits_of_open (hd : IsDistance d) (hd' : IsDistance d') (h : SameOpen d d') :
    AgreeOnLimits d d' := fun _ _ =>
  ⟨lim_of_open hd' hd fun U => (h U).2, lim_of_open hd hd' fun U => (h U).1⟩

/-- The distance `min(d,1)`. -/
def cut (d : X → X → ℝ) (x y : X) : ℝ := min (d x y) 1

/-- Step 4. `min(d,1)` is a distance. -/
theorem cut_distance (hd : IsDistance d) : IsDistance (cut d) where
  nonneg x y := le_min (hd.nonneg x y) zero_le_one
  zero_iff x y := by
    rw [← hd.zero_iff x y, cut]
    constructor
    · intro h
      rcases min_choice (d x y) 1 with h1 | h1
      · rwa [h1] at h
      · rw [h1] at h
        exact absurd h one_ne_zero
    · intro h
      rw [h, min_eq_left zero_le_one]
  symm x y := by rw [cut, cut, hd.symm]
  triangle x y z := by
    have n1 : 0 ≤ cut d x y := le_min (hd.nonneg x y) zero_le_one
    have n2 : 0 ≤ cut d y z := le_min (hd.nonneg y z) zero_le_one
    have top : cut d x z ≤ 1 := min_le_right _ _
    rcases le_or_gt 1 (d x y) with h1 | h1
    · have : cut d x y = 1 := min_eq_right h1
      linarith
    · rcases le_or_gt 1 (d y z) with h2 | h2
      · have : cut d y z = 1 := min_eq_right h2
        linarith
      · have e1 : cut d x y = d x y := min_eq_left h1.le
        have e2 : cut d y z = d y z := min_eq_left h2.le
        have e3 : cut d x z ≤ d x z := min_le_left _ _
        have := hd.triangle x y z
        linarith

/-- For `r ≤ 1` the inequalities `d(x,y) < r` and `min(d(x,y),1) < r` say the same. -/
theorem cut_lt_iff {r : ℝ} (hr : r ≤ 1) (x y : X) : cut d x y < r ↔ d x y < r := by
  rw [cut, min_lt_iff]
  exact ⟨fun h => h.resolve_right (not_lt.2 hr), Or.inl⟩

/-- Step 4. `min(d,1)` satisfies (b), with the smaller of `r` and `1` for `s`. -/
theorem cut_balls : SmallBalls d (cut d) := by
  intro p r hr
  refine ⟨min r 1, lt_min hr one_pos, fun y hy => ?_, fun y hy => ?_⟩
  · exact ((cut_lt_iff (min_le_right r 1) y p).1 hy).trans_le (min_le_left _ _)
  · exact ((cut_lt_iff (min_le_right r 1) y p).2 hy).trans_le (min_le_left _ _)

/-- For Cauchy sequences it is enough to consider `ε ≤ 1`. -/
theorem cauchy_small {x : ℕ → X} :
    IsCauchy d x ↔ ∀ ε > 0, ε ≤ 1 → ∃ N, ∀ m ≥ N, ∀ n ≥ N, d (x m) (x n) < ε := by
  refine ⟨fun h ε hε _ => h ε hε, fun h ε hε => ?_⟩
  obtain ⟨N, hN⟩ := h (min ε 1) (lt_min hε one_pos) (min_le_right _ _)
  exact ⟨N, fun m hm n hn => (hN m hm n hn).trans_le (min_le_left _ _)⟩

/-- Step 4. `d` and `min(d,1)` have the same Cauchy sequences. -/
theorem cut_cauchy (x : ℕ → X) : IsCauchy d x ↔ IsCauchy (cut d) x := by
  rw [cauchy_small, cauchy_small]
  refine forall_congr' fun ε => forall_congr' fun _ => forall_congr' fun hε => ?_
  simp only [cut_lt_iff hε]

/-- `ana.near.same-limits.proof`: (a), (b) and (c) are equivalent, and `min(d,1)` is a distance
with these properties, with the same Cauchy sequences as `d` and with values at most `1`. -/
theorem same_limits :
    (∀ d d' : X → X → ℝ, IsDistance d → IsDistance d' →
      [AgreeOnLimits d d', SmallBalls d d', SameOpen d d'].TFAE) ∧
    (∀ d : X → X → ℝ, IsDistance d → IsDistance (cut d) ∧
      (AgreeOnLimits d (cut d) ∧ SmallBalls d (cut d) ∧ SameOpen d (cut d)) ∧
      (∀ x : ℕ → X, IsCauchy d x ↔ IsCauchy (cut d) x) ∧ ∀ x y, cut d x y ≤ 1) := by
  constructor
  · intro d d' hd hd'
    tfae_have 1 → 2 := balls_of_limits hd hd'
    tfae_have 2 → 3 := open_of_balls
    tfae_have 3 → 1 := limits_of_open hd hd'
    tfae_finish
  · intro d hd
    have hc := cut_distance hd
    have hopen := open_of_balls (cut_balls (d := d))
    exact ⟨hc, ⟨limits_of_open hd hc hopen, cut_balls, hopen⟩, cut_cauchy,
      fun _ _ => min_le_right _ _⟩

/-! ### The line squeezed into an interval -/

/-- The map `h(x) = x/(1+|x|)`. -/
noncomputable def squeeze (x : ℝ) : ℝ := x / (1 + |x|)

/-- The map `u ↦ u/(1-|u|)`. For `|u| < 1` it is the inverse of `h`. -/
noncomputable def unsqueeze (u : ℝ) : ℝ := u / (1 - |u|)

/-- The usual distance on the line. -/
def line (x y : ℝ) : ℝ := |x - y|

/-- The distance `|h(x) - h(y)|`. -/
noncomputable def squeezed (x y : ℝ) : ℝ := |squeeze x - squeeze y|

theorem abs_squeeze (x : ℝ) : |squeeze x| = |x| / (1 + |x|) := by
  have : 0 < 1 + |x| := by positivity
  rw [squeeze, abs_div, abs_of_pos this]

theorem abs_squeeze_lt (x : ℝ) : |squeeze x| < 1 := by
  rw [abs_squeeze, div_lt_one (by positivity)]
  linarith

theorem unsqueeze_squeeze (x : ℝ) : unsqueeze (squeeze x) = x := by
  have h : 0 < 1 + |x| := by positivity
  have e : 1 - |x| / (1 + |x|) = 1 / (1 + |x|) := by
    field_simp
    ring
  rw [unsqueeze, abs_squeeze, e, squeeze]
  field_simp

theorem squeeze_unsqueeze {u : ℝ} (hu : |u| < 1) : squeeze (unsqueeze u) = u := by
  have h : 0 < 1 - |u| := by linarith
  have e : 1 + |u| / (1 - |u|) = 1 / (1 - |u|) := by
    field_simp
    ring
  rw [squeeze, unsqueeze, abs_div, abs_of_pos h, e]
  field_simp

theorem squeeze_continuous : Continuous squeeze :=
  continuous_id.div (continuous_const.add continuous_abs) fun x =>
    (by positivity : 0 < 1 + |x|).ne'

/-- The inverse function is continuous at every `u` with `|u| < 1`. -/
theorem unsqueeze_continuousAt {u : ℝ} (hu : |u| < 1) : ContinuousAt unsqueeze u :=
  continuousAt_id.div (continuousAt_const.sub continuous_abs.continuousAt) (by
    have : 0 < 1 - |u| := by linarith
    exact this.ne')

theorem squeeze_injective : Function.Injective squeeze :=
  Function.LeftInverse.injective unsqueeze_squeeze

theorem squeeze_strictMono : StrictMono squeeze := by
  intro x y hxy
  rw [squeeze, squeeze, div_lt_div_iff₀ (by positivity) (by positivity)]
  rcases abs_cases x with ⟨hx, _⟩ | ⟨hx, _⟩ <;> rcases abs_cases y with ⟨hy, _⟩ | ⟨hy, _⟩ <;>
    rw [hx, hy] <;> nlinarith

/-- `h` maps the line onto the open interval of all `u` with `|u| < 1`. -/
theorem squeeze_range : Set.range squeeze = {u | |u| < 1} :=
  Set.Subset.antisymm (Set.range_subset_iff.2 abs_squeeze_lt)
    fun u hu => ⟨unsqueeze u, squeeze_unsqueeze hu⟩

theorem line_distance : IsDistance line where
  nonneg _ _ := abs_nonneg _
  zero_iff _ _ := abs_eq_zero.trans sub_eq_zero
  symm _ _ := abs_sub_comm _ _
  triangle _ _ _ := abs_sub_le _ _ _

/-- `|h(x) - h(y)|` is a distance, because `h` is injective. -/
theorem squeezed_distance : IsDistance squeezed where
  nonneg _ _ := abs_nonneg _
  zero_iff _ _ := (abs_eq_zero.trans sub_eq_zero).trans squeeze_injective.eq_iff
  symm _ _ := abs_sub_comm _ _
  triangle _ _ _ := abs_sub_le _ _ _

theorem lim_line {x : ℕ → ℝ} {p : ℝ} : Lim line x p ↔ Tendsto x atTop (𝓝 p) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [Lim, line, Real.dist_eq]

theorem lim_squeezed {x : ℕ → ℝ} {p : ℝ} :
    Lim squeezed x p ↔ Tendsto (fun n => squeeze (x n)) atTop (𝓝 (squeeze p)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [Lim, squeezed, Real.dist_eq]

/-- The same limits: `h` and its inverse are continuous. -/
theorem line_same_limits : AgreeOnLimits line squeezed := by
  intro x p
  rw [lim_line, lim_squeezed]
  constructor
  · exact fun hx => (squeeze_continuous.tendsto p).comp hx
  · intro hx
    have := (unsqueeze_continuousAt (abs_squeeze_lt p)).tendsto.comp hx
    simpa only [Function.comp_def, unsqueeze_squeeze] using this

/-- The line is complete for the usual distance. -/
theorem line_complete : Complete line := by
  intro x hx
  have hx' : CauchySeq x :=
    Metric.cauchySeq_iff.2 (by simpa only [IsCauchy, line, Real.dist_eq] using hx)
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete hx'
  exact ⟨p, lim_line.2 hp⟩

/-- The sequence `1, 2, 3, …`. -/
def count (n : ℕ) : ℝ := n + 1

/-- `h(count n) = (n+1)/(n+2) → 1`. -/
theorem squeeze_count : Tendsto (fun n => squeeze (count n)) atTop (𝓝 1) := by
  have e : (fun n => squeeze (count n)) = fun n : ℕ => ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) + 1) := by
    funext n
    have : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    rw [squeeze, count, abs_of_nonneg this]
    push_cast
    ring
  rw [e]
  exact (tendsto_natCast_div_add_atTop (1 : ℝ)).comp (tendsto_add_atTop_nat 1)

/-- The sequence `1, 2, 3, …` is a Cauchy sequence for `d'`. -/
theorem count_cauchy : IsCauchy squeezed count := by
  have h := Metric.cauchySeq_iff.1 squeeze_count.cauchySeq
  simpa only [IsCauchy, squeezed, Real.dist_eq] using h

/-- It has no limit for `d'`, because `h` does not take the value `1`. -/
theorem count_no_limit (p : ℝ) : ¬ Lim squeezed count p := by
  intro h
  have one : squeeze p = 1 := tendsto_nhds_unique (lim_squeezed.1 h) squeeze_count
  have := abs_squeeze_lt p
  rw [one, abs_one] at this
  exact lt_irrefl _ this

/-- For the usual distance it is not a Cauchy sequence. -/
theorem count_not_cauchy : ¬ IsCauchy line count := by
  intro h
  obtain ⟨p, hp⟩ := line_complete _ h
  exact count_no_limit p ((line_same_limits _ _).1 hp)

/-- `ana.near.false-same-limits.witness`: on the line the distances `|x-y|` and `|h(x)-h(y)|` have
the same limits, and only the first is complete. The sequence `1, 2, 3, …` is a Cauchy sequence for
the second only, and it has no limit there. Hence the claim is false. -/
theorem same_limits_not_complete :
    (StrictMono squeeze ∧ Continuous squeeze ∧ Set.range squeeze = {u | |u| < 1} ∧
      (∀ x, unsqueeze (squeeze x) = x) ∧ (∀ u, |u| < 1 → squeeze (unsqueeze u) = u) ∧
      ContinuousOn unsqueeze {u | |u| < 1}) ∧
    (IsDistance line ∧ IsDistance squeezed ∧ AgreeOnLimits line squeezed) ∧
    (Complete line ∧ IsCauchy squeezed count ∧ (∀ p, ¬ Lim squeezed count p) ∧
      ¬ Complete squeezed) ∧
    ¬ IsCauchy line count ∧
    ¬ ∀ (X : Type) (d d' : X → X → ℝ), IsDistance d → IsDistance d' → AgreeOnLimits d d' →
      Complete d → Complete d' := by
  have not_complete : ¬ Complete squeezed := fun h =>
    let ⟨p, hp⟩ := h count count_cauchy
    count_no_limit p hp
  exact ⟨⟨squeeze_strictMono, squeeze_continuous, squeeze_range, unsqueeze_squeeze,
      fun _ => squeeze_unsqueeze, fun _ hu => (unsqueeze_continuousAt hu).continuousWithinAt⟩,
    ⟨line_distance, squeezed_distance, line_same_limits⟩,
    ⟨line_complete, count_cauchy, count_no_limit, not_complete⟩, count_not_cauchy,
    fun h => not_complete
      (h ℝ line squeezed line_distance squeezed_distance line_same_limits line_complete)⟩

end Arche.Lessons.First.W5Near.SameLimits

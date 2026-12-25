import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# What sequences see of a map

Certifies `ana.near.sequences.proof`, `ana.near.false-cauchy-kept.witness` and
`ana.near.false-lipschitz.witness`. Continuity and uniform continuity are Mathlib's, written out
with `ε` and `δ` at each use. A Lipschitz map is `∃ L ≥ 0, ∀ x x', d(f x, f x') ≤ L d(x, x')`.
-/

namespace Arche.Lessons.First.W5Near.Maps

open Filter Topology

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- `f` is a Lipschitz map with some constant `L ≥ 0`, as in `ana.near.maps`. -/
def IsLipschitz (f : X → Y) : Prop :=
  ∃ L : ℝ, 0 ≤ L ∧ ∀ x x', dist (f x) (f x') ≤ L * dist x x'

/-- Distances below `1, 1/2, 1/3, …` tend to `0`. -/
theorem tendsto_of_lt_inv {u : ℕ → ℝ} (h0 : ∀ n, 0 ≤ u n) (h : ∀ n : ℕ, u n < 1 / ((n : ℝ) + 1)) :
    Tendsto u atTop (𝓝 0) :=
  squeeze_zero h0 (fun n => (h n).le) tendsto_one_div_add_atTop_nhds_zero_nat

/-- Nonnegative numbers tend to `0` if and only if they are late below every `ε > 0`. -/
theorem tendsto_zero_iff {u : ℕ → ℝ} (h0 : ∀ n, 0 ≤ u n) :
    Tendsto u atTop (𝓝 0) ↔ ∀ ε > 0, ∃ N, ∀ n ≥ N, u n < ε := by
  simp only [Metric.tendsto_atTop, Real.dist_eq, sub_zero, abs_of_nonneg (h0 _)]

/-- Step 1. A map that is continuous at `p` carries sequences with limit `p` to sequences with
limit `f p`. -/
theorem limit_of_continuousAt {f : X → Y} {p : X} (hf : ContinuousAt f p) {x : ℕ → X}
    (hx : Tendsto x atTop (𝓝 p)) : Tendsto (fun n => f (x n)) atTop (𝓝 (f p)) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 hf ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hx δ hδ
  exact ⟨N, fun n hn => h (hN n hn)⟩

/-- Step 2. If `f` is not continuous at `p`, the failures for `δ = 1, 1/2, 1/3, …` form a sequence
with limit `p` whose images do not tend to `f p`. -/
theorem sequence_of_not_continuousAt {f : X → Y} {p : X} (hf : ¬ ContinuousAt f p) :
    ∃ x : ℕ → X, Tendsto x atTop (𝓝 p) ∧ ¬ Tendsto (fun n => f (x n)) atTop (𝓝 (f p)) := by
  have fail : ∃ ε > 0, ∀ δ > 0, ∃ y, dist y p < δ ∧ ε ≤ dist (f y) (f p) := by
    by_contra h
    push Not at h
    refine hf (Metric.continuousAt_iff.2 fun ε hε => ?_)
    obtain ⟨δ, hδ, h'⟩ := h ε hε
    exact ⟨δ, hδ, fun {y} hy => h' y hy⟩
  obtain ⟨ε, hε, h⟩ := fail
  choose x hx hfx using fun n : ℕ => h (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  refine ⟨x, tendsto_iff_dist_tendsto_zero.2 (tendsto_of_lt_inv (fun _ => dist_nonneg) hx), ?_⟩
  intro hlim
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim ε hε
  exact absurd (hN N le_rfl) (not_lt.2 (hfx N))

/-- Step 3, first half. A uniformly continuous map keeps `d(xₙ, yₙ) → 0`. -/
theorem pairs_of_uniform {f : X → Y} (hf : UniformContinuous f) {x y : ℕ → X}
    (h : Tendsto (fun n => dist (x n) (y n)) atTop (𝓝 0)) :
    Tendsto (fun n => dist (f (x n)) (f (y n))) atTop (𝓝 0) := by
  refine (tendsto_zero_iff fun _ => dist_nonneg).2 fun ε hε => ?_
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuous_iff.1 hf ε hε
  obtain ⟨N, hN⟩ := (tendsto_zero_iff fun _ => dist_nonneg).1 h δ hδ
  exact ⟨N, fun n hn => hd (hN n hn)⟩

/-- Step 3, second half. If `f` is not uniformly continuous, the failures for `1, 1/2, 1/3, …`
form two sequences with `d(xₙ, yₙ) → 0` for which `d(f xₙ, f yₙ)` does not tend to `0`. -/
theorem pairs_of_not_uniform {f : X → Y} (hf : ¬ UniformContinuous f) :
    ∃ x y : ℕ → X, Tendsto (fun n => dist (x n) (y n)) atTop (𝓝 0) ∧
      ¬ Tendsto (fun n => dist (f (x n)) (f (y n))) atTop (𝓝 0) := by
  have fail : ∃ ε > 0, ∀ δ > 0, ∃ a b, dist a b < δ ∧ ε ≤ dist (f a) (f b) := by
    by_contra h
    push Not at h
    refine hf (Metric.uniformContinuous_iff.2 fun ε hε => ?_)
    obtain ⟨δ, hδ, h'⟩ := h ε hε
    exact ⟨δ, hδ, fun {a b} hab => h' a b hab⟩
  obtain ⟨ε, hε, h⟩ := fail
  choose x y hxy hfxy using fun n : ℕ => h (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  refine ⟨x, y, tendsto_of_lt_inv (fun _ => dist_nonneg) hxy, fun hlim => ?_⟩
  obtain ⟨N, hN⟩ := (tendsto_zero_iff fun _ => dist_nonneg).1 hlim ε hε
  exact absurd (hN N le_rfl) (not_lt.2 (hfxy N))

/-- Step 4. A uniformly continuous map carries Cauchy sequences to Cauchy sequences. -/
theorem cauchy_of_uniform {f : X → Y} (hf : UniformContinuous f) {x : ℕ → X} (hx : CauchySeq x) :
    CauchySeq fun n => f (x n) := by
  refine Metric.cauchySeq_iff.2 fun ε hε => ?_
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuous_iff.1 hf ε hε
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hx δ hδ
  exact ⟨N, fun m hm n hn => hd (hN m hm n hn)⟩

/-- Step 5. For a map with the Lipschitz constant `L` the number `δ = ε/(L+1)` serves for all
points. In particular `δ` can be taken in proportion to `ε`. -/
theorem lipschitz_delta {f : X → Y} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ x x', dist (f x) (f x') ≤ L * dist x x') {ε : ℝ} (hε : 0 < ε) :
    0 < ε / (L + 1) ∧ ∀ x x', dist x x' < ε / (L + 1) → dist (f x) (f x') < ε := by
  have hδ : 0 < ε / (L + 1) := by positivity
  have small : L * (ε / (L + 1)) < ε := by
    have : (L + 1) * (ε / (L + 1)) = ε := by field_simp
    linarith
  exact ⟨hδ, fun x x' h =>
    ((hf x x').trans (mul_le_mul_of_nonneg_left h.le hL)).trans_lt small⟩

/-- Step 5. A Lipschitz map is uniformly continuous. -/
theorem uniform_of_lipschitz {f : X → Y} (hf : IsLipschitz f) : UniformContinuous f := by
  obtain ⟨L, hL, h⟩ := hf
  exact Metric.uniformContinuous_iff.2 fun ε hε =>
    ⟨ε / (L + 1), (lipschitz_delta hL h hε).1, fun {a b} => (lipschitz_delta hL h hε).2 a b⟩

/-- Step 5. A `δ` that serves for all points serves for each single one. -/
theorem continuousAt_of_uniform {f : X → Y} (hf : UniformContinuous f) (p : X) :
    ContinuousAt f p := by
  refine Metric.continuousAt_iff.2 fun ε hε => ?_
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuous_iff.1 hf ε hε
  exact ⟨δ, hδ, fun {_} hy => hd hy⟩

/-- `ana.near.sequences.proof`: the four parts (a) to (d) of `ana.near.sequences`. -/
theorem sequences (f : X → Y) :
    (∀ p, ContinuousAt f p ↔ ∀ x : ℕ → X, Tendsto x atTop (𝓝 p) →
      Tendsto (fun n => f (x n)) atTop (𝓝 (f p))) ∧
    (UniformContinuous f ↔ ∀ x y : ℕ → X, Tendsto (fun n => dist (x n) (y n)) atTop (𝓝 0) →
      Tendsto (fun n => dist (f (x n)) (f (y n))) atTop (𝓝 0)) ∧
    (UniformContinuous f → ∀ x : ℕ → X, CauchySeq x → CauchySeq fun n => f (x n)) ∧
    (IsLipschitz f → UniformContinuous f) ∧ (UniformContinuous f → ∀ p, ContinuousAt f p) := by
  refine ⟨fun p => ⟨fun hf x hx => limit_of_continuousAt hf hx, fun h => ?_⟩,
    ⟨fun hf x y => pairs_of_uniform hf, fun h => ?_⟩, fun hf x hx => cauchy_of_uniform hf hx,
    uniform_of_lipschitz, continuousAt_of_uniform⟩
  · by_contra hf
    obtain ⟨x, hx, hfx⟩ := sequence_of_not_continuousAt hf
    exact hfx (h x hx)
  · by_contra hf
    obtain ⟨x, y, hxy, hfxy⟩ := pairs_of_not_uniform hf
    exact hfxy (h x y hxy)

/-! ### `1/x` on the half-open interval -/

/-- The set of all real `x` with `0 < x ≤ 1`, with the distance `|x - x'|`. -/
abbrev HalfOpen : Type := {x : ℝ // 0 < x ∧ x ≤ 1}

/-- The function `1/x`. -/
noncomputable def recip (x : HalfOpen) : ℝ := 1 / (x : ℝ)

/-- The sequence `1, 1/2, 1/3, …`, with `n + 1` for the `n` of the prose. -/
noncomputable def unitFrac (n : ℕ) : HalfOpen :=
  ⟨1 / ((n : ℝ) + 1), Nat.one_div_pos_of_nat, by
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]⟩

theorem recip_continuous : Continuous recip :=
  continuous_const.div continuous_subtypeVal fun x => x.2.1.ne'

/-- The sequence converges in `ℝ`, so it is a Cauchy sequence. -/
theorem unitFrac_cauchy : CauchySeq unitFrac := by
  have h : CauchySeq fun n => (unitFrac n : ℝ) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).cauchySeq
  refine Metric.cauchySeq_iff.2 fun ε hε => ?_
  exact Metric.cauchySeq_iff.1 h ε hε

theorem recip_unitFrac (n : ℕ) : recip (unitFrac n) = n + 1 := by
  simp [recip, unitFrac]

/-- The images are not a Cauchy sequence, because neighbours have the distance `1`. -/
theorem images_not_cauchy : ¬ CauchySeq fun n => recip (unitFrac n) := by
  intro h
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 h 1 one_pos
  have := hN (N + 1) (Nat.le_succ N) N le_rfl
  rw [recip_unitFrac, recip_unitFrac, Real.dist_eq] at this
  norm_num at this

/-- The sequence has no limit in the space. -/
theorem unitFrac_no_limit (p : HalfOpen) : ¬ Tendsto unitFrac atTop (𝓝 p) := by
  intro h
  exact images_not_cauchy (limit_of_continuousAt recip_continuous.continuousAt h).cauchySeq

/-- The best `δ` for `ε = 1` at the point `1/(n+1)` is `1/((n+1)(n+2))`. -/
theorem best_delta (n : ℕ) :
    IsGreatest {δ : ℝ | 0 < δ ∧ ∀ y : HalfOpen, dist y (unitFrac n) < δ →
      dist (recip y) (recip (unitFrac n)) < 1} (1 / (((n : ℝ) + 1) * (n + 2))) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have gap : 1 / ((n : ℝ) + 1) - 1 / (n + 2) = 1 / (((n : ℝ) + 1) * (n + 2)) := by
    field_simp
    ring
  refine ⟨⟨by positivity, fun y hy => ?_⟩, fun δ hδ => ?_⟩
  · have hy0 := y.2.1
    rw [Subtype.dist_eq, Real.dist_eq, abs_lt] at hy
    change _ < (y : ℝ) - 1 / ((n : ℝ) + 1) ∧ (y : ℝ) - 1 / ((n : ℝ) + 1) < _ at hy
    rw [recip_unitFrac, Real.dist_eq, abs_lt, recip]
    have low : 1 / ((n : ℝ) + 2) < y := by linarith [hy.1]
    have up : (y : ℝ) * n < 1 := by
      have h1 : (y : ℝ) < 1 / ((n : ℝ) + 1) + 1 / (((n : ℝ) + 1) * (n + 2)) := by linarith [hy.2]
      have h2 : (1 / ((n : ℝ) + 1) + 1 / (((n : ℝ) + 1) * (n + 2))) * n < 1 := by
        rw [div_add_div _ _ (by positivity) (by positivity), div_mul_eq_mul_div,
          div_lt_one (by positivity)]
        nlinarith [mul_nonneg hn hn, mul_nonneg hn (mul_nonneg hn hn)]
      exact (mul_le_mul_of_nonneg_right h1.le hn).trans_lt h2
    constructor
    · have : (n : ℝ) < 1 / y := by rw [lt_div_iff₀ hy0]; linarith
      linarith
    · have : 1 / (y : ℝ) < n + 2 := by
        rw [div_lt_iff₀ hy0]
        rw [div_lt_iff₀ (by positivity)] at low
        linarith
      linarith
  · by_contra hlt
    have key := hδ.2 (unitFrac (n + 1)) (by
      rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm]
      change |1 / ((n : ℝ) + 1) - 1 / (((n + 1 : ℕ) : ℝ) + 1)| < δ
      have e : (((n + 1 : ℕ) : ℝ) + 1) = n + 2 := by push_cast; ring
      rw [e, gap, abs_of_pos (by positivity)]
      exact not_le.1 hlt)
    rw [recip_unitFrac, recip_unitFrac, Real.dist_eq] at key
    norm_num at key

/-- These best `δ` shrink to `0`. -/
theorem best_delta_shrinks :
    Tendsto (fun n : ℕ => 1 / (((n : ℝ) + 1) * (n + 2))) atTop (𝓝 0) := by
  refine squeeze_zero (fun n => by positivity) (fun n => ?_)
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

/-- If the space is complete, every continuous map keeps Cauchy sequences, because each has a
limit. -/
theorem cauchy_of_complete [CompleteSpace X] {f : X → Y} (hf : Continuous f) {x : ℕ → X}
    (hx : CauchySeq x) : CauchySeq fun n => f (x n) := by
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete hx
  exact (limit_of_continuousAt hf.continuousAt hp).cauchySeq

/-- `ana.near.false-cauchy-kept.witness`: the function `1/x` on `0 < x ≤ 1` is continuous, the
sequence `1/n` is a Cauchy sequence without a limit there, and its images `n` are not a Cauchy
sequence. The best `δ` for `ε = 1` at `1/n` tends to `0`. Hence the claim is false. It is true for
uniformly continuous maps and for complete spaces. -/
theorem cauchy_not_kept :
    (Continuous recip ∧ CauchySeq unitFrac ∧ (∀ n, recip (unitFrac n) = n + 1) ∧
      ¬ CauchySeq fun n => recip (unitFrac n)) ∧
    (∀ p, ¬ Tendsto unitFrac atTop (𝓝 p)) ∧
    (∃ δ : ℕ → ℝ, (∀ n, IsGreatest {δ : ℝ | 0 < δ ∧ ∀ y : HalfOpen, dist y (unitFrac n) < δ →
      dist (recip y) (recip (unitFrac n)) < 1} (δ n)) ∧ Tendsto δ atTop (𝓝 0)) ∧
    (¬ ∀ (X Y : Type) [MetricSpace X] [MetricSpace Y] (f : X → Y), Continuous f →
      ∀ x : ℕ → X, CauchySeq x → CauchySeq fun n => f (x n)) ∧
    (∀ (X Y : Type) [MetricSpace X] [MetricSpace Y] (f : X → Y),
      (UniformContinuous f ∨ (CompleteSpace X ∧ Continuous f)) →
      ∀ x : ℕ → X, CauchySeq x → CauchySeq fun n => f (x n)) := by
  refine ⟨⟨recip_continuous, unitFrac_cauchy, recip_unitFrac, images_not_cauchy⟩,
    unitFrac_no_limit, ⟨_, best_delta, best_delta_shrinks⟩, fun h => ?_, ?_⟩
  · exact images_not_cauchy (h HalfOpen ℝ recip recip_continuous unitFrac unitFrac_cauchy)
  · rintro X Y _ _ f (hf | ⟨hX, hf⟩) x hx
    · exact cauchy_of_uniform hf hx
    · exact cauchy_of_complete hf hx

/-! ### The square root on `[0,1]` -/

/-- The square root on `[0,1]`. -/
noncomputable def root (x : Set.Icc (0 : ℝ) 1) : ℝ := √(x : ℝ)

/-- `√y - √x ≤ √(y - x)` for `0 ≤ x ≤ y`, from `(√x + √(y-x))² ≥ x + (y - x) = y`. -/
theorem sqrt_sub_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : √y - √x ≤ √(y - x) := by
  have sq : y ≤ (√x + √(y - x)) ^ 2 := by
    have h1 := Real.sq_sqrt hx
    have h2 := Real.sq_sqrt (sub_nonneg.2 hxy)
    have h3 := mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg (y - x))
    nlinarith
  have := Real.sqrt_le_iff.2 ⟨by positivity, sq⟩
  linarith

/-- `|f x - f y| ≤ √|x - y|`. -/
theorem root_dist (x y : Set.Icc (0 : ℝ) 1) : dist (root x) (root y) ≤ √(dist x y) := by
  have ordered : ∀ a b : Set.Icc (0 : ℝ) 1, (a : ℝ) ≤ b → dist (root a) (root b) ≤ √(dist a b) := by
    intro a b hab
    rw [dist_comm, dist_comm a b, Subtype.dist_eq, Real.dist_eq, Real.dist_eq, root, root,
      abs_of_nonneg (sub_nonneg.2 (Real.sqrt_le_sqrt hab)), abs_of_nonneg (sub_nonneg.2 hab)]
    exact sqrt_sub_le a.2.1 hab
  rcases le_total (x : ℝ) y with h | h
  · exact ordered x y h
  · rw [dist_comm, dist_comm x y]
    exact ordered y x h

/-- For `ε > 0` the number `δ = ε²` serves everywhere. -/
theorem root_delta {ε : ℝ} (hε : 0 < ε) (x y : Set.Icc (0 : ℝ) 1) (h : dist x y < ε ^ 2) :
    dist (root x) (root y) < ε :=
  (root_dist x y).trans_lt ((Real.sqrt_lt' hε).2 h)

theorem root_uniform : UniformContinuous root :=
  Metric.uniformContinuous_iff.2 fun ε hε => ⟨ε ^ 2, by positivity, fun {x y} => root_delta hε x y⟩

/-- No number `L` bounds `|f x - f 0|` by `L |x - 0|`: the points `1/n²` would give `n ≤ L`. -/
theorem root_no_bound (L : ℝ) :
    ¬ ∀ x : Set.Icc (0 : ℝ) 1, |root x - root ⟨0, by simp⟩| ≤ L * |(x : ℝ) - 0| := by
  intro h
  have bound : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ L := by
    intro n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := by linarith
    have h1 := h ⟨1 / (n : ℝ) ^ 2, by positivity, by
      rw [div_le_one (by positivity)]; nlinarith⟩
    have e : √(1 / (n : ℝ) ^ 2) = 1 / n := by
      rw [show 1 / (n : ℝ) ^ 2 = (1 / n) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    simp only [root, e, Real.sqrt_zero, sub_zero] at h1
    rw [abs_of_pos (by positivity), abs_of_pos (by positivity)] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2)
    have e1 : 1 / (n : ℝ) * (n : ℝ) ^ 2 = n := by field_simp
    have e2 : L * (1 / (n : ℝ) ^ 2) * (n : ℝ) ^ 2 = L := by field_simp
    rwa [e1, e2] at h2
  obtain ⟨n, hn⟩ := exists_nat_gt L
  have := bound (n + 1) (Nat.le_add_left 1 n)
  push_cast at this
  linarith

theorem root_not_lipschitz : ¬ IsLipschitz root := by
  rintro ⟨L, _, h⟩
  exact root_no_bound L fun x => h x ⟨0, by simp⟩

/-- For `ε ≤ 1` a `δ` that serves everywhere is at most `ε²`: look at the points `ε²` and `0`. -/
theorem root_delta_le {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h : ∀ x y : Set.Icc (0 : ℝ) 1, dist x y < δ → dist (root x) (root y) < ε) : δ ≤ ε ^ 2 := by
  by_contra hlt
  have := h ⟨ε ^ 2, by positivity, by nlinarith⟩ ⟨0, by simp⟩ (by
    rw [Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    exact not_le.1 hlt)
  simp only [root, Real.sqrt_sq hε.le, Real.sqrt_zero, Real.dist_eq, sub_zero, abs_of_pos hε] at this
  exact lt_irrefl _ this

/-- `ana.near.false-lipschitz.witness`: the square root on `[0,1]` is uniformly continuous with
`δ = ε²`, and no number bounds its changes from `0` in proportion. Hence the claim is false. For a
map with the Lipschitz constant `L` one can take `δ = ε/(L+1)`, in proportion to `ε`. For the square
root the best `δ` is exactly `ε²` when `ε ≤ 1`. -/
theorem not_all_lipschitz :
    ((∀ x y, dist (root x) (root y) ≤ √(dist x y)) ∧ UniformContinuous root ∧
      (∀ L : ℝ, ¬ ∀ x : Set.Icc (0 : ℝ) 1, |root x - root ⟨0, by simp⟩| ≤ L * |(x : ℝ) - 0|) ∧
      ¬ IsLipschitz root) ∧
    (¬ ∀ f : Set.Icc (0 : ℝ) 1 → ℝ, UniformContinuous f → IsLipschitz f) ∧
    (∀ (X Y : Type) [MetricSpace X] [MetricSpace Y] (f : X → Y), IsLipschitz f →
      ∃ c > 0, ∀ ε > 0, ∀ x x', dist x x' < c * ε → dist (f x) (f x') < ε) ∧
    (∀ ε : ℝ, 0 < ε → ε ≤ 1 → IsGreatest {δ : ℝ | ∀ x y : Set.Icc (0 : ℝ) 1, dist x y < δ →
      dist (root x) (root y) < ε} (ε ^ 2)) := by
  refine ⟨⟨root_dist, root_uniform, root_no_bound, root_not_lipschitz⟩,
    fun h => root_not_lipschitz (h root root_uniform), ?_,
    fun ε hε hε1 => ⟨root_delta hε, fun δ => root_delta_le hε hε1⟩⟩
  rintro X Y _ _ f ⟨L, hL, h⟩
  refine ⟨1 / (L + 1), by positivity, fun ε hε x x' hx => (lipschitz_delta hL h hε).2 x x' ?_⟩
  rwa [one_div_mul_eq_div] at hx

end Arche.Lessons.First.W5Near.Maps

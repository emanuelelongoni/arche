import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Tactic

/-!
# Limits and Cauchy sequences in a metric space

Certifies `ana.near.limits.proof`. Each part puts a third point between two points and uses the
triangle inequality. Mathlib supplies the definitions, their form with `ε` and `N`, and elementary lemmas,
for example that a finite set is bounded.
-/

namespace Arche.Lessons.First.W5Near.Limits

open Filter Topology

variable {X : Type*} [MetricSpace X]

/-- Step 1. A sequence has at most one limit: `d(p,q) ≤ d(p,xₙ) + d(xₙ,q) < 2ε` for every `ε > 0`. -/
theorem one_limit {x : ℕ → X} {p q : X} (hp : Tendsto x atTop (𝓝 p))
    (hq : Tendsto x atTop (𝓝 q)) : p = q := by
  have small : ∀ ε > 0, dist p q < 2 * ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hp ε hε
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 hq ε hε
    have h1 := hN (max N M) (le_max_left _ _)
    have h2 := hM (max N M) (le_max_right _ _)
    have h3 := dist_triangle p (x (max N M)) q
    rw [dist_comm p (x _)] at h3
    linarith
  have zero : dist p q = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) dist_nonneg
    have := small (ε / 2) (by positivity)
    linarith
  exact dist_eq_zero.1 zero

/-- Step 2. A convergent sequence is a Cauchy sequence: go through the limit with `ε/2`. -/
theorem convergent_cauchy {x : ℕ → X} {p : X} (hp : Tendsto x atTop (𝓝 p)) : CauchySeq x := by
  refine Metric.cauchySeq_iff.2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hp (ε / 2) (by positivity)
  refine ⟨N, fun m hm n hn => ?_⟩
  have h1 := hN m hm
  have h2 := hN n hn
  have h3 := dist_triangle (x m) p (x n)
  rw [dist_comm p] at h3
  linarith

/-- Step 3. The distances of a Cauchy sequence from a point are bounded: late members are within
`1 + d(x_N,a)`, and the finitely many others, if there are any, have a common upper bound. -/
theorem cauchy_bounded {x : ℕ → X} (hx : CauchySeq x) (a : X) : ∃ C, ∀ n, dist (x n) a ≤ C := by
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hx 1 one_pos
  have late : ∀ n ≥ N, dist (x n) a ≤ 1 + dist (x N) a := by
    intro n hn
    have h1 := hN n hn N le_rfl
    have h2 := dist_triangle (x n) (x N) a
    linarith
  have early : ∃ C, ∀ n < N, dist (x n) a ≤ C := by
    obtain ⟨C, hC⟩ := ((Finset.range N).image fun n => dist (x n) a).bddAbove
    exact ⟨C, fun n hn => hC (by
      simpa using ⟨n, hn, rfl⟩)⟩
  obtain ⟨C, hC⟩ := early
  refine ⟨max C (1 + dist (x N) a), fun n => ?_⟩
  rcases lt_or_ge n N with hn | hn
  · exact (hC n hn).trans (le_max_left _ _)
  · exact (late n hn).trans (le_max_right _ _)

/-- Step 4. If a subsequence `x (k 0), x (k 1), …` of a Cauchy sequence converges to `p`, the whole
sequence does: go through one late member of the subsequence. -/
theorem subsequence_enough {x : ℕ → X} (hx : CauchySeq x) {k : ℕ → ℕ} (hk : StrictMono k) {p : X}
    (hp : Tendsto (fun j => x (k j)) atTop (𝓝 p)) : Tendsto x atTop (𝓝 p) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hx (ε / 2) (by positivity)
  have member : ∃ m ≥ N, dist (x m) p < ε / 2 := by
    obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.1 hp (ε / 2) (by positivity)
    exact ⟨k (max J N), (le_max_right J N).trans (hk.id_le _), hJ _ (le_max_left _ _)⟩
  obtain ⟨m, hm, hmp⟩ := member
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn m hm
  have h2 := dist_triangle (x n) (x m) p
  linarith

/-- Step 5, the inequality `|d(x,y) - d(x',y')| ≤ d(x,x') + d(y,y')`. -/
theorem dist_change (x y x' y' : X) : |dist x y - dist x' y'| ≤ dist x x' + dist y y' := by
  have one : ∀ a b a' b' : X, dist a b - dist a' b' ≤ dist a a' + dist b b' := by
    intro a b a' b'
    have h1 := dist_triangle a a' b
    have h2 := dist_triangle a' b' b
    rw [dist_comm b' b] at h2
    linarith
  have other := one x' y' x y
  rw [dist_comm x' x, dist_comm y' y] at other
  exact abs_le.2 ⟨by linarith, one x y x' y'⟩

/-- Step 5. The distance passes to the limit. -/
theorem dist_limit {x y : ℕ → X} {p q : X} (hx : Tendsto x atTop (𝓝 p))
    (hy : Tendsto y atTop (𝓝 q)) :
    Tendsto (fun n => dist (x n) (y n)) atTop (𝓝 (dist p q)) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hx (ε / 2) (by positivity)
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 hy (ε / 2) (by positivity)
  refine ⟨max N M, fun n hn => ?_⟩
  have h1 := hN n ((le_max_left _ _).trans hn)
  have h2 := hM n ((le_max_right _ _).trans hn)
  have h3 := dist_change (x n) (y n) p q
  rw [Real.dist_eq]
  linarith

/-- `ana.near.limits.proof`: the five parts (a) to (e) of `ana.near.limits`. -/
theorem limits (X : Type*) [MetricSpace X] :
    (∀ (x : ℕ → X) (p q : X), Tendsto x atTop (𝓝 p) → Tendsto x atTop (𝓝 q) → p = q) ∧
    (∀ (x : ℕ → X) (p : X), Tendsto x atTop (𝓝 p) → CauchySeq x) ∧
    (∀ (x : ℕ → X) (a : X), CauchySeq x → ∃ C, ∀ n, dist (x n) a ≤ C) ∧
    (∀ (x : ℕ → X) (k : ℕ → ℕ) (p : X), CauchySeq x → StrictMono k →
      Tendsto (fun j => x (k j)) atTop (𝓝 p) → Tendsto x atTop (𝓝 p)) ∧
    (∀ (x y : ℕ → X) (p q : X), Tendsto x atTop (𝓝 p) → Tendsto y atTop (𝓝 q) →
      Tendsto (fun n => dist (x n) (y n)) atTop (𝓝 (dist p q))) :=
  ⟨fun _ _ _ => one_limit, fun _ _ => convergent_cauchy, fun _ a hx => cauchy_bounded hx a,
    fun _ _ _ hx hk => subsequence_enough hx hk, fun _ _ _ _ => dist_limit⟩

end Arche.Lessons.First.W5Near.Limits

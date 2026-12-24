import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic

/-!
# Nested balls in a normed space

Certificate for `x.ana.near.nested-balls.solution`. The balls are numbered from `0`.
-/

namespace Arche.Lessons.First.W5Near.NestedBalls

open Filter Topology

section Normed

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The closed ball `B[a,r]`. -/
def ball (a : V) (r : ℝ) : Set V := {v | ‖v - a‖ ≤ r}

/-- The direction from `a` to `b`, or any direction if `a = b`. -/
theorem direction [Nontrivial V] (a b : V) : ∃ u : V, ‖u‖ = 1 ∧ b - a = ‖b - a‖ • u := by
  by_cases h : b = a
  · obtain ⟨w, hw⟩ := exists_ne (0 : V)
    have hw' : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
    exact ⟨‖w‖⁻¹ • w, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw'], by simp [h]⟩
  · have h' : ‖b - a‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 h)
    exact ⟨‖b - a‖⁻¹ • (b - a), by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h'],
      by rw [smul_smul, mul_inv_cancel₀ h', one_smul]⟩

/-- Part (a). -/
theorem centres [Nontrivial V] {a b : V} {r s : ℝ} (hs : 0 < s) (h : ball b s ⊆ ball a r) :
    ‖b - a‖ ≤ r - s := by
  obtain ⟨u, hu, hab⟩ := direction a b
  -- the far point of the small ball
  have hmem : b + s • u ∈ ball b s := by
    simp [ball, norm_smul, hu, abs_of_pos hs]
  have hfar : ‖b + s • u - a‖ = ‖b - a‖ + s := by
    have : b + s • u - a = (‖b - a‖ + s) • u := by
      rw [add_smul, ← hab]; abel
    rw [this, norm_smul, hu, mul_one, Real.norm_of_nonneg (by positivity)]
  have := h hmem
  simp only [ball, Set.mem_ofPred_eq, hfar] at this
  linarith

/-- Part (b). Nested balls in a Banach space have a common point, whatever the radii do. -/
theorem common_point [Nontrivial V] [CompleteSpace V] (a : ℕ → V) (r : ℕ → ℝ)
    (hr : ∀ n, 0 < r n) (h : ∀ n, ball (a (n + 1)) (r (n + 1)) ⊆ ball (a n) (r n)) :
    ∃ p, ∀ n, p ∈ ball (a n) (r n) := by
  -- the radii decrease and converge
  have hanti : Antitone r := antitone_nat_of_succ_le fun n => by
    have := centres (hr _) (h n)
    linarith [norm_nonneg (a (n + 1) - a n)]
  have hconv : CauchySeq r :=
    (tendsto_atTop_ciInf hanti ⟨0, by rintro _ ⟨n, rfl⟩; exact (hr n).le⟩).cauchySeq
  have hball : Antitone fun n => ball (a n) (r n) := antitone_nat_of_succ_le h
  have hdist : ∀ n m, n ≤ m → ‖a m - a n‖ ≤ r n - r m := fun n m hnm =>
    centres (hr m) (hball hnm)
  -- the centres form a Cauchy sequence
  have hcauchy : CauchySeq a := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hconv ε hε
    refine ⟨N, fun m hm => ?_⟩
    have h1 := hN m hm
    rw [Real.dist_eq, abs_sub_comm] at h1
    rw [dist_eq_norm]
    exact (hdist N m hm).trans_lt ((le_abs_self _).trans_lt h1)
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨p, fun n => ?_⟩
  have hlim : Tendsto (fun m => ‖a m - a n‖) atTop (𝓝 ‖p - a n‖) := (hp.sub_const _).norm
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop n] with m hm
  linarith [hdist n m hm, hr m]

end Normed

/-! ## Part (c): two points -/

/-- The set `{0, 1}` with the distance `|x - y|`. -/
abbrev Two : Type := ({0, 1} : Set ℝ)

/-- The point `0`. -/
def zero : Two := ⟨0, by simp⟩

theorem dist_two (x y : Two) : dist x y = |(x : ℝ) - y| := rfl

theorem dist_le_one (x y : Two) : dist x y ≤ 1 := by
  rcases x with ⟨x, rfl | rfl⟩ <;> rcases y with ⟨y, rfl | rfl⟩ <;> simp [dist_two]

/-- A ball with the centre `0` and a radius at least `1` is the whole space. -/
theorem ball_eq_univ {r : ℝ} (hr : 1 ≤ r) : Metric.closedBall zero r = Set.univ :=
  Set.eq_univ_of_forall fun x => (dist_le_one x zero).trans hr

/-- Part (c). In `{0, 1}` the ball with the centre `0` and the radius `5` and the one with the
radius `1` are the whole space, so the first lies in the second, but the inequality of (a) is false.
There is no point at the distance `5` from the centre. -/
theorem two_points :
    Metric.closedBall zero 5 = Set.univ ∧ Metric.closedBall zero 1 = Set.univ ∧
    Metric.closedBall zero 5 ⊆ Metric.closedBall zero 1 ∧
    ¬ dist zero zero ≤ (1 : ℝ) - 5 ∧ ∀ x : Two, dist x zero ≠ 5 := by
  have h5 := ball_eq_univ (r := 5) (by norm_num)
  have h1 := ball_eq_univ (r := 1) le_rfl
  refine ⟨h5, h1, by rw [h5, h1], by rw [dist_self]; norm_num, fun x hx => ?_⟩
  have := dist_le_one x zero
  linarith

/-- `x.ana.near.nested-balls.solution`, the three parts. -/
theorem nested_balls :
    (∀ (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [Nontrivial V],
      (∀ (a b : V) (r s : ℝ), 0 < r → 0 < s → ball b s ⊆ ball a r → ‖b - a‖ ≤ r - s) ∧
      (CompleteSpace V → ∀ (a : ℕ → V) (r : ℕ → ℝ), (∀ n, 0 < r n) →
        (∀ n, ball (a (n + 1)) (r (n + 1)) ⊆ ball (a n) (r n)) →
        ∃ p, ∀ n, p ∈ ball (a n) (r n))) ∧
    (Metric.closedBall zero 5 = Set.univ ∧ Metric.closedBall zero 1 = Set.univ ∧
      Metric.closedBall zero 5 ⊆ Metric.closedBall zero 1 ∧
      ¬ dist zero zero ≤ (1 : ℝ) - 5 ∧ ∀ x : Two, dist x zero ≠ 5) :=
  ⟨fun _ _ _ _ => ⟨fun _ _ _ _ _ hs h => centres hs h, fun _ a r hr h => common_point a r hr h⟩,
    two_points⟩

end Arche.Lessons.First.W5Near.NestedBalls

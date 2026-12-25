import Arche.Lessons.First.W5Near.OnePoint

set_option autoImplicit false

/-!
Certificate for the claim `m2` of `dev.ana.near.completion.the-horizon`, stated in the section
"The point is known before it is there". The space of the lamps is `OnePoint.X`.
-/

namespace Arche.Developments.TheHorizon.Claim2

open Filter Topology
open Arche.Lessons.First.W5Near

/-- The lamps `1, 2, 3, …` as a sequence. -/
def lamp (n : ℕ) : OnePoint.X := ⟨n + 1, Nat.le_add_left 1 n⟩

/-- The claim `m2`. -/
theorem certificate :
    -- the reason: two of the distances differ by at most the distance of the two terms
    (∀ (X : Type*) [MetricSpace X] (p q y : X), |dist p y - dist q y| ≤ dist p q) ∧
    -- so the distances from the terms of a Cauchy sequence converge
    (∀ (X : Type*) [MetricSpace X] (x : ℕ → X), CauchySeq x → ∀ y : X,
      ∃ l : ℝ, Tendsto (fun n => dist (x n) y) atTop (𝓝 l)) ∧
    -- if `X` lies in `Y` and the sequence converges to `p` there, the limit is `d(p, y)`
    (∀ (X Y : Type*) [MetricSpace X] [MetricSpace Y] (j : X → Y), Isometry j →
      ∀ (x : ℕ → X) (p : Y), Tendsto (fun n => j (x n)) atTop (𝓝 p) → ∀ y : X,
        Tendsto (fun n => dist (x n) y) atTop (𝓝 (dist p (j y)))) ∧
    -- the lamps: they settle, they converge to no lamp, and the limit is `1/m`
    (∀ m n : OnePoint.X, dist m n = |1 / (m.1 : ℝ) - 1 / (n.1 : ℝ)|) ∧
    CauchySeq lamp ∧ (¬ ∃ m, Tendsto lamp atTop (𝓝 m)) ∧
    ∀ m : OnePoint.X, Tendsto (fun n => dist (lamp n) m) atTop (𝓝 (1 / (m.1 : ℝ))) := by
  have far : ∀ M : ℕ, ∀ᶠ n in atTop, M < (lamp n).1 := fun M =>
    (eventually_ge_atTop M).mono fun n hn => Nat.lt_succ_of_le hn
  obtain ⟨settles, none⟩ := (OnePoint.cauchy_iff lamp).2 far
  refine ⟨fun X _ p q y => abs_dist_sub_le p q y, fun X _ x hx y => ?_,
    fun X Y _ _ j hj x p hp y => ?_, OnePoint.dist_def, settles, none, fun m => ?_⟩
  · refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε he => ?_)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hx ε he
    exact ⟨N, fun m hm n hn => (abs_dist_sub_le (x m) (x n) y).trans_lt (hN m hm n hn)⟩
  · simpa only [hj.dist_eq] using hp.dist (tendsto_const_nhds (x := j y))
  · have h := ((OnePoint.rec_tendsto far).sub_const (OnePoint.rec m)).abs
    rwa [zero_sub, abs_neg, abs_of_pos (OnePoint.rec_pos m)] at h

end Arche.Developments.TheHorizon.Claim2

import Mathlib
open Metric Filter Set Topology
namespace Arche.Lessons.FourierSeries.Baire

variable {X : Type*} [MetricSpace X]
private structure Stage (X : Type*) where
  x : X
  r : ℝ
  pos : 0 < r

/-- ana.fourier.baire.proof. Nested closed balls avoiding the successive sets. -/
theorem cover [CompleteSpace X] [Nonempty X] (F : ℕ → Set X)
    (hc : ∀ n, IsClosed (F n)) (hu : ⋃ n, F n = univ) :
    ∃ n x r, 0 < r ∧ ball x r ⊆ F n := by
  by_contra! h
  -- Step 1. Stage n+1 avoids F n, with the cover indexed from zero.
  have shrink (n : ℕ) (b : Stage X) : ∃ c : Stage X,
      c.r ≤ (1/2 : ℝ)^(n+1) ∧
      closedBall c.x c.r ⊆ closedBall b.x b.r ∩ (F n)ᶜ := by
    obtain ⟨y, hy, hn⟩ := not_subset.mp (h n b.x b.r b.pos)
    have ho : IsOpen (ball b.x b.r ∩ (F n)ᶜ) := isOpen_ball.inter (hc n).isOpen_compl
    obtain ⟨s, hs, sub⟩ := nhds_basis_closedBall.mem_iff.mp
      (ho.mem_nhds (show y ∈ _ from ⟨hy, hn⟩))
    refine ⟨⟨y, min s ((1/2 : ℝ)^(n+1)), lt_min hs (by positivity)⟩,
      min_le_right _ _, ?_⟩
    exact (closedBall_subset_closedBall (min_le_left _ _)).trans
      (sub.trans (fun _ hz => ⟨ball_subset_closedBall hz.1, hz.2⟩))
  choose advance hn using shrink
  let b : ℕ → Stage X := Nat.rec ⟨Classical.arbitrary X, 1, one_pos⟩ advance
  let B (n : ℕ) := closedBall (b n).x (b n).r
  have step (n : ℕ) : B (n+1) ⊆ B n ∩ (F n)ᶜ := (hn n (b n)).2
  have nested : Antitone B := antitone_nat_of_succ_le fun n =>
    (step n).trans inter_subset_left
  have radius (n : ℕ) : (b n).r ≤ (1/2 : ℝ)^n := by
    cases n with
    | zero => exact le_of_eq (pow_zero _).symm
    | succ k => exact (hn k (b k)).1
  -- Step 2. Every tail lies in a fixed closed ball.
  let x (n : ℕ) := (b n).x
  have tail {n m : ℕ} (hm : n ≤ m) : x m ∈ B n :=
    nested hm (mem_closedBall_self (b m).pos.le)
  have bound {n m : ℕ} (hm : n ≤ m) : dist (x m) (x n) ≤ (1/2 : ℝ)^n :=
    (mem_closedBall.mp (tail hm)).trans (radius n)
  have cauchy : CauchySeq x := by
    apply cauchySeq_of_le_tendsto_0 (fun n : ℕ => (1/2 : ℝ)^n + (1/2 : ℝ)^n)
    · intro i j k hi hj
      exact (dist_triangle_right _ _ (x k)).trans (add_le_add (bound hi) (bound hj))
    · have hz := tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
      simpa using hz.add hz
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete cauchy
  obtain ⟨n, hzn⟩ := mem_iUnion.mp (show z ∈ ⋃ n, F n by rw [hu]; trivial)
  have inside : z ∈ B (n+1) := isClosed_closedBall.mem_of_tendsto hz
    ((eventually_ge_atTop (n+1)).mono fun _ hm => tail hm)
  exact (step n inside).2 hzn
end Arche.Lessons.FourierSeries.Baire
